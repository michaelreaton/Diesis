// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis;

internal sealed partial class ValueChecker
{
    // A definition whose body is a decision tree of direct recursor calls and
    // casesOn/ite/dite/cond/match wrappers, optionally self-recursive on its
    // root major premise, inspecting outer arguments, bound fields, or
    // evaluated major expressions. Each leaf is a flat call, a tail-recursive
    // call back to the owner, or a general expression evaluated via EvalRev.
    // Reduction verifies visibility, constant-minor laziness, budgets and rule
    // shapes along the taken path.
    private sealed class CasesBranch(
        int expectedRecBinders,
        int fieldSlotStart,
        CasesNode? next,
        int alt,
        int[] program,
        ExprId[] closed,
        ExprId leafExpr = default,
        int[]? leafSlots = null,
        bool leafHasLevelParam = false,
        bool isTailRec = false,
        bool usesNonTailHyp = false,
        ExprId[]? tailArgExprs = null,
        ExprId[]? exprArgs = null,
        int[]? exprArgSlots = null,
        bool exprArgsHaveLevelParam = false)
    {
        // The binders of the recursor minor's wrapper, or -1 when the
        // recursor receives the alternative itself (requires zero hypotheses).
        internal readonly int ExpectedRecBinders = expectedRecBinders;
        // Starting index in the field-slot buffer for this constructor's fields,
        // or -1 if this branch needs no field slots.
        internal readonly int FieldSlotStart = fieldSlotStart;

        // The constructor this branch was taken for, for as long as CheckedAt is _lookupsFrom:
        // its name, the length of a full application, where its fields begin, how many there
        // are, and the latest place read to find it.
        internal long CheckedAt;
        internal uint CtorName;
        internal int CtorLength;
        internal int CtorParams;
        internal int CtorFields;
        internal int LatestRead;
        // Non-null for an internal decision node; null for a leaf.
        internal readonly CasesNode? Next = next;
        // For a flat leaf (LeafSlots is null and TailArgExprs is null):
        //   HypSlotTag | fieldSlot => tail call to owner with major := fieldSlot
        //   >= 0 => slot (0..minArity-1 = outer/extra arg, >= minArity = bound field)
        //   < 0  => ~closedIdx into Closed
        internal readonly int Alt = alt;
        // For a flat leaf: arguments to apply to Alt (>= 0 slot, < 0 ~closedIdx,
        // or ExprArgTag | idx into ExprArgs, or HypSlotTag | fieldSlot).
        internal readonly int[] Program = program;
        // Closed ground arguments (without universe parameters or fvars).
        internal readonly ExprId[] Closed = closed;
        // For a general expression leaf (LeafSlots is non-null and TailArgExprs is null):
        // the body to EvalRev, with each slot mapped to outer/field/hyp/~closed/UnusedSlot.
        internal readonly ExprId LeafExpr = leafExpr;
        internal readonly int[]? LeafSlots = leafSlots;
        internal readonly bool LeafHasLevelParam = leafHasLevelParam;
        // True when this leaf is a direct tail-recursive call to the root owner.
        internal readonly bool IsTailRec = isTailRec;
        // True when this leaf materializes a non-tail recursive hypothesis as owner.
        internal readonly bool UsesNonTailHyp = usesNonTailHyp;
        // For a tail-recursive call with compound extra arguments (evaluated via EvalRev
        // using LeafSlots), otherwise null.
        internal readonly ExprId[]? TailArgExprs = tailArgExprs;
        // Open argument expressions forwarded from an enclosing wrapper (e.g. dite's proof).
        internal readonly ExprId[]? ExprArgs = exprArgs;
        internal readonly int[]? ExprArgSlots = exprArgSlots;
        internal readonly bool ExprArgsHaveLevelParam = exprArgsHaveLevelParam;

        internal bool IsFlatLeaf => Next is null && LeafSlots is null && TailArgExprs is null && ExprArgs is null && !IsTailRec && !UsesNonTailHyp;
    }

    private sealed class CasesNode(
        ConstantInfo[]? wrappers,
        ConstantInfo rec,
        int recArity,
        int majorSlot,
        CasesBranch[] branches,
        int constMinorSlot = ConstMinorNone,
        ExprId majorExpr = default,
        int[]? majorSlots = null,
        bool majorHasLevelParam = false,
        byte natBoolOp = 0,
        int natSlotA = 0,
        int natSlotB = 0)
    {
        // Optional chain of wrappers unfolded to reach Rec (outermost first).
        internal readonly ConstantInfo[]? Wrappers = wrappers;
        // The recursor as declared when the node was decoded.
        internal readonly ConstantInfo Rec = rec;
        internal readonly int RecArity = recArity;
        // Slot of the major premise (>= 0), or -1 when MajorExpr is evaluated.
        internal readonly int MajorSlot = majorSlot;
        internal readonly CasesBranch[] Branches = branches;
        // Constant-minor guard: ConstMinorNone (-2) = provably never constant;
        // ConstMinorBail (-1) = bail out to TryReduceRec; >= 0 = slot to check.
        internal readonly int ConstMinorSlot = constMinorSlot;
        internal readonly ExprId MajorExpr = majorExpr;
        internal readonly int[]? MajorSlots = majorSlots;
        internal readonly bool MajorHasLevelParam = majorHasLevelParam;
        // Fast Bool.rec major for Nat.ble (1) / Nat.beq (2) on two slots.
        internal readonly byte NatBoolOp = natBoolOp;
        internal readonly int NatSlotA = natSlotA;
        internal readonly int NatSlotB = natSlotB;

        // What CheckNode found, for as long as CheckedAt is _lookupsFrom.
        internal long CheckedAt;
        internal RecursorMeta? Meta;
        // The latest place among the constants read for it.
        internal int LatestRead;
        // The recursor is that of Nat, or that of Bool under one of the comparisons of Nat.
        internal bool OnNat;
        internal bool OnNatComparison;
        internal bool ConstantMinor;
        // The minor for a numeral binds another number of hypotheses than the rule gives.
        internal bool StuckOnZero;
        internal bool StuckOnSuccessor;
    }

    private sealed class CasesCode(
        ConstantInfo owner,
        int arity,
        int extraArity,
        int maxFieldSlots,
        bool isDirectSingleStep,
        bool isOneDeltaCore,
        bool allWrappersAbbrev,
        bool isRecursive,
        int recMajorPos,
        bool isSingleNodeFlat,
        CasesNode? root,
        BrecProjPlan? brecPlan = null)
    {
        internal readonly ConstantInfo Owner = owner;
        internal readonly int Arity = arity;
        internal readonly int ExtraArity = extraArity;
        internal readonly int MinArity = arity + extraArity;
        internal readonly int MaxFieldSlots = maxFieldSlots;
        // True only when Owner calls a single recursor directly with a slot major
        // and flat non-recursive leaves.
        internal readonly bool IsDirectSingleStep = isDirectSingleStep;
        // True when executing the tree is equivalent to 1 delta + WhnfCore(cheapProj: true):
        // no inner wrappers and no non-tail recursive hypotheses materialized as Owner.
        internal readonly bool IsOneDeltaCore = isOneDeltaCore;
        // True when Owner and every wrapper in the tree are Abbrev and no non-tail
        // hypotheses are materialized as Owner (safe when the opposite LazyDelta side is non-Abbrev).
        internal readonly bool AllWrappersAbbrev = allWrappersAbbrev;
        internal readonly bool IsRecursive = isRecursive;
        internal readonly int RecMajorPos = recMajorPos;
        // True when Root has no nested nodes and can be inlined into callers.
        internal readonly bool IsSingleNodeFlat = isSingleNodeFlat;
        internal readonly CasesNode? Root = root;
        // Non-null when Owner is a `*.brecOn` (`(go args).field`) or a 1-step wrapper calling one.
        internal readonly BrecProjPlan? BrecPlan = brecPlan;
    }

    // Compiled plan for a direct `*.brecOn` definition `λ args. (go args').field`.
    private sealed class BrecProjPlan(
        ConstantInfo goInfo,
        uint goSrcLevelListId,
        RecProjCode goCode,
        uint field,
        int[] goArgSlots,
        bool hasLevelParam)
    {
        internal readonly ConstantInfo GoInfo = goInfo;
        internal readonly uint GoSrcLevelListId = goSrcLevelListId;
        internal readonly RecProjCode GoCode = goCode;
        internal readonly uint Field = field;
        internal readonly int[] GoArgSlots = goArgSlots;
        internal readonly bool HasLevelParam = hasLevelParam;
    }

    private readonly struct CasesEntry(ConstantInfo? owner, CasesCode? code)
    {
        internal readonly ConstantInfo? Owner = owner;
        internal readonly CasesCode? Code = code;
    }

    // Special slot tags in varMap / Program / LeafSlots:
    //   0 .. 0x1FFF_FFFF : ordinary outer/extra/field slot
    //   HypSlotTag | f   : recursive hypothesis for owner with major := fieldSlot f
    //   ExprArgTag | i   : open wrapper argument expression ExprArgs[i]
    //   < 0 (~idx)       : ground closed expression Closed[idx]
    //   int.MinValue     : forbidden Hypothesis / UnusedSlot
    private const int Hypothesis = int.MinValue;
    private const int UnusedSlot = int.MinValue;
    private const int HypSlotTag = 0x4000_0000;
    private const int ExprArgTag = 0x2000_0000;
    private const int SlotPayloadMask = 0x1FFF_FFFF;
    private const int ConstMinorNone = -2;
    private const int ConstMinorBail = -1;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsHypSlot(int slot) => slot >= 0 && (slot & HypSlotTag) != 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsExprArgSlot(int slot) => slot >= 0 && (slot & ExprArgTag) != 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool IsPlainSlot(int slot) => (uint)slot < (uint)ExprArgTag;
    // Names can be sparse and very large. A collision evicts only a
    // decoded shape. The declaration identity is always verified.
    private readonly CasesEntry[] _cases;
    private int _casesDecodeDepth;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MayReduceCasesFull(ConstantInfo target)
    {
        ref readonly CasesEntry entry = ref _cases[target.Name.Value & (_cases.Length - 1)];
        return !ReferenceEquals(entry.Owner, target) || entry.Code is not null;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MaySelectBranch(ConstantInfo target, bool allowMultiAbbrev = false)
    {
        ref readonly CasesEntry entry = ref _cases[target.Name.Value & (_cases.Length - 1)];
        if (!ReferenceEquals(entry.Owner, target)) return true;
        if (entry.Code is not { } code) return false;
        return code.IsOneDeltaCore || (allowMultiAbbrev && code.AllWrappersAbbrev);
    }

    private ConstantInfo? CasesDeclaration(NameId name)
    {
        ConstantInfo? info = _env.Find(name);
        if (info is null || info.Order >= _visibleBelow) return null;
        if (_checkState is { } state && (uint)info.Order < (uint)state.Length
            && state[info.Order] > _readableState) return null;
        return info;
    }

    // Lookup an already-visibility-checked ConstantInfo directly in _cases without a
    // redundant _env.Find call.
    // The ordinary hit is read in the caller. Direct lookups, decoding and
    // eviction stay out of line.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private CasesCode? CasesForInfo(ConstantInfo info, bool directOnly = false)
    {
        ref CasesEntry entry = ref _cases[info.Name.Value & (_cases.Length - 1)];
        if (!directOnly && ReferenceEquals(entry.Owner, info)) return entry.Code;
        return CasesForInfoSlow(info, directOnly);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private CasesCode? CasesForInfoSlow(ConstantInfo info, bool directOnly)
    {
        ref CasesEntry entry = ref _cases[info.Name.Value & (_cases.Length - 1)];
        if (ReferenceEquals(entry.Owner, info))
        {
            if (!directOnly || entry.Code is null) return entry.Code;
            if (!entry.Code.IsDirectSingleStep) return null;
            if (TreeCurrent(entry.Code)) return entry.Code;
        }
        if (_casesDecodeDepth >= 6) return null;
        _casesDecodeDepth++;
        CasesCode? code;
        try
        {
            code = DecodeCases(info, directOnly);
        }
        finally
        {
            _casesDecodeDepth--;
        }
        // Failure to decode a direct call does not exclude a matcher.
        if (!directOnly || code is not null) _cases[info.Name.Value & (_cases.Length - 1)] = new CasesEntry(info, code);
        return code;
    }

    // Decode a direct recursor call, or a decision-tree / self-recursive matcher
    // forwarding to recursors and single-node casesOn/ite/dite/match wrappers.
    private CasesCode? CasesFor(NameId name, bool directOnly = false)
    {
        ConstantInfo? info = CasesDeclaration(name);
        return info is null ? null : CasesForInfo(info, directOnly);
    }

    private bool TreeCurrent(CasesCode code)
    {
        if (!ReferenceEquals(_env.Find(code.Owner.Name), code.Owner)) return false;
        if (code.BrecPlan is { } bp)
        {
            return ReferenceEquals(_env.Find(bp.GoInfo.Name), bp.GoInfo)
                && ReferenceEquals(_env.Find(bp.GoCode.Rec.Name), bp.GoCode.Rec);
        }
        return code.Root is not null && NodeCurrent(code.Root);
    }

    private bool NodeCurrent(CasesNode node)
    {
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) return false;
        if (node.Wrappers is { } wrappers)
        {
            for (int i = 0; i < wrappers.Length; i++)
                if (!ReferenceEquals(_env.Find(wrappers[i].Name), wrappers[i]))
                    return false;
        }
        if (!ReferenceEquals(_env.Find(node.Rec.Name), node.Rec))
            return false;
        foreach (CasesBranch b in node.Branches)
            if (b.Next is not null && !NodeCurrent(b.Next))
                return false;
        return true;
    }

    private CasesCode? DecodeCases(ConstantInfo info, bool directOnly)
    {
        if (!info.IsDeltaCandidate || info.Value is not { } value) return null;
        ExprId body = value;
        int arity = 0;
        while (_a.Kind(body) == ExprKind.Lam)
        {
            body = _a.BindingBody(body);
            arity++;
        }

        // Check if the root body is a self-recursive recursor call whose minors
        // consume common extra trailing arguments (e.g. Poly.beq', Poly.combine_mul_k',
        // Poly.denote'.go, Lean.RArray.get).
        bool canSelfRec = false;
        int recMajorPos = -1;
        int extraArity = 0;
        if (!directOnly && arity > 0)
        {
            TryAnalyzeRootRec(body, arity, out canSelfRec, out recMajorPos, out extraArity);
        }

        int minArity = arity + extraArity;
        int[] varMap = new int[arity];
        for (int i = 0; i < arity; i++) varMap[i] = i;

        int maxSlot = minArity;
        bool usedHyp = false;
        CasesNode? root = DecodeNode(
            body, arity, extraArity, minArity, varMap, nextFieldSlot: minArity, ref maxSlot,
            directOnly, isRootSelfRec: canSelfRec, remExtra: extraArity, extraSlotBase: arity,
            inlineDepth: 0, ref usedHyp);
        if (root is null)
        {
            return directOnly ? null : TryDecodeBrecOn(info, body, arity);
        }

        bool isDirect = !usedHyp && extraArity == 0 && root.Wrappers is null && root.MajorSlot >= 0;
        bool isSingleNodeFlat = !usedHyp && extraArity == 0 && !root.MajorHasLevelParam;
        foreach (CasesBranch b in root.Branches)
        {
            if (!b.IsFlatLeaf)
            {
                isDirect = false;
                if (b.Next is not null || b.LeafSlots is not null || b.TailArgExprs is not null || b.IsTailRec || b.UsesNonTailHyp)
                    isSingleNodeFlat = false;
            }
        }

        AnalyzeTreeFlags(root, out bool hasAnyWrapper, out bool wrappersAllAbbrev, out bool hasNonTailHyp);
        bool isOneDeltaCore = isDirect || (!hasAnyWrapper && !hasNonTailHyp);
        bool allWrappersAbbrev = info.Kind == ConstantKind.Definition
            && info.Reducibility == ReducibilityKind.Abbrev
            && wrappersAllAbbrev
            && !hasNonTailHyp;

        return new CasesCode(
            info, arity, extraArity, maxSlot - minArity,
            isDirect, isOneDeltaCore, allWrappersAbbrev,
            usedHyp, recMajorPos, isSingleNodeFlat, root);
    }

    private static void AnalyzeTreeFlags(
        CasesNode node, out bool hasAnyWrapper, out bool wrappersAllAbbrev, out bool hasNonTailHyp)
    {
        hasAnyWrapper = node.Wrappers is not null;
        wrappersAllAbbrev = true;
        hasNonTailHyp = false;
        if (node.Wrappers is { } wrappers)
        {
            for (int i = 0; i < wrappers.Length; i++)
            {
                ConstantInfo w = wrappers[i];
                if (w.Kind != ConstantKind.Definition || w.Reducibility != ReducibilityKind.Abbrev)
                {
                    wrappersAllAbbrev = false;
                    break;
                }
            }
        }
        foreach (CasesBranch b in node.Branches)
        {
            if (b.UsesNonTailHyp) hasNonTailHyp = true;
            if (b.Next is not null)
            {
                AnalyzeTreeFlags(b.Next, out bool cw, out bool ca, out bool ch);
                if (cw) hasAnyWrapper = true;
                if (!ca) wrappersAllAbbrev = false;
                if (ch) hasNonTailHyp = true;
            }
        }
    }

    private void TryAnalyzeRootRec(ExprId body, int arity, out bool canSelfRec, out int recMajorPos, out int extraArity)
    {
        canSelfRec = false;
        recMajorPos = -1;
        extraArity = 0;

        ref readonly Node bn = ref TermAt(body);
        if (bn.Tag != ExprKind.App) return;
        ExprId head = new(bn.C);
        ref readonly Node hn = ref TermAt(head);
        if (hn.Tag != ExprKind.Const) return;
        NameId headName = new((int)hn.A);
        ConstantInfo? headInfo = CasesDeclaration(headName);
        if (headInfo is null || headInfo.Kind != ConstantKind.Recursor
            || _a.ConstLevels(head).Length != headInfo.LevelParams.Length)
            return;

        RecursorMeta? rec = _owner.FindRecursor(headName);
        if (rec is null || (LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0)
            || rec.IsK || rec.WrittenProof != ProofMajor.Never || rec.MutualCases is not null || rec.NumMotives != 1
            || rec.ConstantMinorArity != 0 || rec.NumMinors != (uint)rec.CtorNames.Length)
            return;

        int count = 0;
        ExprId cur = body;
        while (_a.Kind(cur) == ExprKind.App) { cur = _a.AppFn(cur); count++; }
        if (count != rec.Arity) return;

        ExprId[]? rented = count <= 32 ? null : ArrayPool<ExprId>.Shared.Rent(count);
        Unsafe.SkipInit(out Inline32<ExprId> argsFrame);
        Span<ExprId> args = rented is null ? argsFrame[..count] : rented.AsSpan(0, count);
        try
        {
            ExprId walk = body;
            for (int i = count - 1; i >= 0; i--)
            {
                args[i] = _a.AppArg(walk);
                walk = _a.AppFn(walk);
            }

            ref readonly Node majorNode = ref TermAt(args[rec.MajorPosition]);
            if (majorNode.Tag != ExprKind.BVar || majorNode.A >= (uint)arity) return;
            uint majorBVar = majorNode.A;
            int majorPos = arity - 1 - (int)majorBVar;

            // Every argument of rec other than major must be independent of majorBVar
            // so that folding `rec prefix field` back to `owner args[majorPos := field]`
            // is an exact one-step delta inverse.
            bool indep = true;
            for (int i = 0; i < count; i++)
            {
                if (i != rec.MajorPosition && ExprUsesBVar(args[i], majorBVar))
                {
                    indep = false;
                    break;
                }
            }

            int minors = (int)rec.NumMinors;
            int first = (int)(rec.NumParams + rec.NumMotives);
            bool allRulesOk = indep;
            int minExtra = int.MaxValue;
            for (int c = 0; c < minors; c++)
            {
                int fields = (int)rec.CtorFieldCounts[c];
                int hyps = rec.RecursiveFields[c].Length;
                if (hyps > 0 && allRulesOk)
                {
                    if ((uint)c >= (uint)rec.RuleRightHandSides.Length) allRulesOk = false;
                    else
                    {
                        RuleShape? shape = GetRuleShape(rec, c, headInfo);
                        if (shape is null || shape.Fields != fields || shape.HypFields.Length != hyps)
                            allRulesOk = false;
                    }
                }
                int avail = CountAvailableExtraLams(args[first + c], fields + hyps, depth: 0);
                if (avail < minExtra) minExtra = avail;
            }
            if (minExtra == int.MaxValue || minExtra < 0) minExtra = 0;
            if (minExtra > 8) minExtra = 8;

            canSelfRec = allRulesOk;
            recMajorPos = allRulesOk ? majorPos : -1;
            extraArity = minExtra;
        }
        finally
        {
            if (rented is not null) ArrayPool<ExprId>.Shared.Return(rented);
        }
    }

    private int CountAvailableExtraLams(ExprId expr, int requiredBinders, int depth)
    {
        if (depth > 3) return 0;
        ExprId cur = expr;
        for (int i = 0; i < requiredBinders; i++)
        {
            if (_a.Kind(cur) != ExprKind.Lam) return 0;
            cur = _a.BindingBody(cur);
        }
        int direct = 0;
        while (_a.Kind(cur) == ExprKind.Lam && direct < 8)
        {
            cur = _a.BindingBody(cur);
            direct++;
        }
        // Peek through an inner recursor whose minors all accept further trailing lambdas
        // (e.g. Nat.rec minor taking p1, then Poly.rec taking p1 and all minors taking p2).
        int count = 0;
        ExprId head = cur;
        while (_a.Kind(head) == ExprKind.App)
        {
            head = _a.AppFn(head);
            count++;
        }
        if (_a.Kind(head) == ExprKind.Const)
        {
            NameId headName = new((int)TermAt(head).A);
            RecursorMeta? rec = _owner.FindRecursor(headName);
            if (rec is not null && !rec.IsK && rec.MutualCases is null && rec.NumMotives == 1
                && rec.ConstantMinorArity == 0 && count == rec.Arity
                && rec.NumMinors == (uint)rec.CtorNames.Length && rec.NumMinors > 0)
            {
                int first = (int)(rec.NumParams + rec.NumMotives);
                int minors = (int)rec.NumMinors;
                ExprId[] rargs = new ExprId[count];
                ExprId w = cur;
                for (int i = count - 1; i >= 0; i--) { rargs[i] = _a.AppArg(w); w = _a.AppFn(w); }
                int innerMin = int.MaxValue;
                for (int c = 0; c < minors; c++)
                {
                    int req = (int)rec.CtorFieldCounts[c] + rec.RecursiveFields[c].Length;
                    int avail = CountAvailableExtraLams(rargs[first + c], req, depth + 1);
                    if (avail < innerMin) innerMin = avail;
                }
                if (innerMin > 0 && innerMin < int.MaxValue)
                    return direct + innerMin;
            }
        }
        return direct;
    }

    private CasesNode? DecodeNode(
        ExprId expr, int arity, int extraArity, int minArity, int[] varMap, int nextFieldSlot, ref int maxSlot,
        bool directOnly, bool isRootSelfRec, int remExtra, int extraSlotBase, int inlineDepth, ref bool usedHyp)
    {
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) return null;

        ref readonly Node en = ref TermAt(expr);
        if (en.Tag != ExprKind.App) return null;
        ExprId head = new(en.C);
        ref readonly Node hn = ref TermAt(head);
        if (hn.Tag != ExprKind.Const) return null;
        NameId headName = new((int)hn.A);
        ConstantInfo? headInfo = CasesDeclaration(headName);
        if (headInfo is null) return null;
        ConstantKind hk = headInfo.Kind;
        if (hk != ConstantKind.Recursor && (directOnly || inlineDepth >= 6 || !headInfo.IsDeltaCandidate))
            return null;
        if (_a.ConstLevels(head).Length != headInfo.LevelParams.Length) return null;

        int count = 0;
        ExprId cur = expr;
        while (_a.Kind(cur) == ExprKind.App) { cur = _a.AppFn(cur); count++; }

        ExprId[]? rentedArgs = count <= 32 ? null : ArrayPool<ExprId>.Shared.Rent(count);
        Unsafe.SkipInit(out Inline32<ExprId> argsFrame);
        Span<ExprId> args = rentedArgs is null ? argsFrame[..count] : rentedArgs.AsSpan(0, count);
        try
        {
            ExprId walk = expr;
            for (int i = count - 1; i >= 0; i--)
            {
                args[i] = _a.AppArg(walk);
                walk = _a.AppFn(walk);
            }

            if (hk == ConstantKind.Recursor)
            {
                RecursorMeta? rec = _owner.FindRecursor(headName);
                if (rec is null) return null;
            if ((LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0) || rec.IsK
                || rec.WrittenProof != ProofMajor.Never || rec.MutualCases is not null || rec.NumMotives != 1
                || count < rec.Arity || rec.NumMinors != (uint)rec.CtorNames.Length)
                return null;
            if (directOnly && count != rec.Arity) return null;

            ExprId majorExprArg = args[rec.MajorPosition];
            int majorSlot = -1;
            ExprId majorExpr = default;
            int[]? majorSlots = null;
            bool majorHasLevelParam = false;
            byte natBoolOp = 0;
            int natSlotA = 0, natSlotB = 0;

            if (TryResolveSlot(majorExprArg, varMap, out int resolvedMajor) && IsPlainSlot(resolvedMajor))
            {
                majorSlot = resolvedMajor;
            }
            else if (!directOnly && TryBuildLeafSlots(majorExprArg, varMap, allowHyp: false, out int[]? mSlots, out _))
            {
                majorExpr = majorExprArg;
                majorSlots = mSlots;
                majorHasLevelParam = (_a.Flags(majorExprArg) & ExprTraits.HasLevelParam) != 0;
                TryMatchNatBoolMajor(rec, majorExprArg, varMap, out natBoolOp, out natSlotA, out natSlotB);
            }
            else return null;

            int minors = (int)rec.NumMinors;
            int first = (int)(rec.NumParams + rec.NumMotives);

            // Compute constant-minor guard for single-constructor non-recursive eliminators.
            int constMinorSlot = ConstMinorNone;
            if (rec.ConstantMinorArity != 0)
            {
                if (minors != 1 || count != rec.Arity)
                {
                    constMinorSlot = ConstMinorBail;
                }
                else
                {
                    ExprId mExpr = args[first];
                    if (TryResolveSlot(mExpr, varMap, out int ms) && IsPlainSlot(ms))
                        constMinorSlot = ms;
                    else if (_a.Kind(mExpr) == ExprKind.Lam && !rec.TryConstantMinor(_a, mExpr, out _))
                        constMinorSlot = ConstMinorNone;
                    else
                        constMinorSlot = ConstMinorBail;
                }
            }

            // Collect any trailing arguments supplied after rec.Arity (e.g. dite's reflects proof).
            int recTrail = count - rec.Arity;
            var branches = new CasesBranch[minors];
            for (int c = 0; c < minors; c++)
            {
                int fields = (int)rec.CtorFieldCounts[c];
                int hyps = rec.RecursiveFields[c].Length;
                int[] inputs = new int[fields + hyps + recTrail];
                for (int i = 0; i < fields; i++) inputs[i] = nextFieldSlot + i;

                if (hyps > 0)
                {
                    if (isRootSelfRec)
                    {
                        RuleShape? shape = GetRuleShape(rec, c, headInfo);
                        if (shape is null || shape.Fields != fields || shape.HypFields.Length != hyps)
                            return null;
                        for (int i = 0; i < hyps; i++)
                            inputs[fields + i] = HypSlotTag | (nextFieldSlot + shape.HypFields[i]);
                    }
                    else
                    {
                        for (int i = 0; i < hyps; i++) inputs[fields + i] = Hypothesis;
                    }
                }

                List<ExprId>? trailClosed = null;
                List<ExprId>? trailOpen = null;
                for (int t = 0; t < recTrail; t++)
                {
                    ExprId ta = args[rec.Arity + t];
                    if (TryResolveSlot(ta, varMap, out int ts) && !IsHypSlot(ts) && !IsExprArgSlot(ts))
                    {
                        inputs[fields + hyps + t] = ts;
                    }
                    else if (IsGroundClosed(ta))
                    {
                        trailClosed ??= new List<ExprId>(2);
                        inputs[fields + hyps + t] = ~trailClosed.Count;
                        trailClosed.Add(ta);
                    }
                    else if (!directOnly)
                    {
                        trailOpen ??= new List<ExprId>(2);
                        inputs[fields + hyps + t] = ExprArgTag | trailOpen.Count;
                        trailOpen.Add(ta);
                    }
                    else return null;
                }

                int childNext = nextFieldSlot + fields;
                if (childNext > maxSlot) maxSlot = childNext;

                CasesBranch? branch = DecodeBranch(
                    args[first + c], arity, extraArity, minArity, varMap, inputs,
                    trailClosed is null ? [] : [.. trailClosed],
                    trailOpen is null ? null : [.. trailOpen],
                    fieldSlotStart: fields > 0 ? nextFieldSlot - minArity : -1,
                    expectedRecBinders: fields + hyps,
                    isDirectRec: recTrail == 0,
                    childNextSlot: childNext,
                    ref maxSlot,
                    allowNested: !directOnly && recTrail == 0,
                    allowGeneralLeaf: !directOnly,
                    remExtra: remExtra,
                    extraSlotBase: extraSlotBase,
                    inlineDepth: inlineDepth,
                    ref usedHyp);
                if (branch is null) return null;
                branches[c] = branch;
            }
            return new CasesNode(
                wrappers: null, rec: headInfo, recArity: rec.Arity, majorSlot, branches,
                constMinorSlot, majorExpr, majorSlots, majorHasLevelParam,
                natBoolOp, natSlotA, natSlotB);
        }

        if (directOnly || inlineDepth >= 6) return null;
        CasesCode? inner = CasesForInfo(headInfo, directOnly: false);
        if (inner is null || !inner.IsSingleNodeFlat || inner.Root is null || count < inner.Arity) return null;
        CasesNode innerRoot = inner.Root;
        if (innerRoot.MajorHasLevelParam) return null;

        RecursorMeta? innerRec = _owner.FindRecursor(innerRoot.Rec.Name);
        if (innerRec is null || innerRec.NumMinors != (uint)innerRoot.Branches.Length) return null;

        // Map innerRoot's major (either slot or expression) into the caller's varMap.
        int outerMajorSlot = -1;
        ExprId outerMajorExpr = default;
        int[]? outerMajorSlots = null;
        bool outerMajorHasLevelParam = false;
        byte outerNatBoolOp = 0;
        int outerNatSlotA = 0, outerNatSlotB = 0;

        if (innerRoot.MajorSlot >= 0)
        {
            if (innerRoot.MajorSlot >= inner.Arity) return null;
            ExprId majArg = args[innerRoot.MajorSlot];
            if (TryResolveSlot(majArg, varMap, out int resolvedMaj) && IsPlainSlot(resolvedMaj))
            {
                outerMajorSlot = resolvedMaj;
            }
            else if (TryBuildLeafSlots(majArg, varMap, allowHyp: false, out int[]? mSlots, out _))
            {
                outerMajorExpr = majArg;
                outerMajorSlots = mSlots;
                outerMajorHasLevelParam = (_a.Flags(majArg) & ExprTraits.HasLevelParam) != 0;
                TryMatchNatBoolMajor(innerRec, majArg, varMap, out outerNatBoolOp, out outerNatSlotA, out outerNatSlotB);
            }
            else return null;
        }
        else if (innerRoot.MajorSlots is { } innerMSlots)
        {
            // Remap innerRoot's MajorExpr slots through caller's args[0..inner.Arity-1].
            // Every referenced inner slot must map to a caller slot (or ground closed).
            int[] remapped = new int[innerMSlots.Length];
            for (int i = 0; i < innerMSlots.Length; i++)
            {
                int s = innerMSlots[i];
                if (s == UnusedSlot) { remapped[i] = UnusedSlot; continue; }
                if (s < 0 || s >= inner.Arity) return null;
                if (!TryResolveSlot(args[s], varMap, out int mapped) || !IsPlainSlot(mapped))
                    return null;
                remapped[i] = mapped;
            }
            outerMajorExpr = innerRoot.MajorExpr;
            outerMajorSlots = remapped;
            outerMajorHasLevelParam = false;
            if (innerRoot.NatBoolOp != 0 && innerRoot.NatSlotA < inner.Arity && innerRoot.NatSlotB < inner.Arity
                && TryResolveSlot(args[innerRoot.NatSlotA], varMap, out int na) && IsPlainSlot(na)
                && TryResolveSlot(args[innerRoot.NatSlotB], varMap, out int nb) && IsPlainSlot(nb))
            {
                outerNatBoolOp = innerRoot.NatBoolOp;
                outerNatSlotA = na;
                outerNatSlotB = nb;
            }
        }
        else return null;

        // Remap innerRoot's constant-minor guard.
        int outerConstMinor = innerRoot.ConstMinorSlot;
        if (outerConstMinor >= 0)
        {
            if (outerConstMinor >= inner.Arity) outerConstMinor = ConstMinorBail;
            else
            {
                ExprId fwdMinor = args[outerConstMinor];
                if (TryResolveSlot(fwdMinor, varMap, out int ms) && IsPlainSlot(ms))
                    outerConstMinor = ms;
                else if (_a.Kind(fwdMinor) == ExprKind.Lam && !innerRec.TryConstantMinor(_a, fwdMinor, out _))
                    outerConstMinor = ConstMinorNone;
                else
                    outerConstMinor = ConstMinorBail;
            }
        }

        // Compose wrapper validation chain: [headInfo, ...innerRoot.Wrappers].
        ConstantInfo[] outerWrappers;
        if (innerRoot.Wrappers is null)
        {
            outerWrappers = [headInfo];
        }
        else
        {
            outerWrappers = new ConstantInfo[innerRoot.Wrappers.Length + 1];
            outerWrappers[0] = headInfo;
            innerRoot.Wrappers.CopyTo(outerWrappers, 1);
        }

        int wrapTrail = count - inner.Arity;
        int n = innerRoot.Branches.Length;
        var outerBranches = new CasesBranch[n];
        for (int c = 0; c < n; c++)
        {
            CasesBranch ib = innerRoot.Branches[c];
            int fields = (int)innerRec.CtorFieldCounts[c];
            int childNext = nextFieldSlot + fields;
            if (childNext > maxSlot) maxSlot = childNext;

            // Ground-constant leaf inside inner wrapper (e.g. Bool.and's false branch -> Bool.false).
            if (ib.Alt < 0)
            {
                if (ib.Program.Length != 0 || wrapTrail != 0) return null;
                outerBranches[c] = new CasesBranch(
                    ib.ExpectedRecBinders,
                    fieldSlotStart: fields > 0 ? nextFieldSlot - minArity : -1,
                    next: null,
                    alt: ib.Alt,
                    program: [],
                    closed: ib.Closed);
                continue;
            }
            if (ib.Alt >= inner.Arity) return null;

            int progLen = ib.Program.Length;
            int[] mappedInputs = new int[progLen + wrapTrail];
            bool allFields = ib.Closed.Length == 0 && ib.ExprArgs is null && wrapTrail == 0;
            var closedIn = ib.Closed.Length == 0 ? null : new List<ExprId>(ib.Closed);
            List<ExprId>? openIn = null;

            for (int i = 0; i < progLen; i++)
            {
                int src = ib.Program[i];
                if (src < 0)
                {
                    mappedInputs[i] = src;
                    allFields = false;
                }
                else if (IsExprArgSlot(src))
                {
                    // An open argument expression from inner (e.g. dite's Decidable.reflects_decide).
                    // Mark as UnusedSlot if the caller's branch lambda discards it; otherwise bail.
                    mappedInputs[i] = UnusedSlot;
                    allFields = false;
                }
                else if (src >= inner.Arity)
                {
                    mappedInputs[i] = nextFieldSlot + (src - inner.Arity);
                }
                else
                {
                    allFields = false;
                    ExprId forwarded = args[src];
                    if (TryResolveSlot(forwarded, varMap, out int resolved) && !IsHypSlot(resolved) && !IsExprArgSlot(resolved))
                    {
                        mappedInputs[i] = resolved;
                    }
                    else if (IsGroundClosed(forwarded))
                    {
                        closedIn ??= new List<ExprId>(2);
                        mappedInputs[i] = ~closedIn.Count;
                        closedIn.Add(forwarded);
                    }
                    else
                    {
                        openIn ??= new List<ExprId>(2);
                        mappedInputs[i] = ExprArgTag | openIn.Count;
                        openIn.Add(forwarded);
                    }
                }
            }

            for (int t = 0; t < wrapTrail; t++)
            {
                ExprId ta = args[inner.Arity + t];
                if (TryResolveSlot(ta, varMap, out int resolved) && !IsHypSlot(resolved) && !IsExprArgSlot(resolved))
                {
                    mappedInputs[progLen + t] = resolved;
                }
                else if (IsGroundClosed(ta))
                {
                    closedIn ??= new List<ExprId>(2);
                    mappedInputs[progLen + t] = ~closedIn.Count;
                    closedIn.Add(ta);
                }
                else
                {
                    openIn ??= new List<ExprId>(2);
                    mappedInputs[progLen + t] = ExprArgTag | openIn.Count;
                    openIn.Add(ta);
                }
            }

            CasesBranch? branch = DecodeBranch(
                args[ib.Alt], arity, extraArity, minArity, varMap, mappedInputs,
                closedIn is null ? [] : [.. closedIn],
                openIn is null ? null : [.. openIn],
                fieldSlotStart: fields > 0 ? nextFieldSlot - minArity : -1,
                expectedRecBinders: ib.ExpectedRecBinders,
                isDirectRec: false,
                childNextSlot: childNext,
                ref maxSlot,
                allowNested: allFields || (openIn is null && closedIn is null),
                allowGeneralLeaf: true,
                remExtra: remExtra,
                extraSlotBase: extraSlotBase,
                inlineDepth: inlineDepth + 1,
                ref usedHyp);
            if (branch is null) return null;
            outerBranches[c] = branch;
        }
            return new CasesNode(
                outerWrappers, innerRoot.Rec, innerRoot.RecArity, outerMajorSlot, outerBranches,
                outerConstMinor, outerMajorExpr, outerMajorSlots, outerMajorHasLevelParam,
                outerNatBoolOp, outerNatSlotA, outerNatSlotB);
        }
        finally
        {
            if (rentedArgs is not null) ArrayPool<ExprId>.Shared.Return(rentedArgs);
        }
    }

    private void TryMatchNatBoolMajor(
        RecursorMeta rec, ExprId majorExpr, int[] varMap, out byte op, out int slotA, out int slotB)
    {
        op = 0;
        slotA = 0;
        slotB = 0;
        if (_nat is null || rec.NumMinors != 2
            || rec.CtorNames[0] != _nat.BoolFalse || rec.CtorNames[1] != _nat.BoolTrue)
            return;
        ref readonly Node app2 = ref TermAt(majorExpr);
        if (app2.Tag != ExprKind.App) return;
        ref readonly Node app1 = ref TermAt(new ExprId(app2.A));
        if (app1.Tag != ExprKind.App) return;
        ref readonly Node hd = ref TermAt(new ExprId(app1.A));
        if (hd.Tag != ExprKind.Const || hd.B != 0) return;
        NameId opName = new((int)hd.A);
        byte kind = opName == _nat.Ble ? (byte)1 : opName == _nat.Beq ? (byte)2 : (byte)0;
        if (kind == 0) return;
        if (!TryResolveSlot(new ExprId(app1.B), varMap, out int sa) || !IsPlainSlot(sa)) return;
        if (!TryResolveSlot(new ExprId(app2.B), varMap, out int sb) || !IsPlainSlot(sb)) return;
        op = kind;
        slotA = sa;
        slotB = sb;
    }

    private CasesBranch? DecodeBranch(
        ExprId minor,
        int arity,
        int extraArity,
        int minArity,
        int[] varMap,
        int[] inputs,
        ExprId[] closedIn,
        ExprId[]? openIn,
        int fieldSlotStart,
        int expectedRecBinders,
        bool isDirectRec,
        int childNextSlot,
        ref int maxSlot,
        bool allowNested,
        bool allowGeneralLeaf,
        int remExtra,
        int extraSlotBase,
        int inlineDepth,
        ref bool usedHyp)
    {
        // Pass-through: minor directly names an existing variable (no wrapper lambdas).
        if (remExtra == 0 && TryResolveSlot(minor, varMap, out int directAlt) && Array.IndexOf(inputs, Hypothesis) < 0)
        {
            // Verify no input is discarded/unmapped, and no HypSlotTag unless tail-rec valid.
            bool hasUnmapped = false;
            bool hasHypInput = false;
            for (int i = 0; i < inputs.Length; i++)
            {
                if (inputs[i] == UnusedSlot) { hasUnmapped = true; break; }
                if (IsHypSlot(inputs[i])) hasHypInput = true;
            }
            if (!hasUnmapped && !hasHypInput)
            {
                bool altIsHyp = IsHypSlot(directAlt);
                if (altIsHyp)
                {
                    if (inputs.Length != extraArity || openIn is not null) return null;
                    usedHyp = true;
                    return new CasesBranch(
                        isDirectRec ? -1 : expectedRecBinders,
                        fieldSlotStart,
                        next: null,
                        alt: directAlt,
                        program: inputs,
                        closed: closedIn,
                        isTailRec: true);
                }

                int[]? exprArgSlots = null;
                bool exprArgsHaveLevelParam = false;
                if (openIn is not null)
                {
                    if (!BuildOpenArgSlots(openIn, varMap, out exprArgSlots, out exprArgsHaveLevelParam))
                        return null;
                }
                return new CasesBranch(
                    isDirectRec ? -1 : expectedRecBinders,
                    fieldSlotStart,
                    next: null,
                    alt: directAlt,
                    program: inputs,
                    closed: closedIn,
                    exprArgs: openIn,
                    exprArgSlots: exprArgSlots,
                    exprArgsHaveLevelParam: exprArgsHaveLevelParam);
            }
        }

        int depth = inputs.Length;
        ExprId inner = minor;
        for (int i = 0; i < depth; i++)
        {
            if (_a.Kind(inner) != ExprKind.Lam) return null;
            inner = _a.BindingBody(inner);
        }

        // Consume as many of the remaining common extra trailing arguments as this minor binds.
        int peeledExtra = 0;
        while (peeledExtra < remExtra && _a.Kind(inner) == ExprKind.Lam)
        {
            inner = _a.BindingBody(inner);
            peeledExtra++;
        }
        int nextRemExtra = remExtra - peeledExtra;
        int nextExtraBase = extraSlotBase + peeledExtra;

        int totalAdded = depth + peeledExtra;
        int[] extMap;
        if (totalAdded == 0)
        {
            extMap = varMap;
        }
        else
        {
            extMap = new int[varMap.Length + totalAdded];
            varMap.CopyTo(extMap, 0);
            inputs.CopyTo(extMap, varMap.Length);
            for (int i = 0; i < peeledExtra; i++)
                extMap[varMap.Length + depth + i] = extraSlotBase + i;
        }

        // If any input was openIn (ExprArgTag), reject if the minor actually uses it in a nested/general node
        // (for flat leaves or unused binders like `ite`'s `λ _. t`, UnusedSlot / discarded ExprArgTag is ignored!).
        bool hasExprArgInExt = openIn is not null;

        // Check for a nested decision node first when allowed.
        int count = 0;
        ExprId head = inner;
        while (_a.Kind(head) == ExprKind.App)
        {
            head = _a.AppFn(head);
            count++;
        }

        if (allowNested && !hasExprArgInExt && _a.Kind(head) == ExprKind.Const)
        {
            CasesNode? nested = DecodeNode(
                inner, arity, extraArity, minArity, extMap, childNextSlot, ref maxSlot,
                directOnly: false, isRootSelfRec: false,
                remExtra: nextRemExtra, extraSlotBase: nextExtraBase,
                inlineDepth: inlineDepth, ref usedHyp);
            if (nested is not null)
                return new CasesBranch(expectedRecBinders, fieldSlotStart, nested, alt: 0, program: [], closed: []);
        }

        // All remaining extra trailing lambdas must have been consumed before reaching a leaf.
        if (nextRemExtra != 0) return null;

        // Fast path: flat leaf or tail-recursive leaf.
        if (TryDecodeFlatOrTailLeaf(
            inner, head, count, extraArity, extMap, closedIn, openIn, varMap,
            expectedRecBinders, fieldSlotStart, out CasesBranch? flat, ref usedHyp))
            return flat;

        // General leaf: arbitrary expression evaluated via EvalRev against active slots.
        if (!allowGeneralLeaf || hasExprArgInExt) return null;
        if (!TryBuildLeafSlots(inner, extMap, allowHyp: true, out int[]? leafSlots, out bool leafUsesHyp)) return null;
        if (leafUsesHyp) usedHyp = true;

        bool hasLevelParam = (_a.Flags(inner) & ExprTraits.HasLevelParam) != 0;
        return new CasesBranch(
            expectedRecBinders,
            fieldSlotStart,
            next: null,
            alt: 0,
            program: [],
            closed: closedIn,
            leafExpr: inner,
            leafSlots: leafSlots,
            leafHasLevelParam: hasLevelParam,
            usesNonTailHyp: leafUsesHyp);
    }

    private bool BuildOpenArgSlots(ExprId[] openIn, int[] varMap, out int[]? combinedSlots, out bool hasLevelParam)
    {
        combinedSlots = null;
        hasLevelParam = false;
        int mapLen = varMap.Length;
        int[]? merged = null;
        for (int k = 0; k < openIn.Length; k++)
        {
            ExprId e = openIn[k];
            if ((_a.Flags(e) & ExprTraits.HasLevelParam) != 0) hasLevelParam = true;
            if (!TryBuildLeafSlots(e, varMap, allowHyp: false, out int[]? s, out _)) return false;
            if (s!.Length > 0)
            {
                if (merged is null)
                {
                    merged = new int[mapLen];
                    Array.Fill(merged, UnusedSlot);
                }
                for (int i = 0; i < s.Length; i++)
                    if (s[i] != UnusedSlot) merged[i] = s[i];
            }
        }
        combinedSlots = merged ?? [];
        return true;
    }

    private bool TryDecodeFlatOrTailLeaf(
        ExprId inner, ExprId head, int count, int extraArity, int[] extMap, ExprId[] closedIn,
        ExprId[]? openIn, int[] outerVarMap,
        int expectedRecBinders, int fieldSlotStart, out CasesBranch? branch, ref bool usedHyp)
    {
        branch = null;
        List<ExprId>? more = closedIn.Length == 0 ? null : new List<ExprId>(closedIn);
        int altSlot;
        bool altIsHyp = false;
        if (TryResolveSlot(head, extMap, out int headSlot))
        {
            if (IsExprArgSlot(headSlot)) return false;
            altSlot = headSlot;
            altIsHyp = IsHypSlot(headSlot);
        }
        else if (IsGroundClosed(head))
        {
            more ??= new List<ExprId>(2);
            altSlot = ~more.Count;
            more.Add(head);
        }
        else return false;

        // Tail-recursive call: `ih arg_0 ... arg_{extraArity-1}` (exact extraArity args).
        if (altIsHyp)
        {
            if (count != extraArity || openIn is not null) return false;
            int[] sources = count == 0 ? [] : new int[count];
            bool allFlat = true;
            ExprId walkT = inner;
            ExprId[]? tailExprs = null;
            for (int i = count - 1; i >= 0; i--)
            {
                ExprId arg = _a.AppArg(walkT);
                walkT = _a.AppFn(walkT);
                if (TryResolveSlot(arg, extMap, out int argSlot) && !IsHypSlot(argSlot) && !IsExprArgSlot(argSlot))
                {
                    sources[i] = argSlot;
                }
                else if (IsGroundClosed(arg))
                {
                    more ??= new List<ExprId>(2);
                    sources[i] = ~more.Count;
                    more.Add(arg);
                }
                else
                {
                    allFlat = false;
                    tailExprs ??= new ExprId[count];
                    tailExprs[i] = arg;
                }
            }

            if (allFlat)
            {
                usedHyp = true;
                branch = new CasesBranch(
                    expectedRecBinders,
                    fieldSlotStart,
                    next: null,
                    alt: altSlot,
                    program: sources,
                    closed: more is null ? [] : [.. more],
                    isTailRec: true);
                return true;
            }

            // Compound tail-call arguments (e.g. Poly.denote'.go `ih (acc + k * var)`).
            // Collect all `count` argument expressions and build one shared LeafSlots map.
            walkT = inner;
            for (int i = count - 1; i >= 0; i--)
            {
                tailExprs![i] = _a.AppArg(walkT);
                walkT = _a.AppFn(walkT);
            }
            int[]? merged = null;
            bool anyLevelParam = false;
            bool anyNonTailHyp = false;
            for (int i = 0; i < count; i++)
            {
                ExprId te = tailExprs![i];
                if ((_a.Flags(te) & ExprTraits.HasLevelParam) != 0) anyLevelParam = true;
                if (!TryBuildLeafSlots(te, extMap, allowHyp: true, out int[]? ts, out bool tHyp)) return false;
                if (tHyp) anyNonTailHyp = true;
                if (ts!.Length > 0)
                {
                    if (merged is null)
                    {
                        merged = new int[extMap.Length];
                        Array.Fill(merged, UnusedSlot);
                    }
                    for (int k = 0; k < ts.Length; k++)
                        if (ts[k] != UnusedSlot) merged[k] = ts[k];
                }
            }
            usedHyp = true;
            branch = new CasesBranch(
                expectedRecBinders,
                fieldSlotStart,
                next: null,
                alt: altSlot,
                program: [],
                closed: closedIn,
                leafSlots: merged ?? [],
                leafHasLevelParam: anyLevelParam,
                isTailRec: true,
                usesNonTailHyp: anyNonTailHyp,
                tailArgExprs: tailExprs);
            return true;
        }

        int[] progSources = count == 0 ? [] : new int[count];
        bool usesOpenArg = false;
        bool usesHypArg = false;
        ExprId walk = inner;
        for (int i = count - 1; i >= 0; i--)
        {
            ExprId arg = _a.AppArg(walk);
            walk = _a.AppFn(walk);
            if (TryResolveSlot(arg, extMap, out int argSlot))
            {
                if (IsExprArgSlot(argSlot)) usesOpenArg = true;
                else if (IsHypSlot(argSlot)) usesHypArg = true;
                progSources[i] = argSlot;
            }
            else if (IsGroundClosed(arg))
            {
                more ??= new List<ExprId>(2);
                progSources[i] = ~more.Count;
                more.Add(arg);
            }
            else return false;
        }

        int[]? exprSlots = null;
        bool exprHasLevel = false;
        if (usesOpenArg)
        {
            if (openIn is null || !BuildOpenArgSlots(openIn, outerVarMap, out exprSlots, out exprHasLevel))
                return false;
        }
        if (usesHypArg) usedHyp = true;

        branch = new CasesBranch(
            expectedRecBinders,
            fieldSlotStart,
            next: null,
            alt: altSlot,
            program: progSources,
            closed: more is null ? [] : [.. more],
            usesNonTailHyp: usesHypArg,
            exprArgs: usesOpenArg ? openIn : null,
            exprArgSlots: exprSlots,
            exprArgsHaveLevelParam: exprHasLevel);
        return true;
    }

    // Determine which slots of extMap are referenced by expr and reject any reference
    // to a forbidden Hypothesis, UnusedSlot, or ExprArgTag. Runs once per decoded definition.
    private bool TryBuildLeafSlots(ExprId expr, int[] extMap, bool allowHyp, out int[]? leafSlots, out bool usesHyp)
    {
        leafSlots = null;
        usesHyp = false;
        int mapLen = extMap.Length;
        ref readonly Node root = ref TermAt(expr);
        uint loose = root.LooseBVars;
        if (loose == 0)
        {
            leafSlots = [];
            return true;
        }
        if (loose > (uint)mapLen) return false;

        var slots = new int[mapLen];
        Array.Fill(slots, UnusedSlot);

        uint mask = root.Support;
        if ((mask & ExprArena.SupportWideBit) == 0 && loose <= 31)
        {
            while (mask != 0)
            {
                int bvar = System.Numerics.BitOperations.TrailingZeroCount(mask);
                int idx = mapLen - 1 - bvar;
                int mapped = extMap[idx];
                if (mapped == Hypothesis || IsExprArgSlot(mapped)) return false;
                if (IsHypSlot(mapped))
                {
                    if (!allowHyp) return false;
                    usesHyp = true;
                }
                slots[idx] = mapped;
                mask &= mask - 1;
            }
            leafSlots = slots;
            return true;
        }

        ReadOnlySpan<ulong> wide = GetWideSupport(expr);
        for (int w = 0; w < wide.Length; w++)
        {
            ulong bits = wide[w];
            int bitBase = w << 6;
            while (bits != 0)
            {
                int bvar = bitBase + System.Numerics.BitOperations.TrailingZeroCount(bits);
                if (bvar >= mapLen) return false;
                int idx = mapLen - 1 - bvar;
                int mapped = extMap[idx];
                if (mapped == Hypothesis || IsExprArgSlot(mapped)) return false;
                if (IsHypSlot(mapped))
                {
                    if (!allowHyp) return false;
                    usesHyp = true;
                }
                slots[idx] = mapped;
                bits &= bits - 1;
            }
        }
        leafSlots = slots;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryResolveSlot(ExprId e, int[] varMap, out int slot)
    {
        slot = 0;
        ref readonly Node n = ref TermAt(e);
        if (n.Tag != ExprKind.BVar || n.A >= (uint)varMap.Length) return false;
        int resolved = varMap[varMap.Length - 1 - (int)n.A];
        if (resolved == Hypothesis) return false;
        slot = resolved;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool IsGroundClosed(ExprId e)
    {
        ref readonly Node n = ref TermAt(e);
        return n.Loose == 0 && (n.Flags & ExprTraits.HasLevelParam) == 0 && !_a.HasFVar(e);
    }

    /// <summary>
    /// Reduces a saturated application of a cases-shaped or self-recursive definition
    /// whose major premises reach constructors. The result is the one the delta steps,
    /// the recursor steps and the beta steps through the wrappers would produce. Any
    /// other outcome leaves the ordinary unfolding to the caller.
    /// </summary>
    // Modes for TryReduceCases:
    //   0 = full Whnf (arbitrary delta + core steps)
    //   1 = strict one-delta + WhnfCore(cheapProj: true) (IsOneDeltaCore only)
    //   2 = multi-step Abbrev + WhnfCore(cheapProj: true) when opposite LazyDelta side is non-Abbrev
    private bool TryReduceCases(uint val, out uint result, byte deltaMode = 0)
    {
        result = 0;
        ref readonly ValNode n = ref base.ValueAt(val);
        if (n.Kind != ValKind.NeuApp) return false;
        uint headVal = n.A;
        ref readonly ValNode hn = ref base.ValueAt(headVal);
        if (hn.Kind != ValKind.NeuConst) return false;
        ConstantInfo? info = FindConstant(new NameId((int)hn.A));
        if (info is null) return false;
        var args = new SpineCaseArgs((int)n.B, (int)n.C);
        return TryReduceCasesCore(info, hn.B, ref args, [], out result, deltaMode, headVal, !base.IsOpen(val));
    }

    private bool TryReduceCasesWithInfo(
        uint val, uint headVal, ConstantInfo info, uint levelListId, int spineStart, int spineLen,
        out uint result, byte deltaMode = 0)
    {
        var args = new SpineCaseArgs(spineStart, spineLen);
        return TryReduceCasesCore(info, levelListId, ref args, [], out result, deltaMode, headVal, !base.IsOpen(val));
    }

    // The arguments of a cases-shaped call, read by position.
    private interface ICaseArgs
    {
        int Count { get; }
        uint Get(ValueChecker checker, int index);
    }

    private readonly struct SpineCaseArgs(int start, int count) : ICaseArgs
    {
        public int Count => count;
        public uint Get(ValueChecker checker, int index) => checker.SpinePool[start + index];
    }

    // Arguments still in a definition body, evaluated lazily directly against the
    // caller's spine slice via EvalRev (zero BindCall / EnvFrame / Graph allocations).
    private ref struct SpineBodyCaseArgs(ExprId[] exprs, int[] places, int spineStart, int arity, uint sub, Span<uint> values) : ICaseArgs
    {
        private readonly Span<uint> _values = values;
        public readonly int Count => exprs.Length;
        public readonly uint Get(ValueChecker checker, int index)
        {
            uint known = _values[index];
            if (known != 0) return known - 1;
            uint value;
            int place = places[index];
            if (place >= 0)
            {
                checker.CountTraverse();
                value = checker.SpinePool[spineStart + place];
                _values[index] = value + 1;
                return value;
            }
            ExprId e = exprs[index];
            ref readonly Node n = ref checker._a[e];
            if (n.Tag == ExprKind.BVar)
            {
                checker.CountTraverse();
                value = n.A < (uint)arity
                    ? checker.SpinePool[spineStart + arity - 1 - (int)n.A]
                    : LooseArgument(n.A);
            }
            else if (n.Tag == ExprKind.Const)
            {
                checker.CountTraverse();
                value = checker.EvalConst(e, in n, sub);
            }
            else if (n.Loose == 0)
            {
                value = checker.Eval(e, ValueStore.EmptyEnv, sub);
            }
            else
            {
                value = checker.EvalRev(e, checker.SpinePool.AsSpan(spineStart, arity), sub, checker.NextRevEpoch());
            }
            _values[index] = value + 1;
            return value;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ReadCaseSlot<T>(
        int slot, int minArity, bool useWorkArgs, ref T args, scoped ReadOnlySpan<uint> workArgs, scoped ReadOnlySpan<uint> fieldSlots)
        where T : ICaseArgs, allows ref struct
    {
        if (slot < minArity)
            return useWorkArgs ? workArgs[slot] : args.Get(this, slot);
        return fieldSlots[slot - minArity];
    }

    private uint MaterializeCaseHyp(
        CasesCode code, NameId name, uint levelListId, ref uint ownerHead,
        ReadOnlySpan<uint> workArgs, uint fieldVal)
    {
        if (ownerHead == uint.MaxValue)
            ownerHead = base.MkConst(name, levelListId);
        int arity = code.Arity;
        uint[]? rented = arity <= 16 ? null : ArrayPool<uint>.Shared.Rent(arity);
        Span<uint> ihArgs = rented is null ? stackalloc uint[arity] : rented.AsSpan(0, arity);
        try
        {
            workArgs[..arity].CopyWords(ihArgs);
            ihArgs[code.RecMajorPos] = fieldVal;
            return base.MkApp(ownerHead, ihArgs);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    private uint MaterializeFoldedCall<T>(
        CasesCode code, NameId name, uint levelListId, ref uint ownerHead,
        scoped ReadOnlySpan<uint> workArgs, ref T args, int spineLen, scoped ReadOnlySpan<uint> tail)
        where T : ICaseArgs, allows ref struct
    {
        if (ownerHead == uint.MaxValue)
            ownerHead = base.MkConst(name, levelListId);
        int extra = spineLen - code.MinArity;
        int total = code.MinArity + extra + tail.Length;
        uint[]? rented = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Unsafe.SkipInit(out Inline32<uint> callArgsFrame);
        Span<uint> callArgs = rented is null ? callArgsFrame[..total] : rented.AsSpan(0, total);
        try
        {
            workArgs[..code.MinArity].CopyWords(callArgs);
            for (int i = 0; i < extra; i++)
                callArgs[code.MinArity + i] = args.Get(this, code.MinArity + i);
            tail.CopyWords(callArgs[(code.MinArity + extra)..]);
            return base.MkApp(ownerHead, callArgs);
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalCaseMajorExpr<T>(
        CasesCode code, CasesNode node, uint levelListId, bool isRec,
        ref T args, scoped ReadOnlySpan<uint> workArgs, scoped ReadOnlySpan<uint> fieldSlots)
        where T : ICaseArgs, allows ref struct
    {
        uint majorSub = node.MajorHasLevelParam && levelListId != ValueStore.EmptyLevelList
            ? base.InternSubForConst(code.Owner.Name, code.Owner.LevelParams, levelListId)
            : ValueStore.EmptySub;
        int[] mSlots = node.MajorSlots!;
        if (mSlots.Length == 0)
            return Eval(node.MajorExpr, ValueStore.EmptyEnv, majorSub);

        int minArity = code.MinArity;
        uint[]? rentedMEnv = mSlots.Length <= 32 ? null : ArrayPool<uint>.Shared.Rent(mSlots.Length);
        Unsafe.SkipInit(out Inline32<uint> mRevFrame);
        Span<uint> mRev = rentedMEnv is null ? mRevFrame[..mSlots.Length] : rentedMEnv.AsSpan(0, mSlots.Length);
        try
        {
            for (int i = 0; i < mSlots.Length; i++)
            {
                int s = mSlots[i];
                mRev[i] = s == UnusedSlot ? ValueStore.DummyVal
                    : ReadCaseSlot(s, minArity, isRec, ref args, workArgs, fieldSlots);
            }
            return EvalRev(node.MajorExpr, mRev, majorSub, NextRevEpoch());
        }
        finally
        {
            if (rentedMEnv is not null) ArrayPool<uint>.Shared.Return(rentedMEnv);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void EvalTailRecExprArgs<T>(
        CasesCode code, CasesBranch leaf, NameId name, uint levelListId, ref uint ownerHead,
        ref T args, scoped ReadOnlySpan<uint> workArgs, scoped ReadOnlySpan<uint> fieldSlots, scoped Span<uint> newExtras)
        where T : ICaseArgs, allows ref struct
    {
        int minArity = code.MinArity;
        int extraArity = code.ExtraArity;
        ExprId[] tailExprs = leaf.TailArgExprs!;
        int[] tSlots = leaf.LeafSlots!;
        uint leafSub = leaf.LeafHasLevelParam && levelListId != ValueStore.EmptyLevelList
            ? base.InternSubForConst(code.Owner.Name, code.Owner.LevelParams, levelListId)
            : ValueStore.EmptySub;
        uint[]? rentedEnv = tSlots.Length <= 32 ? null : ArrayPool<uint>.Shared.Rent(tSlots.Length);
        Unsafe.SkipInit(out Inline32<uint> revEnvFrame);
        Span<uint> revEnv = rentedEnv is null ? revEnvFrame[..tSlots.Length] : rentedEnv.AsSpan(0, tSlots.Length);
        try
        {
            for (int i = 0; i < tSlots.Length; i++)
            {
                int s = tSlots[i];
                if (s == UnusedSlot) revEnv[i] = ValueStore.DummyVal;
                else if (IsHypSlot(s))
                    revEnv[i] = MaterializeCaseHyp(code, name, levelListId, ref ownerHead, workArgs, fieldSlots[(s & SlotPayloadMask) - minArity]);
                else if (s >= 0) revEnv[i] = ReadCaseSlot(s, minArity, true, ref args, workArgs, fieldSlots);
                else revEnv[i] = Eval(leaf.Closed[~s], ValueStore.EmptyEnv, ValueStore.EmptySub);
            }
            uint epoch = NextRevEpoch();
            for (int i = 0; i < extraArity; i++)
                newExtras[i] = EvalRev(tailExprs[i], revEnv, leafSub, epoch);
        }
        finally
        {
            if (rentedEnv is not null) ArrayPool<uint>.Shared.Return(rentedEnv);
        }
    }

    // The selection made by TryReduceCases. Trailing arguments of an
    // enclosing unfolded call follow the call's own extra arguments.
    private bool TryReduceCasesCore<T>(
        ConstantInfo info, uint levelListId, ref T args, ReadOnlySpan<uint> tail, out uint result,
        byte deltaMode = 0, uint ownerHead = uint.MaxValue, bool isClosedCall = false)
        where T : ICaseArgs, allows ref struct
    {
        result = 0;
        int spineLen = args.Count;
        CasesCode? code = CasesForInfo(info);
        if (code is null || spineLen < code.MinArity) return false;
        if (deltaMode == 1 && !code.IsOneDeltaCore) return false;
        if (deltaMode == 2 && !code.IsOneDeltaCore && !code.AllWrappersAbbrev) return false;

        if (!ReferenceEquals(info, code.Owner) || base.LevelListLen[levelListId] != info.LevelParams.Length)
            return false;

        NameId name = info.Name;
        if (code.BrecPlan is { } brecPlan)
        {
            if (_lastWasDirect) return false;
            return TryReduceBrecPlan(code, brecPlan, name, levelListId, ref args, tail, out result);
        }
        CasesNode rootNode = code.Root!;

        int minArity = code.MinArity;
        bool isRec = code.IsRecursive;
        int maxFields = code.MaxFieldSlots;
        int workLen = isRec ? minArity : 0;
        int extraLen = isRec && code.ExtraArity > 0 ? code.ExtraArity : 0;
        int totalTemp = maxFields + workLen + extraLen;
        int tempBase = _planTempTop;
        if (tempBase + totalTemp > _planTempBuf.Length) GrowPlanTempBuf(tempBase + totalTemp);
        _planTempTop = tempBase + totalTemp;
        try
        {
            uint[] tempBuf = _planTempBuf;
            Span<uint> fieldSlots = tempBuf.AsSpan(tempBase, maxFields);
            Span<uint> workArgs = workLen > 0 ? tempBuf.AsSpan(tempBase + maxFields, workLen) : [];
            Span<uint> newExtras = extraLen > 0 ? tempBuf.AsSpan(tempBase + maxFields + workLen, extraLen) : [];
            if (isRec)
            {
                for (int i = 0; i < minArity; i++)
                    workArgs[i] = args.Get(this, i);
            }

            int switchSteps = isRec && isClosedCall && _scratchDepth == 0 ? ScratchSwitchSteps() : 0;
            long startFuel = switchSteps != 0 ? _fuelBurned : 0;
            int startGen = switchSteps != 0 ? _scratchGen : 0;
            int iters = 0;
            CasesBranch leaf = null!;
            while (true)
            {
                Burn();
                CasesNode node = rootNode;
                bool stuck = false;
                while (true)
                {
                    if (node.CheckedAt != _lookupsFrom)
                    {
                        if (!CheckNode(code, node, name)) { stuck = true; break; }
                    }
                    else
                    {
                        // The same reads and steps as in CheckNode.
                        NoteRead(node.LatestRead);
                        if (node.Wrappers is { } wrappers)
                            for (int w = 0; w < wrappers.Length; w++) BurnOnly();
                    }

                    // Constant-minor guard: check pass-through minor before forcing major.
                    if (node.ConstantMinor)
                    {
                        if (node.ConstMinorSlot == ConstMinorBail) { stuck = true; break; }
                        if (node.ConstMinorSlot >= 0)
                        {
                            uint minorVal = ReadCaseSlot(node.ConstMinorSlot, minArity, isRec, ref args, workArgs, fieldSlots);
                            ref readonly ValNode mv = ref base.ValueAt(minorVal);
                            if (mv.Kind == ValKind.Lam && node.Meta!.TryConstantMinor(_a, new ExprId(mv.A), out _))
                            {
                                stuck = true;
                                break;
                            }
                        }
                    }

                    // Fast path for Bool.rec on Nat.ble / Nat.beq without interning NatOp or Bool.
                    if (node.OnNatComparison)
                    {
                        uint aW = Whnf(ReadCaseSlot(node.NatSlotA, minArity, isRec, ref args, workArgs, fieldSlots));
                        uint bW = Whnf(ReadCaseSlot(node.NatSlotB, minArity, isRec, ref args, workArgs, fieldSlots));
                        if (TryNatValueSmall(aW, out ulong sx) && TryNatValueSmall(bW, out ulong sy))
                        {
                            Burn();
                            int bc = node.NatBoolOp == 1 ? (sx <= sy ? 1 : 0) : (sx == sy ? 1 : 0);
                            CasesBranch bBranch = node.Branches[bc];
                            if (bBranch.Next is null) { leaf = bBranch; goto GotLeaf; }
                            node = bBranch.Next;
                            continue;
                        }
                    }

                    uint majorInput = node.MajorSlot >= 0
                        ? ReadCaseSlot(node.MajorSlot, minArity, isRec, ref args, workArgs, fieldSlots)
                        : EvalCaseMajorExpr(code, node, levelListId, isRec, ref args, workArgs, fieldSlots);

                    uint major = Whnf(majorInput);

                    // Fast NatLit dispatch for Nat.rec without allocating Nat.succ/Nat.zero.
                    if (node.OnNat)
                    {
                        ref readonly ValNode natNode = ref base.ValueAt(major);
                        if (natNode.Kind == ValKind.LitNatSmall)
                        {
                            ulong small = ((ulong)natNode.B << 32) | natNode.A;
                            int nc = small == 0 ? 0 : 1;
                            CasesBranch nBranch = node.Branches[nc];
                            if (nc == 0 ? node.StuckOnZero : node.StuckOnSuccessor) { stuck = true; break; }
                            if (nc == 1 && nBranch.FieldSlotStart >= 0)
                                fieldSlots[nBranch.FieldSlotStart] = base.MkNatSmall(small - 1);
                            if (nBranch.Next is null) { leaf = nBranch; goto GotLeaf; }
                            node = nBranch.Next;
                            continue;
                        }
                    }

                    if (KnownBranch(node, major, out int fieldsAt) is { } known)
                    {
                        if (known.CtorFields > 0 && known.FieldSlotStart >= 0)
                            new ReadOnlySpan<uint>(base.SpinePool, fieldsAt, known.CtorFields)
                                .CopyWords(fieldSlots.Slice(known.FieldSlotStart, known.CtorFields));
                        if (known.Next is null) { leaf = known; goto GotLeaf; }
                        node = known.Next;
                        continue;
                    }

                    RecursorMeta rec = node.Meta!;
                    ConstructorMeta? seen = null;
                    if (TryExpandNatLit(major, out uint expNat)) major = expNat;
                    else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
                    else if ((seen = ConstructorHead(major)) is null
                        && TryEtaExpandStructure(rec, major, out uint reassembled))
                        major = reassembled;

                    ref readonly ValNode mn = ref base.ValueAt(major);
                    uint ctorHead;
                    int ctorStart = 0;
                    int ctorLen = 0;
                    if (mn.Kind == ValKind.NeuConst) ctorHead = major;
                    else if (mn.Kind == ValKind.NeuApp)
                    {
                        ctorHead = mn.A;
                        ctorStart = (int)mn.B;
                        ctorLen = (int)mn.C;
                        if (base.ValueAt(ctorHead).Kind != ValKind.NeuConst) { stuck = true; break; }
                    }
                    else { stuck = true; break; }

                    ConstructorMeta? ctor = seen ?? FindVisibleConstructor(new NameId((int)base.ValueAt(ctorHead).A));
                    if (ctor is null || ctor.InductiveName != rec.InductiveName
                        || (uint)ctorLen != ctor.NumParams + ctor.NumFields)
                    {
                        stuck = true;
                        break;
                    }
                    int c = (int)ctor.Cidx;
                    if (c >= rec.CtorNames.Length || rec.CtorNames[c] != ctor.Name
                        || ctor.NumFields != rec.CtorFieldCounts[c])
                    {
                        stuck = true;
                        break;
                    }
                    int hypotheses = rec.RecursiveFields[c].Length;
                    CasesBranch branch = node.Branches[c];
                    int expectedBinders = branch.ExpectedRecBinders;
                    if (expectedBinders < 0 ? hypotheses != 0 : expectedBinders != (int)ctor.NumFields + hypotheses)
                    {
                        stuck = true;
                        break;
                    }

                    KeepBranch(node, branch, ctor, ctorLen);
                    if (ctor.NumFields > 0 && branch.FieldSlotStart >= 0)
                        new ReadOnlySpan<uint>(base.SpinePool, ctorStart + (int)ctor.NumParams, (int)ctor.NumFields)
                            .CopyWords(fieldSlots.Slice(branch.FieldSlotStart, (int)ctor.NumFields));

                    if (branch.Next is null)
                    {
                        leaf = branch;
                        goto GotLeaf;
                    }
                    node = branch.Next;
                }

                if (stuck)
                {
                    if (iters == 0 || deltaMode != 0) return false;
                    // Return the progressed folded call so Whnf unfolds just the final stuck step.
                    result = MaterializeFoldedCall(code, name, levelListId, ref ownerHead, workArgs, ref args, spineLen, tail);
                    return true;
                }

            GotLeaf:
                if (leaf.UsesNonTailHyp && _lastWasDirect)
                {
                    if (iters == 0) return false;
                    result = MaterializeFoldedCall(code, name, levelListId, ref ownerHead, workArgs, ref args, spineLen, tail);
                    return true;
                }

                if (!leaf.IsTailRec)
                    break;

                // Direct tail-recursive self-call: update workArgs in place and loop!
                int nextFieldIdx = (leaf.Alt & SlotPayloadMask) - minArity;
                uint nextMajor = fieldSlots[nextFieldIdx];
                int extraArity = code.ExtraArity;
                if (leaf.TailArgExprs is not null)
                {
                    EvalTailRecExprArgs(code, leaf, name, levelListId, ref ownerHead, ref args, workArgs, fieldSlots, newExtras);
                }
                else
                {
                    int[] prog = leaf.Program;
                    for (int i = 0; i < extraArity; i++)
                    {
                        int src = prog[i];
                        newExtras[i] = src >= 0
                            ? ReadCaseSlot(src, minArity, true, ref args, workArgs, fieldSlots)
                            : Eval(leaf.Closed[~src], ValueStore.EmptyEnv, ValueStore.EmptySub);
                    }
                }
                workArgs[code.RecMajorPos] = nextMajor;
                for (int i = 0; i < extraArity; i++)
                    workArgs[code.Arity + i] = newExtras[i];

                iters++;
                if (switchSteps != 0)
                {
                    if (_scratchGen != startGen)
                    {
                        startGen = _scratchGen;
                        startFuel = _fuelBurned;
                    }
                    else if ((_fuelBurned - startFuel) >= switchSteps)
                    {
                        // Yield back to ReduceChain so ReduceClosedInScratch compacts long closed loops.
                        result = MaterializeFoldedCall(code, name, levelListId, ref ownerHead, workArgs, ref args, spineLen, tail);
                        return true;
                    }
                }
            }

            result = leaf.LeafSlots is not null
                ? RunExprLeaf(code, leaf, name, levelListId, ref ownerHead, isRec, ref args, workArgs, fieldSlots, tail)
                : RunFlatLeaf(code, leaf, name, levelListId, ref ownerHead, isRec, ref args, workArgs, fieldSlots, tail);
            return true;
        }
        finally
        {
            _planTempTop = tempBase;
        }
    }

#if DIESIS_PLACES
    // As the shipped kernel does not look again here, what was found before has to be found again.
    private bool CheckNode(CasesCode code, CasesNode node, NameId name)
    {
        if (!StandsInSession(node.CheckedAt)) return LookAtNode(code, node, name);
        var before = (node.Meta, node.LatestRead, node.OnNat, node.OnNatComparison, node.ConstantMinor, node.StuckOnZero, node.StuckOnSuccessor);
        bool same = false;
        try
        {
            bool found = LookAtNode(code, node, name);
            same = found && before == (node.Meta, node.LatestRead, node.OnNat, node.OnNatComparison, node.ConstantMinor, node.StuckOnZero, node.StuckOnSuccessor);
            return found;
        }
        finally { if (!same) Places.Differs(node.LatestRead, _visibleBelow); }
    }
#endif

    // Finds the wrappers and the recursor of a node as this check sees them. What it finds
    // stands until _lookupsFrom advances; a node that is refused is looked at again each time.
    [MethodImpl(MethodImplOptions.NoInlining)]
#if DIESIS_PLACES
    private bool LookAtNode(CasesCode code, CasesNode node, NameId name)
#else
    private bool CheckNode(CasesCode code, CasesNode node, NameId name)
#endif
    {
        int latest = -1;
        if (node.Wrappers is { } wrappers)
        {
            for (int w = 0; w < wrappers.Length; w++)
            {
                if (!ReferenceEquals(FindConstant(wrappers[w].Name), wrappers[w]))
                {
                    if (!TreeCurrent(code)) _cases[name.Value & (_cases.Length - 1)] = default;
                    return false;
                }
                Burn();
                latest = Math.Max(latest, wrappers[w].Order);
            }
        }

        RecursorMeta? rec = FindVisibleRecursor(node.Rec.Name);
        if (rec is null || rec.Arity != node.RecArity || rec.NumMinors != (uint)node.Branches.Length)
            return false;
        if (!ReferenceEquals(FindConstant(rec.Name), node.Rec) || FindConstant(rec.InductiveName) is not { } inductive)
        {
            if (!TreeCurrent(code)) _cases[name.Value & (_cases.Length - 1)] = default;
            return false;
        }

        node.Meta = rec;
        node.LatestRead = Math.Max(latest, Math.Max(node.Rec.Order, inductive.Order));
        node.OnNat = _nat is not null && rec.InductiveName == _natName
            && rec.CtorNames.Length == 2 && rec.CtorNames[0] == _nat.Zero && rec.CtorNames[1] == _nat.Succ
            && rec.CtorFieldCounts[0] == 0 && rec.CtorFieldCounts[1] == 1;
        if (node.OnNat)
        {
            node.StuckOnZero = OtherBinders(node, rec, 0);
            node.StuckOnSuccessor = OtherBinders(node, rec, 1);
        }
        node.ConstantMinor = rec.ConstantMinorArity != 0;
        node.OnNatComparison = node.NatBoolOp != 0 && _nat is not null
            && rec.NumMinors == 2 && rec.CtorNames[0] == _nat.BoolFalse && rec.CtorNames[1] == _nat.BoolTrue;
        node.CheckedAt = _lookupsFrom;
        return true;
    }

    private static bool OtherBinders(CasesNode node, RecursorMeta rec, int c)
    {
        int written = node.Branches[c].ExpectedRecBinders;
        int hypotheses = rec.RecursiveFields[c].Length;
        return written < 0 ? hypotheses != 0 : written != (int)rec.CtorFieldCounts[c] + hypotheses;
    }

    // A longer row of branches is cheaper to look up by name than to walk through.
    private const int MostKnownBranches = 8;

    // The branch that this check has already taken for a constructor applied in full.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private CasesBranch? KnownBranch(CasesNode node, uint major, out int fieldsAt)
    {
        fieldsAt = 0;
        ref readonly ValNode n = ref base.ValueAt(major);
        uint head = major;
        int length = 0, start = 0;
        if (n.Kind == ValKind.NeuApp)
        {
            head = n.A;
            start = (int)n.B;
            length = (int)n.C;
        }
        ref readonly ValNode hn = ref base.ValueAt(head);
        if (hn.Kind != ValKind.NeuConst) return null;
        CasesBranch[] branches = node.Branches;
        if (branches.Length > MostKnownBranches) return null;
        foreach (CasesBranch branch in branches)
        {
#if DIESIS_PLACES
            if (branch.CtorName == hn.A && branch.CheckedAt != _lookupsFrom && StandsInSession(branch.CheckedAt)) CompareBranch(branch);
#endif
            if (branch.CtorName != hn.A || branch.CheckedAt != _lookupsFrom) continue;
            if (branch.CtorLength != length) return null;
            NoteRead(branch.LatestRead);
            fieldsAt = start + branch.CtorParams;
            return branch;
        }
        return null;
    }

#if DIESIS_PLACES
    // As the shipped kernel does not look again here, what was found before has to be found again.
    // Nothing is noted: whether the constructor is read here depends on what was kept.
    private void CompareBranch(CasesBranch branch)
    {
        bool same = _owner.FindConstructor(new NameId((int)branch.CtorName)) is { } ctor
            && Readable(ctor.Name) is { } found && Readable(ctor.InductiveName) is { } inductive
            && branch.CtorParams == (int)ctor.NumParams && branch.CtorFields == (int)ctor.NumFields
            && branch.LatestRead == Math.Max(found.Order, inductive.Order);
        if (!same) Places.Differs(branch.LatestRead, _visibleBelow);

        ConstantInfo? Readable(NameId name)
            => _env.Find(name) is { } c && c.Order < _visibleBelow
                && !(_checkState is { } state && (uint)c.Order < (uint)state.Length && state[c.Order] > _readableState) ? c : null;
    }
#endif

    // Called when every test of the constructor against the node has passed.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void KeepBranch(CasesNode node, CasesBranch branch, ConstructorMeta ctor, int length)
    {
        if (node.CheckedAt != _lookupsFrom || node.Branches.Length > MostKnownBranches
            || FindConstant(ctor.Name) is not { } found || FindConstant(ctor.InductiveName) is not { } inductive)
            return;
        branch.CtorName = (uint)ctor.Name.Value;
        branch.CtorLength = length;
        branch.CtorParams = (int)ctor.NumParams;
        branch.CtorFields = (int)ctor.NumFields;
        branch.LatestRead = Math.Max(found.Order, inductive.Order);
        branch.CheckedAt = _lookupsFrom;
    }

    // Leaves run in methods of their own. The runtime clears every buffer of a
    // method on entry, and the selection above needs none of these.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint RunExprLeaf<T>(
        CasesCode code, CasesBranch leaf, NameId name, uint levelListId, ref uint ownerHead, bool isRec,
        ref T args, scoped ReadOnlySpan<uint> workArgs, scoped ReadOnlySpan<uint> fieldSlots, scoped ReadOnlySpan<uint> tail)
        where T : ICaseArgs, allows ref struct
    {
        uint result;
        int minArity = code.MinArity;
        ExprId[] closed = leaf.Closed;
        int extra = args.Count - minArity;
        int[] slots = leaf.LeafSlots!;
        uint leafSub = leaf.LeafHasLevelParam && levelListId != ValueStore.EmptyLevelList
            ? base.InternSubForConst(code.Owner.Name, code.Owner.LevelParams, levelListId)
            : ValueStore.EmptySub;
        uint val;
        if (slots.Length == 0)
        {
            val = Eval(leaf.LeafExpr, ValueStore.EmptyEnv, leafSub);
        }
        else
        {
            int envBase = _planTempTop;
            if (envBase + slots.Length > _planTempBuf.Length) GrowPlanTempBuf(envBase + slots.Length);
            _planTempTop = envBase + slots.Length;
            try
            {
                Span<uint> revEnv = _planTempBuf.AsSpan(envBase, slots.Length);
                for (int i = 0; i < slots.Length; i++)
                {
                    int s = slots[i];
                    if (s == UnusedSlot) revEnv[i] = ValueStore.DummyVal;
                    else if (IsHypSlot(s))
                        revEnv[i] = MaterializeCaseHyp(code, name, levelListId, ref ownerHead, workArgs, fieldSlots[(s & SlotPayloadMask) - minArity]);
                    else if (s >= 0) revEnv[i] = ReadCaseSlot(s, minArity, isRec, ref args, workArgs, fieldSlots);
                    else revEnv[i] = Eval(closed[~s], ValueStore.EmptyEnv, ValueStore.EmptySub);
                }
                val = EvalRev(leaf.LeafExpr, revEnv, leafSub, NextRevEpoch());
            }
            finally
            {
                _planTempTop = envBase;
            }
        }

        int trailing = extra + tail.Length;
        if (trailing == 0)
        {
            result = val;
            return result;
        }

        int trailBase = _planTempTop;
        if (trailBase + trailing > _planTempBuf.Length) GrowPlanTempBuf(trailBase + trailing);
        _planTempTop = trailBase + trailing;
        try
        {
            Span<uint> trailArgs = _planTempBuf.AsSpan(trailBase, trailing);
            for (int i = 0; i < extra; i++)
                trailArgs[i] = args.Get(this, minArity + i);
            tail.CopyTo(trailArgs[extra..]);
            result = ApplyMany(val, trailArgs);
            return result;
        }
        finally
        {
            _planTempTop = trailBase;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint RunFlatLeaf<T>(
        CasesCode code, CasesBranch leaf, NameId name, uint levelListId, ref uint ownerHead, bool isRec,
        ref T args, scoped ReadOnlySpan<uint> workArgs, scoped ReadOnlySpan<uint> fieldSlots, scoped ReadOnlySpan<uint> tail)
        where T : ICaseArgs, allows ref struct
    {
        uint result;
        int minArity = code.MinArity;
        ExprId[] closed = leaf.Closed;
        int extra = args.Count - minArity;
        int[] program = leaf.Program;
        int total = program.Length + extra + tail.Length;
        uint alt = leaf.Alt >= 0
            ? ReadCaseSlot(leaf.Alt, minArity, isRec, ref args, workArgs, fieldSlots)
            : Eval(closed[~leaf.Alt], ValueStore.EmptyEnv, ValueStore.EmptySub);
        if (total == 0)
        {
            result = alt;
            return result;
        }

        int openLen = leaf.ExprArgs is not null ? leaf.ExprArgSlots!.Length : 0;
        int tempNeed = total + openLen;
        int flatBase = _planTempTop;
        if (flatBase + tempNeed > _planTempBuf.Length) GrowPlanTempBuf(flatBase + tempNeed);
        _planTempTop = flatBase + tempNeed;
        try
        {
            uint[] flatBuf = _planTempBuf;
            Span<uint> callArgs = flatBuf.AsSpan(flatBase, total);
            for (int i = 0; i < extra; i++)
                callArgs[program.Length + i] = args.Get(this, minArity + i);
            tail.CopyTo(callArgs[(program.Length + extra)..]);

            uint openSub = 0;
            uint openEpoch = 0;
            Span<uint> openRevEnv = [];
            if (leaf.ExprArgs is not null)
            {
                openSub = leaf.ExprArgsHaveLevelParam && levelListId != ValueStore.EmptyLevelList
                    ? base.InternSubForConst(code.Owner.Name, code.Owner.LevelParams, levelListId)
                    : ValueStore.EmptySub;
                if (openLen > 0)
                {
                    int[] oSlots = leaf.ExprArgSlots!;
                    openRevEnv = flatBuf.AsSpan(flatBase + total, openLen);
                    for (int i = 0; i < openLen; i++)
                    {
                        int s = oSlots[i];
                        openRevEnv[i] = s == UnusedSlot ? ValueStore.DummyVal
                            : ReadCaseSlot(s, minArity, isRec, ref args, workArgs, fieldSlots);
                    }
                    openEpoch = NextRevEpoch();
                }
            }

            for (int i = 0; i < program.Length; i++)
            {
                int source = program[i];
                if (IsExprArgSlot(source))
                {
                    ExprId e = leaf.ExprArgs![source & SlotPayloadMask];
                    callArgs[i] = openRevEnv.Length == 0
                        ? Eval(e, ValueStore.EmptyEnv, openSub)
                        : EvalRev(e, openRevEnv, openSub, openEpoch);
                }
                else if (IsHypSlot(source))
                {
                    callArgs[i] = MaterializeCaseHyp(code, name, levelListId, ref ownerHead, workArgs, fieldSlots[(source & SlotPayloadMask) - minArity]);
                }
                else if (source >= 0)
                {
                    callArgs[i] = ReadCaseSlot(source, minArity, isRec, ref args, workArgs, fieldSlots);
                }
                else
                {
                    callArgs[i] = Eval(closed[~source], ValueStore.EmptyEnv, ValueStore.EmptySub);
                }
            }
            result = ApplyMany(alt, callArgs);
            return result;
        }
        finally
        {
            _planTempTop = flatBase;
        }
    }

    // ---- fused projection over recursor-returning definitions (e.g. *.brecOn.go) ----

    private sealed class RecProjBranch(
        NameId ctorName,
        ExprId[] fieldExprs,
        int[] hypFields,
        uint[] fieldHypMask,
        bool[] fieldHasLevelParam)
    {
        internal readonly NameId CtorName = ctorName;
        internal readonly ExprId[] FieldExprs = fieldExprs;
        internal readonly int[] HypFields = hypFields;
        internal readonly uint[] FieldHypMask = fieldHypMask;
        internal readonly bool[] FieldHasLevelParam = fieldHasLevelParam;
    }

    private sealed class RecProjCode(
        ConstantInfo owner,
        int arity,
        ConstantInfo rec,
        int recArity,
        int majorPos,
        NameId structure,
        uint numFields,
        RecProjBranch[] branches)
    {
        internal readonly ConstantInfo Owner = owner;
        internal readonly int Arity = arity;
        internal readonly ConstantInfo Rec = rec;
        internal readonly int RecArity = recArity;
        internal readonly int MajorPos = majorPos;
        internal readonly NameId Structure = structure;
        internal readonly uint NumFields = numFields;
        internal readonly RecProjBranch[] Branches = branches;
    }

    private sealed class CtorDefCode(
        ConstantInfo owner,
        int arity,
        ConstantInfo ctorInfo,
        ConstantInfo indInfo,
        NameId structure,
        ExprId body,
        ExprId record,
        ExprId[] fields,
        bool[] fieldHasLevelParam)
    {
        internal readonly ConstantInfo Owner = owner;
        internal readonly int Arity = arity;
        internal readonly ConstantInfo CtorInfo = ctorInfo;
        internal readonly ConstantInfo IndInfo = indInfo;
        internal readonly NameId Structure = structure;
        internal readonly ExprId Body = body;
        internal readonly ExprId Record = record;
        internal readonly bool HasLet = body != record;
        internal readonly ExprId[] Fields = fields;
        internal readonly bool[] FieldHasLevelParam = fieldHasLevelParam;
    }

    private readonly struct DefProjEntry(ConstantInfo? owner, CtorDefCode? ctor, RecProjCode? rec)
    {
        internal readonly ConstantInfo? Owner = owner;
        internal readonly CtorDefCode? Ctor = ctor;
        internal readonly RecProjCode? Rec = rec;
    }

    private readonly DefProjEntry[] _defProjs;
    private bool _defProjsDirty;

    private void ClearRecProjs()
    {
        if (_defProjsDirty)
        {
            Array.Clear(_defProjs);
            _defProjsDirty = false;
        }
    }

    private bool ExprUsesBVar(ExprId expr, uint bvar)
    {
        ref readonly Node n = ref TermAt(expr);
        uint loose = n.LooseBVars;
        if (loose <= bvar) return false;
        uint mask = n.Support;
        if ((mask & ExprArena.SupportWideBit) == 0 && loose <= 31)
            return ((mask >> (int)bvar) & 1u) != 0;
        ReadOnlySpan<ulong> wide = GetWideSupport(expr);
        int word = (int)(bvar >> 6);
        return word < wide.Length && ((wide[word] >> (int)(bvar & 63u)) & 1UL) != 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly DefProjEntry DefProjFor(ConstantInfo info)
    {
        int slot = info.Name.Value & (int)_defProjMask;
        ref readonly DefProjEntry cached = ref Table.AtField(in _defProjs, slot);
        if (ReferenceEquals(cached.Owner, info))
            return ref cached;
        return ref DefProjForSlow(info, slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ref readonly DefProjEntry DefProjForSlow(ConstantInfo info, int slot)
    {
        DefProjEntry decoded = DecodeDefProj(info);
        _defProjs[slot] = decoded;
        _defProjsDirty = true;
        return ref _defProjs[slot];
    }

    private RecProjCode? RecProjFor(ConstantInfo info) => DefProjFor(info).Rec;

    private DefProjEntry DecodeDefProj(ConstantInfo info)
    {
        if (!info.IsDeltaCandidate || info.Value is not { } value)
            return new DefProjEntry(info, null, null);
        ExprId body = value;
        int arity = 0;
        while (TermAt(body).Tag == ExprKind.Lam)
        {
            body = new ExprId(TermAt(body).B);
            arity++;
        }
        ExprId record = body;
        while (TermAt(record).Tag == ExprKind.LetE) record = new ExprId(TermAt(record).C);
        ref readonly Node root = ref TermAt(record);
        if (root.Tag != ExprKind.App)
            return new DefProjEntry(info, null, null);
        ExprId headExpr = new(root.C);
        ref readonly Node head = ref TermAt(headExpr);
        if (head.Tag != ExprKind.Const)
            return new DefProjEntry(info, null, null);
        NameId headName = new((int)head.A);
        ConstantInfo? headInfo = CasesDeclaration(headName);
        if (headInfo is null)
            return new DefProjEntry(info, null, null);

        if (headInfo.Kind == ConstantKind.Constructor)
        {
            ConstructorMeta? ctor = _owner.FindConstructor(headName);
            if (ctor is null || ctor.NumFields == 0)
                return new DefProjEntry(info, null, null);
            ConstantInfo? indInfo = CasesDeclaration(ctor.InductiveName);
            if (indInfo is null)
                return new DefProjEntry(info, null, null);

            uint totalArgs = ctor.NumParams + ctor.NumFields;
            var fields = new ExprId[ctor.NumFields];
            var fieldHasLevelParam = new bool[ctor.NumFields];
            ExprId cursor = record;
            for (uint i = totalArgs; i != 0; i--)
            {
                ref readonly Node arg = ref TermAt(cursor);
                if (arg.Tag != ExprKind.App)
                    return new DefProjEntry(info, null, null);
                if (i > ctor.NumParams)
                {
                    int fIdx = (int)(i - ctor.NumParams - 1);
                    ExprId fe = new(arg.B);
                    fields[fIdx] = fe;
                    fieldHasLevelParam[fIdx] = (_a.Flags(fe) & ExprTraits.HasLevelParam) != 0;
                }
                cursor = new ExprId(arg.A);
            }
            if (cursor.Value != root.C)
                return new DefProjEntry(info, null, null);

            return new DefProjEntry(
                info,
                new CtorDefCode(info, arity, headInfo, indInfo, ctor.InductiveName, body, record, fields, fieldHasLevelParam),
                null);
        }

        if (headInfo.Kind == ConstantKind.Recursor && arity > 0 && body == record)
        {
            RecProjCode? recCode = DecodeRecProjBody(info, body, arity, headExpr, headInfo);
            return new DefProjEntry(info, null, recCode);
        }

        return new DefProjEntry(info, null, null);
    }

    private RecProjCode? DecodeRecProjBody(
        ConstantInfo info, ExprId body, int arity, ExprId recHead, ConstantInfo recInfo)
    {
        NameId recName = recInfo.Name;
        if (_a.ConstLevels(recHead).Length != recInfo.LevelParams.Length) return null;

        RecursorMeta? rec = _owner.FindRecursor(recName);
        if (rec is null || (LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0)
            || rec.IsK || rec.WrittenProof != ProofMajor.Never || rec.MutualCases is not null || rec.NumMotives != 1
            || rec.ConstantMinorArity != 0 || rec.NumMinors != (uint)rec.CtorNames.Length)
            return null;

        int recCount = 0;
        ExprId walkHead = body;
        while (_a.Kind(walkHead) == ExprKind.App)
        {
            walkHead = _a.AppFn(walkHead);
            recCount++;
        }
        if (recCount != rec.Arity) return null;

        var recArgs = new ExprId[recCount];
        ExprId walk = body;
        for (int i = recCount - 1; i >= 0; i--)
        {
            recArgs[i] = _a.AppArg(walk);
            walk = _a.AppFn(walk);
        }

        ref readonly Node majorNode = ref TermAt(recArgs[rec.MajorPosition]);
        if (majorNode.Tag != ExprKind.BVar || majorNode.A >= (uint)arity) return null;
        uint majorBVar = majorNode.A;
        int majorPos = arity - 1 - (int)majorBVar;

        // Every argument of rec other than the major must be independent of majorBVar
        // so that folding a recursive hypothesis `rec prefix field` back to `go args[majorPos := field]`
        // is an exact one-step delta inverse.
        for (int i = 0; i < recCount; i++)
        {
            if (i != rec.MajorPosition && ExprUsesBVar(recArgs[i], majorBVar))
                return null;
        }

        int minors = (int)rec.NumMinors;
        int firstMinor = (int)(rec.NumParams + rec.NumMotives);
        var branches = new RecProjBranch[minors];
        NameId commonStruct = default;
        uint commonNumFields = 0;

        for (int c = 0; c < minors; c++)
        {
            int fields = (int)rec.CtorFieldCounts[c];
            int hyps = rec.RecursiveFields[c].Length;
            int[] hypFields;
            if (hyps == 0)
            {
                hypFields = [];
            }
            else
            {
                if ((uint)c >= (uint)rec.RuleRightHandSides.Length) return null;
                RuleShape? shape = GetRuleShape(rec, c, recInfo);
                if (shape is null || shape.Fields != fields || shape.HypFields.Length != hyps)
                    return null;
                hypFields = shape.HypFields;
            }

            ExprId minor = recArgs[firstMinor + c];
            int binders = fields + hyps;
            for (int b = 0; b < binders; b++)
            {
                if (_a.Kind(minor) != ExprKind.Lam) return null;
                minor = _a.BindingBody(minor);
            }

            int ctorArgCount = 0;
            ExprId ctorHead = minor;
            while (_a.Kind(ctorHead) == ExprKind.App)
            {
                ctorHead = _a.AppFn(ctorHead);
                ctorArgCount++;
            }
            if (_a.Kind(ctorHead) != ExprKind.Const) return null;
            NameId ctorName = new((int)TermAt(ctorHead).A);
            if (CasesDeclaration(ctorName) is null) return null;
            ConstructorMeta? ctor = _owner.FindConstructor(ctorName);
            if (ctor is null || CasesDeclaration(ctor.InductiveName) is null
                || ctor.NumFields == 0 || (uint)ctorArgCount != ctor.NumParams + ctor.NumFields)
                return null;

            if (c == 0)
            {
                commonStruct = ctor.InductiveName;
                commonNumFields = ctor.NumFields;
            }
            else if (ctor.InductiveName != commonStruct || ctor.NumFields != commonNumFields)
            {
                return null;
            }

            var fieldExprs = new ExprId[commonNumFields];
            var fieldHypMask = new uint[commonNumFields];
            var fieldHasLevelParam = new bool[commonNumFields];
            ExprId cw = minor;
            for (int i = (int)commonNumFields - 1; i >= 0; i--)
            {
                ExprId fe = _a.AppArg(cw);
                cw = _a.AppFn(cw);
                fieldExprs[i] = fe;
                fieldHasLevelParam[i] = (_a.Flags(fe) & ExprTraits.HasLevelParam) != 0;
                if (hyps > 0 && hyps <= 32)
                {
                    uint hmask = 0;
                    for (int j = 0; j < hyps; j++)
                        if (ExprUsesBVar(fe, (uint)(hyps - 1 - j)))
                            hmask |= 1u << j;
                    fieldHypMask[i] = hmask;
                }
            }
            branches[c] = new RecProjBranch(ctorName, fieldExprs, hypFields, fieldHypMask, fieldHasLevelParam);
        }

        return new RecProjCode(info, arity, recInfo, rec.Arity, majorPos, commonStruct, commonNumFields, branches);
    }

    private enum RecProjResult : byte { Miss = 0, Reduced = 1, StuckMajor = 2 }

    private CasesCode? TryDecodeBrecOn(ConstantInfo info, ExprId body, int arity)
    {
        if (arity == 0) return null;
        ref readonly Node bn = ref TermAt(body);

        // Case 1: direct `*.brecOn`: `λ^arity. Proj(struct, field, go arg0 ... arg_{k-1})`
        if (bn.Tag == ExprKind.Proj)
        {
            NameId structName = new((int)bn.A);
            uint field = bn.B;
            ExprId target = new(bn.C);
            int count = 0;
            ExprId head = target;
            while (_a.Kind(head) == ExprKind.App) { head = _a.AppFn(head); count++; }
            if (count == 0 || _a.Kind(head) != ExprKind.Const) return null;
            ref readonly Node hn = ref TermAt(head);
            ConstantInfo? goInfo = CasesDeclaration(new NameId((int)hn.A));
            if (goInfo is null || _a.ConstLevels(head).Length != goInfo.LevelParams.Length) return null;
            RecProjCode? goCode = RecProjFor(goInfo);
            if (goCode is null || goCode.Structure != structName || field >= goCode.NumFields
                || count != goCode.Arity)
                return null;

            var goSlots = new int[count];
            ExprId walk = target;
            for (int i = count - 1; i >= 0; i--)
            {
                ref readonly Node an = ref TermAt(_a.AppArg(walk));
                walk = _a.AppFn(walk);
                if (an.Tag != ExprKind.BVar || an.A >= (uint)arity) return null;
                goSlots[i] = arity - 1 - (int)an.A;
            }
            bool allAbbrev = info.Kind == ConstantKind.Definition && info.Reducibility == ReducibilityKind.Abbrev
                && goInfo.Kind == ConstantKind.Definition && goInfo.Reducibility == ReducibilityKind.Abbrev;
            bool hasLevel = (hn.Flags & ExprTraits.HasLevelParam) != 0;
            var plan = new BrecProjPlan(
                goInfo, goSrcLevelListId: hn.B, goCode, field,
                goArgSlots: goSlots, hasLevelParam: hasLevel);
            return new CasesCode(
                info, arity, extraArity: 0, maxFieldSlots: 0,
                isDirectSingleStep: false, isOneDeltaCore: false, allWrappersAbbrev: allAbbrev,
                isRecursive: false, recMajorPos: -1, isSingleNodeFlat: false, root: null, brecPlan: plan);
        }

        return null;
    }

    private bool TryReduceBrecPlan<T>(
        CasesCode code, BrecProjPlan plan, NameId name, uint levelListId,
        ref T args, scoped ReadOnlySpan<uint> tail, out uint result)
        where T : ICaseArgs, allows ref struct
    {
        result = 0;
        ConstantInfo goInfo = plan.GoInfo;
        if (!ReferenceEquals(FindConstant(goInfo.Name), goInfo))
        {
            if (!TreeCurrent(code)) _cases[name.Value & (_cases.Length - 1)] = default;
            return false;
        }
        RecProjCode goCode = plan.GoCode;
        RecursorMeta? rec = FindVisibleRecursor(goCode.Rec.Name);
        if (rec is null || rec.Arity != goCode.RecArity || rec.NumMinors != (uint)goCode.Branches.Length
            || rec.ConstantMinorArity != 0)
            return false;
        if (!ReferenceEquals(FindConstant(rec.Name), goCode.Rec))
        {
            if (!TreeCurrent(code)) _cases[name.Value & (_cases.Length - 1)] = default;
            return false;
        }

        Burn();

        // Evaluate major premise FIRST so stuck calls bail out before building motive/step.
        uint major = Whnf(args.Get(this, plan.GoArgSlots[goCode.MajorPos]));
        ConstructorMeta? seen = null;
        if (TryExpandNatLit(major, out uint expNat)) major = expNat;
        else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
        else if ((seen = ConstructorHead(major)) is null
            && TryEtaExpandStructure(rec, major, out uint reassembled))
            major = reassembled;

        ref readonly ValNode mn = ref base.ValueAt(major);
        uint ctorHead;
        int ctorStart = 0;
        int ctorLen = 0;
        if (mn.Kind == ValKind.NeuConst) ctorHead = major;
        else if (mn.Kind == ValKind.NeuApp)
        {
            ctorHead = mn.A;
            ctorStart = (int)mn.B;
            ctorLen = (int)mn.C;
            if (base.ValueAt(ctorHead).Kind != ValKind.NeuConst) return false;
        }
        else return false;

        ConstructorMeta? ctor = seen ?? FindVisibleConstructor(new NameId((int)base.ValueAt(ctorHead).A));
        if (ctor is null || ctor.InductiveName != rec.InductiveName
            || (uint)ctorLen != ctor.NumParams + ctor.NumFields)
            return false;
        int c = (int)ctor.Cidx;
        if (c >= rec.CtorNames.Length || rec.CtorNames[c] != ctor.Name
            || ctor.NumFields != rec.CtorFieldCounts[c])
            return false;

        RecProjBranch branch = goCode.Branches[c];
        ConstructorMeta? retCtor = FindVisibleConstructor(branch.CtorName);
        if (retCtor is null || retCtor.InductiveName != goCode.Structure || retCtor.NumFields != goCode.NumFields)
            return false;
        int fields = (int)ctor.NumFields;
        int hyps = branch.HypFields.Length;
        if (rec.RecursiveFields[c].Length != hyps) return false;

        uint ownerSub = plan.HasLevelParam && levelListId != ValueStore.EmptyLevelList
            ? base.InternSubForConst(code.Owner.Name, code.Owner.LevelParams, levelListId)
            : ValueStore.EmptySub;
        uint goLevelListId = EvalList(plan.GoSrcLevelListId, ownerSub);

        int goArity = goCode.Arity;
        int total = goArity + fields + hyps;
        uint[]? rentedEnv = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Unsafe.SkipInit(out Inline32<uint> revEnvFrame);
        Span<uint> revEnv = rentedEnv is null ? revEnvFrame[..total] : rentedEnv.AsSpan(0, total);
        uint[]? rentedIh = hyps == 0 || goArity <= 16 ? null : ArrayPool<uint>.Shared.Rent(goArity);
        Unsafe.SkipInit(out Inline16<uint> ihArgsFrame);
        Span<uint> ihArgs = hyps == 0 ? [] : (rentedIh is null ? ihArgsFrame[..goArity] : rentedIh.AsSpan(0, goArity));
        try
        {
            for (int i = 0; i < goArity; i++)
                revEnv[i] = i == goCode.MajorPos ? major : args.Get(this, plan.GoArgSlots[i]);
            if (fields > 0)
                base.SpinePool.AsSpan(ctorStart + (int)ctor.NumParams, fields).CopyWords(revEnv[goArity..]);

            uint field = plan.Field;
            if (hyps > 0)
            {
                uint hmask = branch.FieldHypMask[field];
                uint goHead = uint.MaxValue;
                revEnv[..goArity].CopyWords(ihArgs);
                for (int j = 0; j < hyps; j++)
                {
                    if (hyps <= 32 && ((hmask >> j) & 1u) == 0)
                    {
                        revEnv[goArity + fields + j] = ValueStore.DummyVal;
                    }
                    else
                    {
                        if (goHead == uint.MaxValue)
                            goHead = goLevelListId == ValueStore.EmptyLevelList
                                ? base.MkConstMono(goInfo.Name)
                                : base.MkConst(goInfo.Name, goLevelListId);
                        ihArgs[goCode.MajorPos] = revEnv[goArity + branch.HypFields[j]];
                        revEnv[goArity + fields + j] = base.MkApp(goHead, ihArgs);
                    }
                }
            }

            uint goSub = branch.FieldHasLevelParam[field] && goLevelListId != ValueStore.EmptyLevelList
                ? base.InternSubForConst(goInfo.Name, goInfo.LevelParams, goLevelListId)
                : ValueStore.EmptySub;
            uint val = EvalRev(branch.FieldExprs[field], revEnv, goSub, NextRevEpoch());

            int arity = code.Arity;
            int extra = args.Count - arity;
            int totalTrail = extra + tail.Length;
            if (totalTrail == 0)
            {
                result = val;
                return true;
            }

            uint[]? rentedTrail = totalTrail <= 32 ? null : ArrayPool<uint>.Shared.Rent(totalTrail);
            Unsafe.SkipInit(out Inline32<uint> trailArgsFrame);
            Span<uint> trailArgs = rentedTrail is null ? trailArgsFrame[..totalTrail] : rentedTrail.AsSpan(0, totalTrail);
            try
            {
                for (int i = 0; i < extra; i++)
                    trailArgs[i] = args.Get(this, arity + i);
                tail.CopyTo(trailArgs[extra..]);
                result = ApplyMany(val, trailArgs);
                return true;
            }
            finally
            {
                if (rentedTrail is not null) ArrayPool<uint>.Shared.Return(rentedTrail);
            }
        }
        finally
        {
            if (rentedEnv is not null) ArrayPool<uint>.Shared.Return(rentedEnv);
            if (rentedIh is not null) ArrayPool<uint>.Shared.Return(rentedIh);
        }
    }

    private RecProjResult TryProjectRecDefinition(
        in ValNode app, ConstantInfo info, RecProjCode code, NameId structure, uint field, out uint result)
    {
        result = 0;
        if (code.Structure != structure || field >= code.NumFields
            || (int)app.C != code.Arity)
            return RecProjResult.Miss;

        RecursorMeta? rec = FindVisibleRecursor(code.Rec.Name);
        if (rec is null || rec.Arity != code.RecArity || rec.NumMinors != (uint)code.Branches.Length
            || rec.ConstantMinorArity != 0)
            return RecProjResult.Miss;
        if (!ReferenceEquals(FindConstant(rec.Name), code.Rec))
        {
            if (!ReferenceEquals(_env.Find(code.Rec.Name), code.Rec))
                _defProjs[info.Name.Value & (_defProjs.Length - 1)] = default;
            return RecProjResult.Miss;
        }

        uint headVal = app.A;
        int argsStart = (int)app.B;
        Burn();

        uint major = Whnf(base.SpinePool[argsStart + code.MajorPos]);
        ConstructorMeta? seen = null;
        if (TryExpandNatLit(major, out uint expNat)) major = expNat;
        else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
        else if ((seen = ConstructorHead(major)) is null
            && TryEtaExpandStructure(rec, major, out uint reassembled))
            major = reassembled;

        ref readonly ValNode mn = ref base.ValueAt(major);
        uint ctorHead;
        int ctorStart = 0;
        int ctorLen = 0;
        if (mn.Kind == ValKind.NeuConst) ctorHead = major;
        else if (mn.Kind == ValKind.NeuApp)
        {
            ctorHead = mn.A;
            ctorStart = (int)mn.B;
            ctorLen = (int)mn.C;
            if (base.ValueAt(ctorHead).Kind != ValKind.NeuConst) return RecProjResult.StuckMajor;
        }
        else return RecProjResult.StuckMajor;

        ConstructorMeta? ctor = seen ?? FindVisibleConstructor(new NameId((int)base.ValueAt(ctorHead).A));
        if (ctor is null || ctor.InductiveName != rec.InductiveName
            || (uint)ctorLen != ctor.NumParams + ctor.NumFields)
            return RecProjResult.StuckMajor;
        int c = (int)ctor.Cidx;
        if (c >= rec.CtorNames.Length || rec.CtorNames[c] != ctor.Name
            || ctor.NumFields != rec.CtorFieldCounts[c])
            return RecProjResult.Miss;

        RecProjBranch branch = code.Branches[c];
        ConstructorMeta? retCtor = FindVisibleConstructor(branch.CtorName);
        if (retCtor is null || retCtor.InductiveName != structure || retCtor.NumFields != code.NumFields)
            return RecProjResult.Miss;
        int fields = (int)ctor.NumFields;
        int hyps = branch.HypFields.Length;
        if (rec.RecursiveFields[c].Length != hyps) return RecProjResult.Miss;

        int total = code.Arity + fields + hyps;
        uint[]? rentedEnv = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Unsafe.SkipInit(out Inline32<uint> revEnvFrame);
        Span<uint> revEnv = rentedEnv is null ? revEnvFrame[..total] : rentedEnv.AsSpan(0, total);
        uint[]? rentedIh = hyps == 0 || code.Arity <= 16 ? null : ArrayPool<uint>.Shared.Rent(code.Arity);
        Unsafe.SkipInit(out Inline16<uint> ihArgsFrame);
        Span<uint> ihArgs = hyps == 0 ? [] : (rentedIh is null ? ihArgsFrame[..code.Arity] : rentedIh.AsSpan(0, code.Arity));
        try
        {
            base.SpinePool.AsSpan(argsStart, code.Arity).CopyWords(revEnv);
            if (fields > 0)
                base.SpinePool.AsSpan(ctorStart + (int)ctor.NumParams, fields).CopyWords(revEnv[code.Arity..]);
            if (hyps > 0)
            {
                uint hmask = branch.FieldHypMask[field];
                revEnv[..code.Arity].CopyWords(ihArgs);
                for (int j = 0; j < hyps; j++)
                {
                    if (hyps <= 32 && ((hmask >> j) & 1u) == 0)
                    {
                        revEnv[code.Arity + fields + j] = ValueStore.DummyVal;
                    }
                    else
                    {
                        ihArgs[code.MajorPos] = revEnv[code.Arity + branch.HypFields[j]];
                        revEnv[code.Arity + fields + j] = base.MkApp(headVal, ihArgs);
                    }
                }
            }

            uint sub = branch.FieldHasLevelParam[field]
                ? base.InternSubForConst(info.Name, info.LevelParams, base.ValueAt(headVal).B)
                : ValueStore.EmptySub;
            result = EvalRev(branch.FieldExprs[field], revEnv, sub, NextRevEpoch());
            return RecProjResult.Reduced;
        }
        finally
        {
            if (rentedEnv is not null) ArrayPool<uint>.Shared.Return(rentedEnv);
            if (rentedIh is not null) ArrayPool<uint>.Shared.Return(rentedIh);
        }
    }
}
