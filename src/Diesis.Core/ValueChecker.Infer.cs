// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

internal sealed partial class ValueChecker
{
#if DIESIS_V5
    private readonly struct VerifyMode { }
    [InlineArray(Width)]
    private struct Words
    {
        private uint _element0;
    }

    private const int Width = 16;
    private struct GroupFact
    {
        internal int Start, Len;
        internal int Order;
        internal uint Epoch, Env, Sub, Parameters;
        internal Words Args, Values;
    }
    private readonly GroupFact[] _facts;

    // Only chooses the group. A step of a group is used after its full key was compared.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint PrefixHash(uint env, uint first, uint second, uint sub)
        => System.Numerics.BitOperations.Crc32C(System.Numerics.BitOperations.Crc32C(
            System.Numerics.BitOperations.Crc32C(env, first), second), sub);

    // Read each expression before writing its result to the same word.
    // A suffix miss leaves all later expressions available for ordinary checking.
    [MethodImpl(NativeCode.Inline)]
    private int PrefixLength(int index, int start, int limit, Span<uint> regs, uint env, uint sub, bool demand)
    {
        ref readonly GroupFact fact = ref Unsafe.Add(ref Table.First(in _facts), index);
        if (fact.Epoch != _prefixEpoch || fact.Epoch == 0 || fact.Env != env || fact.Sub != sub
            || fact.Parameters != _currentUParamSetId || !Sees(fact.Order)) return 0;
        nint checkLim = limit < fact.Len ? limit : fact.Len;
        ref uint regBase = ref MemoryMarshal.GetReference(regs);
        ref uint factArgs = ref Unsafe.As<Words, uint>(ref Unsafe.AsRef(in fact.Args));
        ref uint factVals = ref Unsafe.As<Words, uint>(ref Unsafe.AsRef(in fact.Values));
        ref TelescopeBinder all = ref Table.First(in _teleBinders);
        ref TelescopeBinder binders = ref Unsafe.Add(ref all, start);
        nint i = 0;
        while (i < checkLim && Unsafe.Add(ref regBase, i) == Unsafe.Add(ref factArgs, i))
        {
            if (start != fact.Start && Unsafe.Add(ref binders, i).Domain != Unsafe.Add(ref all, fact.Start + i).Domain) break;
            uint value = ValueStore.DummyVal;
            if (demand || Unsafe.Add(ref binders, i).NeedsValue)
            {
                value = Unsafe.Add(ref factVals, i);
                if (value == ValueStore.DummyVal) break;
                CountStep();
            }
            Unsafe.Add(ref regBase, i++) = value;
        }
        if (i > 0) NoteRead(fact.Order);
        return (int)i;
    }

    private void PublishPrefix(int index, int start, int len, in Words original, ReadOnlySpan<uint> regs, uint env, uint sub)
    {
        ref GroupFact fact = ref Unsafe.Add(ref Table.First(in _facts), index);
        fact.Start = start;
        fact.Order = _subtreeMaxOrder;
        fact.Len = len;
        fact.Env = env;
        fact.Sub = sub;
        fact.Parameters = _currentUParamSetId;
        fact.Args = original;
        // regs starts in the frame's 32 argument slots at 32 - count with count >= 5 and Width more follow,
        // so reading Width uints stays within the frame. Entries >= len are never read.
        fact.Values = Unsafe.ReadUnaligned<Words>(ref Unsafe.As<uint, byte>(ref MemoryMarshal.GetReference(regs)));
        fact.Epoch = _prefixEpoch;
    }

    // Split the common checked, empty-substitution loop at the call
    // boundary. General checking and type-only inference keep their inputs.
    private readonly struct SubstitutedMode { }
    private readonly struct MaterializeMode { }
    private readonly struct TypeOnlyMode { }

    [System.Runtime.CompilerServices.InlineArray(32)]
    private struct Spine32
    {
        private ExprId _first;
    }
#endif

    // ---- syntax-directed type checking & inference -----------------------

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Infer(ExprId expr, uint envId, uint subId, bool checkMode)
        => checkMode
            ? InferSpecialized<VerifyMode>(expr, envId, subId)
            : InferSpecialized<TypeOnlyMode>(expr, envId, subId);

    private uint InferSpecialized<TMode>(ExprId expr, uint envId, uint subId) where TMode : struct
#else
    private uint Infer(ExprId expr, uint envId, uint subId, bool checkMode)
#endif
    {
#if DIESIS_V5
        bool checkMode = typeof(TMode) != typeof(TypeOnlyMode);
#endif
        ref readonly Node node = ref TermAt(expr);
        ExprKind tag = node.Tag;
        const int Leaves = (1 << (int)ExprKind.BVar) | (1 << (int)ExprKind.Sort) | (1 << (int)ExprKind.Lit) | (1 << (int)ExprKind.FVar);
        if ((Leaves & (1 << (int)tag)) != 0)
            return InferCore(expr, envId, subId, checkMode);

        Burn();
        if (node.Loose == 0 && subId == ValueStore.EmptySub)
        {
            if (checkMode)
            {
#if DIESIS_V5
                return CheckClosed<VerifyMode>(expr, in node);
#else
                ref readonly ValueStore.CheckedExprSlot cached = ref base.CheckedExprSlotAt(expr);
                if (cached.Epoch == base.CheckedExprEpoch && cached.ExprId == expr.Value
                    && Sees(cached.MaxConstOrder)
                    && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
                {
                    NoteRead(cached.MaxConstOrder);
                    return cached.TypeVal;
                }

                int outerMax = _subtreeMaxOrder;
                _subtreeMaxOrder = -1;
                bool outerAbsent = _absentRead;
                _absentRead = false;
                uint savedDepthClosed = _depth;
                // A nested closed term starts with no live locals. Keep the
                // suspended scope intact until we restore its depth below.
                int outerScope = _binderBase;
                _binderBase += (int)Math.Min(savedDepthClosed, OrdinalDepth);
                _depth = 0;
                uint result;
                try
                {
                    result = InferCore(expr, ValueStore.EmptyEnv, subId, checkMode: true);
                }
                finally
                {
                    _depth = savedDepthClosed;
                    _binderBase = outerScope;
                    if (_absentRead) outerAbsent = true;
                }

                int myMax = _subtreeMaxOrder;
                _subtreeMaxOrder = Math.Max(outerMax, myMax);
                bool hadAbsent = _absentRead;
                _absentRead = outerAbsent;

                if (!hadAbsent)
                {
                    uint upSet = (_a.Flags(expr) & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0u;
                    base.PutCheckedExpr(expr, result, myMax, upSet);
                }
                return result;
#endif
            }
            else
            {
                ref readonly ValueStore.CheckedExprSlot checkedHit = ref base.CheckedExprSlotAt(expr);
                if (checkedHit.Epoch == base.CheckedExprEpoch && checkedHit.ExprId == expr.Value
                    && Sees(checkedHit.MaxConstOrder))
                {
                    NoteRead(checkedHit.MaxConstOrder);
                    return checkedHit.TypeVal;
                }
                if (base.TryGetInferOnly(expr, _visibleBelow, out uint cached))
                    return cached;

                int outerMax = _subtreeMaxOrder;
                _subtreeMaxOrder = -1;
                bool outerAbsent = _absentRead;
                _absentRead = false;
                uint result = InferCore(expr, envId, subId, checkMode: false);

                int myMax = _subtreeMaxOrder;
                _subtreeMaxOrder = Math.Max(outerMax, myMax);
                bool hadAbsent = _absentRead;
                _absentRead = outerAbsent | hadAbsent;

                if (!hadAbsent)
                    base.PutInferOnly(expr, result, myMax);
                return result;
            }
        }

        // Open-expression or non-empty-sub DAG memo (session-scoped, visibility & uparam-checked).
        if (tag is ExprKind.App or ExprKind.Lam or ExprKind.ForallE or ExprKind.LetE or ExprKind.Proj)
        {
            uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            if (checkMode)
            {
#if DIESIS_V5
                if (tag == ExprKind.App && subId == ValueStore.EmptySub)
                    return (uint)VerifyOpenAppNoDemand<AnySyntax>(expr, in node, envId, ref Unsafe.NullRef<TermUnit>(), ref Unsafe.NullRef<uint>());
#endif
                return VerifyClosure(expr, in node, envId, subId, out _);
            }
            else
            {
                if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot checkedHit)
                    && Sees(checkedHit.MaxConstOrder))
                {
                    NoteRead(checkedHit.MaxConstOrder);
                    return checkedHit.TypeVal;
                }
                if (TryInferOnlyOpen(expr, envId, effSub, out uint cachedOpen))
                    return cachedOpen;

                int outerMax = _subtreeMaxOrder;
                _subtreeMaxOrder = -1;
                bool outerAbsent = _absentRead;
                _absentRead = false;
                uint res = InferCore(expr, envId, subId, checkMode: false);

                int myMax = _subtreeMaxOrder;
                _subtreeMaxOrder = Math.Max(outerMax, myMax);
                bool hadAbsent = _absentRead;
                _absentRead = outerAbsent | hadAbsent;

                if (!hadAbsent)
                    base.PutInferOnlyOpen(expr, envId, effSub, res, myMax);
                return res;
            }
        }

        return InferCore(expr, envId, subId, checkMode);
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint VerifyClosure(ExprId expr, in Node node, uint envId, uint subId, out int closure, bool demand = false)
        => VerifyClosure(expr, in node, envId, subId, out closure, out _, demand);

    // Shared subterms are usually verified again under the very same
    // environment. Answer that repeat before resolving any capture.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint VerifyClosure(ExprId expr, in Node node, uint envId, uint subId, out int closure, out uint available, bool demand)
    {
        if (subId == ValueStore.EmptySub)
        {
            int exact = base.ExactClosureFor(expr, envId);
            if (exact != 0)
            {
                ref readonly ValueStore.Closure entry = ref base.ClosureAt(exact);
                if (entry.CheckedType != 0 && Sees(entry.MaxOrder)
                    && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
                {
                    NoteRead(entry.MaxOrder);
                    closure = exact;
                    available = entry.Value;
                    return entry.CheckedType;
                }
            }
        }
        return VerifyClosureResolve(expr, in node, envId, subId, out closure, out available, demand);
    }

    // A check-only use need not construct a delayed evaluation, however few
    // values the term captures. Keep the first judgment in a flat slot. Repeat
    // misses use the ordinary graph, bounding rechecking even when unrelated
    // terms collide.
    private struct CheckOnlySlot
    {
        internal uint Epoch, Expr, Env, Type, Parameters;
        internal int Order;
    }

    // The main store and compiled links share a generation. ResetPrograms
    // clears these slots on wrap, even when the syntax itself survives.
    private readonly CheckOnlySlot[] _checkOnly;

    // The length is a power of two, so the masked index lies in the table.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref CheckOnlySlot CheckOnly(ExprId expr)
    {
        return ref Table.AtField(in _checkOnly, (nint)(expr.Value & _mask17));
    }

    private bool CanStageCheck
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        // A traversal ceiling or a budget puts the bound below every count.
        get => _boundLimit == _stageLimit;
    }

    // A judgment names the whole parameter list it was made under, but it
    // depends on that list only through the proof that the levels written in
    // the term are declared. Under another list, repeat that proof alone.
    // The answer is only ever yes when each parameter written in the term is
    // in the current list. A walk that gets too long answers no, and the
    // caller checks the term again.
    private readonly ExprId[] _declaredPending = new ExprId[64];
    private const int DeclaredVisits = 128;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool LevelsDeclared(ExprId expr)
    {
        if (!_checkDeclaredLevels) return false;
        ExprId[] pending = _declaredPending;
        int count = 0;
        for (int visits = DeclaredVisits; visits > 0; visits--)
        {
            ref readonly Node node = ref TermAt(expr);
            if ((node.Flags & ExprTraits.HasLevelParam) != 0)
            {
                if (node.Tag == ExprKind.App)
                {
                    ExprId argument = new(node.B);
                    if ((TermAt(argument).Flags & ExprTraits.HasLevelParam) != 0)
                    {
                        if ((uint)count >= (uint)pending.Length) return false;
                        pending[count++] = argument;
                    }
                    expr = new ExprId(node.A);
                    continue;
                }
                switch (node.Tag)
                {
                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                        if ((uint)count >= (uint)pending.Length) return false;
                        pending[count++] = new ExprId(node.A);
                        expr = new ExprId(node.B);
                        continue;
                    case ExprKind.LetE:
                        if (count + 1 >= pending.Length) return false;
                        pending[count++] = new ExprId(node.A);
                        pending[count++] = new ExprId(node.B);
                        expr = new ExprId(node.C);
                        continue;
                    case ExprKind.Proj:
                        expr = new ExprId(node.C);
                        continue;
                    case ExprKind.Sort:
                        if (!IsLevelDeclared(new LevelId((int)node.A), ref visits, 0)) return false;
                        break;
                    case ExprKind.Const:
                        ref readonly CheckedList known = ref Table.AtField(in _checkedLists, (nint)(node.B & _mask16));
                        if (known.List == node.B && known.Generation == _generation && (known.Parameters == _currentUParamSetId
                            || (known.Proven & (UParamOverflowBit | ~_uparamMasks[_currentUParamSetId])) == 0)) break;
                        foreach (LevelId level in _a.LevelList((int)node.B))
                            if (!IsLevelDeclared(level, ref visits, 0)) return false;
                        break;
                    default:
                        return false;
                }
            }
            if (--count < 0) return true;
            expr = pending[count];
        }
        return false;
    }

    // CheckLevelDeclared as a question. Its steps count as visits too, and a
    // level nested too deeply gets no, so neither time nor stack can grow.
    [MethodImpl(NativeCode.Inline)]
    private bool IsLevelDeclared(LevelId level, ref int visits, int depth)
    {
        if (depth > 16) return false;
        while (--visits > 0)
        {
            LevelKind kind = _lv.Inspect(level, out LevelTraits flags, out int a, out int b);
            if ((flags & LevelTraits.HasMVar) != 0) return false;
            if ((flags & LevelTraits.HasParam) == 0) return true;
            if (kind == LevelKind.Param)
            {
                foreach (NameId name in _currentLevelParams)
                    if (name.Value == a) return true;
                return false;
            }
            if (kind != LevelKind.Succ)
            {
                if (!IsLevelDeclared(new LevelId(a), ref visits, depth + 1)) return false;
                a = b;
            }
            level = new LevelId(a);
        }
        return false;
    }

    // The judgment also holds under the current list, so record that one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool AdoptClosure(ExprId expr, int closure)
    {
        if (!LevelsDeclared(expr)) return false;
        base.ClosureAt(closure).Parameters = _currentUParamSetId;
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool AdoptClosed(ExprId expr, in ValueStore.CheckedExprSlot known)
    {
        if (!LevelsDeclared(expr)) return false;
        base.PutCheckedExpr(expr, known.TypeVal, known.MaxConstOrder, _currentUParamSetId);
        return true;
    }

    // The caller has seen that the slot holds this term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint RecentCheck(ExprId expr, in Node node, uint env)
    {
        ref readonly CheckOnlySlot slot = ref CheckOnly(expr);
        if (slot.Epoch != _generation || !Sees(slot.Order)
            || (slot.Env != env && (TopBindingsDiffer(in node, env, slot.Env)
                || !SameBindings(expr, in node, env, slot.Env)))
            || !(UParamSetIsSubset(slot.Parameters, _currentUParamSetId) || LevelsDeclared(expr))) return 0;
        NoteRead(slot.Order);
        return slot.Type;
    }

    // The term has come back under other values, so it may come back under the
    // first ones too. Their judgment moves to the graph, where no other term
    // can take its place. It keeps its own order and parameters.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void KeepRecentCheck(ExprId expr, in Node node)
    {
        CheckOnlySlot first = CheckOnly(expr);
        if (first.Epoch != _generation) return;
        CheckOnly(expr) = default;
        int closure = DemandNode(expr, in node, first.Env, ValueStore.EmptySub, create: true);
        if (base.ClosureAt(closure).CheckedType == 0)
            base.CheckClosure(closure, first.Type, first.Order, first.Parameters);
    }

    // The recent judgment of a term that came back, or 0 after moving it to the graph.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint RecentOrKept(ExprId expr, in Node node, uint env)
    {
        uint known = RecentCheck(expr, in node, env);
        if (known == 0) KeepRecentCheck(expr, in node);
        return known;
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint StageCheck<TSyntax>(ExprId expr, uint env, ref TermUnit loaded, ref uint local) where TSyntax : struct
    {
        if (typeof(TSyntax) == typeof(LoadedSyntax)) EnsureStack(ref local);
        else EnsureStack();
        uint result = typeof(TSyntax) == typeof(LoadedSyntax)
            ? CheckApplication<VerifyMode, LoadedSyntax>(expr, ref loaded, env, 0)
            : InferAppSpecialized<VerifyMode>(expr, in TermAt(expr), env, ValueStore.EmptySub);
        if (!_absentRead)
        {
            CheckOnly(expr) = new CheckOnlySlot
            {
                Epoch = _generation, Expr = expr.Value, Env = env, Type = result,
                // Including the caller's dependencies can only limit reuse.
                Order = _subtreeMaxOrder, Parameters = _currentUParamSetId
            };
        }
        return result;
    }

    // The body of a function is an open application most of the time. It goes to its check
    // at once, without the method that has room for every form of term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint CheckBody(ExprId expr, in Node node, uint envId, uint subId)
    {
        if (node.Tag == ExprKind.App && node.Loose != 0 && subId == ValueStore.EmptySub)
        {
            BurnOnly();
            return CheckOpenBody(expr, in node, envId);
        }
        return Infer(expr, envId, subId, checkMode: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckOpenBody(ExprId expr, in Node node, uint envId)
    {
        EnsureStack();
        return (uint)VerifyOpenAppNoDemand<AnySyntax>(expr, in node, envId, ref Unsafe.NullRef<TermUnit>(), ref Unsafe.NullRef<uint>());
    }

    // A judgment made under another list of parameters. The caller has tested all else.
    // Lists of up to 64 parameters are answered here. The rest is a call of its own, so
    // that a caller keeps nothing for it. If the list does not serve either, the full
    // lookup follows as for any other miss.
    private uint UnderOtherParameters(ExprId expr, uint envId, int closure, out uint available)
    {
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        if (IsSubsetByMask(entry.Parameters, _currentUParamSetId))
        {
            NoteRead(entry.MaxOrder);
            available = entry.Value;
            return entry.CheckedType;
        }
        return UnderOtherParametersSlow(expr, envId, closure, out available);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint UnderOtherParametersSlow(ExprId expr, uint envId, int closure, out uint available)
    {
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        if (UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
        {
            NoteRead(entry.MaxOrder);
            available = entry.Value;
            return entry.CheckedType;
        }
        ref ValueStore.ExactClosure slot = ref base.ExactClosureSlot(expr, envId);
        return VerifyOpenAppDemandResolve(expr, in TermAt(expr), envId, out available, ref slot);
    }

    private uint UnderOtherParameters(ExprId expr, uint envId, int closure)
    {
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        if (IsSubsetByMask(entry.Parameters, _currentUParamSetId))
        {
            NoteRead(entry.MaxOrder);
            return entry.CheckedType;
        }
        return UnderOtherParametersSlow(expr, envId, closure);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint UnderOtherParametersSlow(ExprId expr, uint envId, int closure)
    {
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        if (!UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
            return VerifyOpenAppNoDemandResolve(expr, in TermAt(expr), envId, ref base.ExactClosureSlot(expr, envId));
        NoteRead(entry.MaxOrder);
        return entry.CheckedType;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private nuint VerifyOpenAppNoDemand<TSyntax>(ExprId expr, in Node term, uint envId, ref TermUnit loaded, ref uint local) where TSyntax : struct
    {
        ref readonly Node node = ref term;
        ref ulong marks = ref base.CheckedOpenWord(expr);
        ulong mark = 1UL << (int)expr.Value;
        if ((marks & mark) == 0 && !IsRepeated(expr))
        {
            if (CanStageCheck)
            {
                // This bit is an admission hint only. A collision, absent read or
                // failed check can never supply a judgment through the bit itself.
                marks |= mark;
                return StageCheck<TSyntax>(expr, envId, ref loaded, ref local);
            }
        }
        else if (CheckOnly(expr).Expr == expr.Value && CanStageCheck)
        {
            uint known = RecentOrKept(expr, in node, envId);
            if (known != 0) return known;
            node = ref TermAt(expr);
        }
        ref ValueStore.ExactClosure slots = ref base.ExactClosureSlots;
        nint place = base.ExactClosurePlace(expr, envId);
        if (Table.AfterDoubled(ref slots, place).Expr == expr.Value && Table.AfterDoubled(ref slots, place).StampedEnv == base.Stamped(envId))
        {
            nint exact = (nint)(uint)Table.AfterDoubled(ref slots, place).Closure;
            if (base.ClosureAt(exact).CheckedType != 0 && Sees(in base.ClosureAt(exact)))
            {
                if (base.ClosureAt(exact).Parameters != _currentUParamSetId && base.ClosureAt(exact).Parameters != 0)
                    return UnderOtherParameters(expr, envId, (int)exact);
                NoteRead(base.ClosureAt(exact).MaxOrder);
                return base.ClosureAt(exact).CheckedType;
            }
        }
        return VerifyOpenAppNoDemandResolve(expr, in node, envId, ref Table.AfterDoubled(ref slots, place));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint VerifyOpenAppNoDemandResolve(ExprId expr, in Node node, uint envId, ref ValueStore.ExactClosure exactSlot)
    {
        nint closure = (nint)(uint)DemandOpenApplication(expr, in node, envId);
        exactSlot.Expr = expr.Value;
        exactSlot.StampedEnv = base.Stamped(envId);
        exactSlot.Closure = (int)closure;
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        // Nearly every application was loaded, and then only the search at the load
        // looks for copies of it.
        if ((entry.CheckedType != 0
            || (expr.Value >= (uint)_shapeLoaded.Length && ReusedRenamedApplication(expr, in node, (int)closure)))
            && Sees(entry.MaxOrder)
            && (UParamSetIsSubset(entry.Parameters, _currentUParamSetId) || AdoptClosure(expr, (int)closure)))
        {
            NoteRead(entry.MaxOrder);
            return entry.CheckedType;
        }

        EnsureStack();
        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        uint res;
        if (MayBeCheckedUnderOthers(in entry))
        {
            res = CheckedUnderOthers(expr, in node, envId, (int)closure, in entry, false);
            if (res != ValueStore.DummyVal) goto Checked;
        }
        res = InferAppSpecialized<VerifyMode>(expr, in node, envId, ValueStore.EmptySub, 0);

    Checked:

        int myMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, myMax);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent | hadAbsent;

        if (!hadAbsent)
        {
            uint upSet = (node.Flags & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0u;
            // Checking the arguments can move the graph. Find the node again.
            ref ValueStore.Closure done = ref base.ClosureAt(closure);
            base.CheckClosure(ref done, res, myMax, upSet);
            RememberShapeCheck((int)closure, in done);
        }
        return res;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint VerifyOpenAppDemand(ExprId expr, in Node node, uint envId, out int closure, out uint available)
    {
        uint type = VerifyOpenAppDemandOut(expr, in node, envId);
        closure = _outClosure;
        available = _outVal;
        return type;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint VerifyOpenAppDemandOut(ExprId expr, in Node node, uint envId)
    {
        ref ValueStore.ExactClosure slot = ref base.ExactClosureSlot(expr, envId);
        if (slot.Expr == expr.Value && slot.StampedEnv == base.Stamped(envId))
        {
            int exact = slot.Closure;
            ref readonly ValueStore.Closure entry = ref Closures.At(ref Table.First(in base.ClosureUnits), exact);
            if (entry.CheckedType != 0 && Sees(entry.MaxOrder)
                && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
            {
                NoteRead(entry.MaxOrder);
                _outClosure = exact;
                _outVal = entry.Value;
                return entry.CheckedType;
            }
        }
        return VerifyOpenAppDemandResolveOut(expr, in node, envId, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyOpenAppDemandResolveOut(ExprId expr, in Node node, uint envId, ref ValueStore.ExactClosure exactSlot)
    {
        uint type = VerifyOpenAppDemandResolve(expr, in node, envId, out uint available, ref exactSlot);
        _outVal = available;
        return type;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyClosureOut(ExprId expr, in Node node, uint envId, uint subId, bool demand)
    {
        EnsureStack();
        uint type = VerifyClosure(expr, in node, envId, subId, out int closure, out uint available, demand);
        _outClosure = closure;
        _outVal = available;
        return type;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private nuint VerifyOpenAppDemand(ExprId expr, in Node node, uint envId, out uint available)
    {
        ref ValueStore.ExactClosure slots = ref base.ExactClosureSlots;
        nint place = base.ExactClosurePlace(expr, envId);
        if (Table.AfterDoubled(ref slots, place).Expr == expr.Value && Table.AfterDoubled(ref slots, place).StampedEnv == base.Stamped(envId))
        {
            nint exact = (nint)(uint)Table.AfterDoubled(ref slots, place).Closure;
            if (base.ClosureAt(exact).CheckedType != 0 && Sees(in base.ClosureAt(exact)))
            {
                if (base.ClosureAt(exact).Parameters != _currentUParamSetId && base.ClosureAt(exact).Parameters != 0)
                    return UnderOtherParameters(expr, envId, (int)exact, out available);
                NoteRead(base.ClosureAt(exact).MaxOrder);
                available = base.ClosureAt(exact).Value;
                return base.ClosureAt(exact).CheckedType;
            }
        }
        return VerifyOpenAppDemandResolve(expr, in node, envId, out available, ref Table.AfterDoubled(ref slots, place));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyOpenAppDemandResolve(ExprId expr, in Node node, uint envId, out uint available, ref ValueStore.ExactClosure exactSlot)
    {
        // For the look at the stack below. A word that the first instructions write need not be set to
        // zero on entry. The place for the value would not do: it may lie in a table.
        uint marker = 1;
        // Kept in the width of an address only.
        nint closure = (nint)(uint)DemandOpenApplication(expr, in node, envId);
        exactSlot.Expr = expr.Value;
        exactSlot.StampedEnv = base.Stamped(envId);
        exactSlot.Closure = (int)closure;
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        // Nearly every application was loaded, and then only the search at the load
        // looks for copies of it.
        if ((entry.CheckedType != 0
            || (expr.Value >= (uint)_shapeLoaded.Length && ReusedRenamedApplication(expr, in node, (int)closure)))
            && Sees(entry.MaxOrder)
            && (UParamSetIsSubset(entry.Parameters, _currentUParamSetId) || AdoptClosure(expr, (int)closure)))
        {
            NoteRead(entry.MaxOrder);
            available = entry.Value;
            _outClosure = (int)closure;
            return entry.CheckedType;
        }

        // What comes before is not recursive. Every way down passes here.
        EnsureStack(ref marker);
        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        uint res;
        if (MayBeCheckedUnderOthers(in entry))
        {
            res = CheckedUnderOthers(expr, in node, envId, (int)closure, in entry, true);
            if (res != ValueStore.DummyVal) goto Checked;
        }
        res = entry.Value == 0
            ? InferAppSpecialized<MaterializeMode>(expr, in node, envId, ValueStore.EmptySub, (int)closure)
            : InferAppSpecialized<VerifyMode>(expr, in node, envId, ValueStore.EmptySub, 0);

    Checked:

        int myMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, myMax);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent | hadAbsent;

        // Checking the arguments can move the graph. Find the node again.
        ref ValueStore.Closure done = ref base.ClosureAt(closure);
        if (!hadAbsent)
        {
            uint upSet = (node.Flags & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0u;
            base.CheckClosure(ref done, res, myMax, upSet);
            RememberShapeCheck((int)closure, in done);
        }
        available = done.Value;
        _outClosure = (int)closure;
        return res;
    }

    private uint VerifyClosureResolve(ExprId expr, in Node node, uint envId, uint subId, out int closure, out uint available, bool demand)
#elif DIESIS_V2
    private uint VerifyClosure(ExprId expr, in Node node, uint envId, uint subId, out int closure, bool demand = false)
#else
    private uint VerifyClosure(ExprId expr, in Node node, uint envId, uint subId, out int closure)
#endif
    {
        uint effSub = (node.Flags & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
#if DIESIS_GRAPH
#if DIESIS_V5
        available = ValueStore.DummyVal;
        closure = DemandNode(expr, in node, envId, effSub, create: true);
        if (subId == ValueStore.EmptySub) base.RememberExactClosure(expr, envId, closure);
#else
        closure = OpenClosure(expr, envId, effSub, create: true);
#endif
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
#if DIESIS_V5
        if (entry.Expr != expr.Value) base.MarkCheckedOpen(expr);
        else if (expr.Value >= (uint)_shapeLoaded.Length && entry.CheckedType == 0
            && node.Tag == ExprKind.App && subId == ValueStore.EmptySub)
            ReusedRenamedApplication(expr, in node, closure);
        if (entry.CheckedType != 0 && Sees(entry.MaxOrder)
            && (UParamSetIsSubset(entry.Parameters, _currentUParamSetId)
                || (subId == ValueStore.EmptySub && AdoptClosure(expr, closure))))
#else
        if (entry.CheckedType != 0 && Sees(entry.MaxOrder)
            && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
#endif
        {
            NoteRead(entry.MaxOrder);
#if DIESIS_V5
            // A verified hit already has its graph entry in hand. Pass the value
            // through without forcing an erased argument or retaining a graph ref.
            available = entry.Value;
#endif
            return entry.CheckedType;
        }
#else
        closure = 0;
        if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot hit)
            && Sees(hit.MaxConstOrder)
            && UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId))
        {
            NoteRead(hit.MaxConstOrder);
            return hit.TypeVal;
        }
#endif
        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
#if DIESIS_V5
        uint res;
        if (node.Tag == ExprKind.App)
        {
            if (subId == ValueStore.EmptySub && MayBeCheckedUnderOthers(in entry))
            {
                res = CheckedUnderOthers(expr, in node, envId, closure, in entry, demand);
                if (res != ValueStore.DummyVal) goto Checked;
            }
            res = InferApp(expr, in node, envId, subId, checkMode: true,
                demand: demand && entry.Value == 0 ? closure : 0);
        }
        else res = InferCore(expr, envId, subId, checkMode: true);

    Checked:
#elif DIESIS_V2
        uint res = demand && node.Tag == ExprKind.App && entry.Value == 0
            ? InferApp(expr, envId, subId, checkMode: true, demand: closure)
            : InferCore(expr, envId, subId, checkMode: true);
#else
        uint res = InferCore(expr, envId, subId, checkMode: true);
#endif

        int myMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, myMax);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent | hadAbsent;

        if (!hadAbsent)
        {
            uint upSet = (node.Flags & ExprTraits.HasLevelParam) != 0 && subId == ValueStore.EmptySub
                ? _currentUParamSetId
                : 0u;
#if DIESIS_GRAPH
            // Recursive verification can move the node array. Resolve the id again.
            base.CheckClosure(closure, res, myMax, upSet);
#if DIESIS_V5
            if (node.Tag == ExprKind.App && subId == ValueStore.EmptySub) RememberShapeCheck(closure);
#endif
#else
            base.PutInferCheckOpen(expr, envId, effSub, res, myMax, upSet);
#endif
        }
#if DIESIS_V5
        if (demand) available = base.ClosureAt(closure).Value;
#endif
        return res;
    }

#if DIESIS_V5
    // Requests the closed evaluation memo as InferApp's demand target.
    private const int ClosedDemand = -1;

    // The caller drops the type of a constant with arguments missing, so it is not
    // built and the answer is the value 0. Every argument is checked all the same.
    private const int NoType = int.MinValue;
    private readonly struct PrefixMode { }

    private readonly struct DemandMode { }

    // Closed applications needed immediately after checking can keep the
    // spine computed by InferApp. Both modes share the same judgment gate.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyClosedApplication(ExprId expr, in Node node)
    {
        Burn();
        return CheckClosed<DemandMode>(expr, in node);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyClosedApplication(ExprId expr, in Node node, out uint argValue)
    {
        Burn();
        uint type = CheckClosed<DemandMode>(expr, in node);
        argValue = base.KnownClosed(expr, ValueStore.EmptySub);
        return type;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferConstArg(ExprId expr, in Node node, bool needsValue, out uint argValue)
    {
        Burn();
        ref readonly ValueStore.CheckedExprSlot cached = ref base.CheckedExprSlotAt(expr);
        uint typeVal;
        if (cached.Epoch == base.CheckedExprEpoch && cached.ExprId == expr.Value
            && Sees(cached.MaxConstOrder)
            && (cached.UParamSetId == 0 || cached.UParamSetId == _currentUParamSetId))
        {
            NoteRead(cached.MaxConstOrder);
            typeVal = cached.TypeVal;
        }
        else
        {
            typeVal = CheckClosedSlow<VerifyMode>(expr, in node);
        }
        argValue = needsValue
            ? (node.B == 0 ? base.MkConstMono(new NameId((int)node.A)) : EvalConst(expr, in node, ValueStore.EmptySub))
            : ValueStore.DummyVal;
        return typeVal;
    }

    // Most closed terms were checked before. That answer needs no frame, and the rest is
    // reached by a jump. So this is not marked NoInlining, which would forbid the jump.
    private uint CheckClosed<TMode>(ExprId expr, in Node node) where TMode : struct
    {
        ref readonly ValueStore.CheckedExprSlot cached = ref base.CheckedExprSlotAt(expr);
        if (cached.ExprId == expr.Value && cached.Epoch == base.CheckedExprEpoch
            && Sees(cached.MaxConstOrder)
            && (cached.UParamSetId == 0 || cached.UParamSetId == _currentUParamSetId))
        {
            NoteRead(cached.MaxConstOrder);
            return cached.TypeVal;
        }
        return CheckClosedSlow<TMode>(expr, in node);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckClosedSlow<TMode>(ExprId expr, in Node node) where TMode : struct
    {
        ref readonly ValueStore.CheckedExprSlot cached = ref base.CheckedExprSlotAt(expr);
        if (cached.Epoch == base.CheckedExprEpoch && cached.ExprId == expr.Value
            && Sees(cached.MaxConstOrder)
            && (UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId) || AdoptClosed(expr, in cached)))
        {
            NoteRead(cached.MaxConstOrder);
            return cached.TypeVal;
        }
        if (typeof(TMode) == typeof(PrefixMode) && cached.Epoch == base.CheckedExprEpoch && cached.ExprId == ~expr.Value
            && Sees(cached.MaxConstOrder) && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
        {
            NoteRead(cached.MaxConstOrder);
            return ValueStore.DummyVal;
        }

        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        uint savedDepthClosed = _depth;
        // A nested closed term starts with no live locals. Keep the
        // suspended scope intact until we restore its depth below.
        int outerScope = _binderBase;
        _binderBase += (int)Math.Min(savedDepthClosed, OrdinalDepth);
        _depth = 0;
        uint result;
        try
        {
            result = typeof(TMode) == typeof(DemandMode)
                ? (base.KnownClosed(expr, ValueStore.EmptySub) != 0
                    ? InferAppSpecialized<VerifyMode>(expr, in node, ValueStore.EmptyEnv, ValueStore.EmptySub, 0)
                    : InferAppSpecialized<MaterializeMode>(expr, in node, ValueStore.EmptyEnv, ValueStore.EmptySub, ClosedDemand))
                : (node.Tag == ExprKind.App
                    ? InferAppSpecialized<VerifyMode>(expr, in node, ValueStore.EmptyEnv, ValueStore.EmptySub, typeof(TMode) == typeof(PrefixMode) ? NoType : 0)
                    : InferCoreSpecialized<VerifyMode>(expr, ValueStore.EmptyEnv, ValueStore.EmptySub));
        }
        finally
        {
            _depth = savedDepthClosed;
            _binderBase = outerScope;
            if (_absentRead) outerAbsent = true;
        }

        int myMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, myMax);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent;

        if (!hadAbsent)
        {
            uint upSet = (_a.Flags(expr) & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0u;
            if (typeof(TMode) == typeof(PrefixMode) && result == ValueStore.DummyVal) base.PutCheckedUntyped(expr, myMax, upSet);
            else base.PutCheckedExpr(expr, result, myMax, upSet);
        }
        return result;
    }

    // A shift of de Bruijn indices changes the source id even when every
    // leaf still denotes exactly the same value. Use the head, the two
    // capture ids, and an exact alpha-invariant structural signature of the
    // outermost argument and arity-1 bit as a hint. Keep each original graph
    // entry, since future consumers can still request either the judgment or its value.
    private struct ShiftedSlot
    {
        internal int Closure;
        internal uint Sig;
    }

    private readonly ShiftedSlot[] _shifted;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryArgSignature(ExprId argId, uint rootLoose, TermUnit[] loaded, uint loadedLen, out uint argSig)
    {
        ref TermUnit loadedBase = ref MemoryMarshal.GetArrayDataReference(loaded);
        ref readonly Node arg = ref (argId.Value < loadedLen
            ? ref TermNodes.At(ref loadedBase, (nint)argId.Value)
            : ref TermAt(argId));
        if (arg.Loose == 0)
        {
            argSig = argId.Value;
            return true;
        }
        if (arg.Tag == ExprKind.BVar)
        {
            argSig = 0x8000_0000u | (arg.A + 1 == rootLoose ? 1u : 0u);
            return true;
        }
        if (arg.Tag == ExprKind.App)
        {
            ref readonly Node argHead = ref (arg.C < loadedLen
                ? ref TermNodes.At(ref loadedBase, (nint)arg.C)
                : ref TermAt(new ExprId(arg.C)));
            uint headPart = argHead.Loose == 0 ? arg.C : (0x1000_0000u | (uint)argHead.Tag);
            argSig = 0x4000_0000u ^ headPart ^ (arg.A == arg.C ? 0x0800_0000u : 0u);
            return true;
        }
        if (arg.Tag == ExprKind.Proj)
        {
            argSig = 0x2000_0000u ^ unchecked(arg.A * 0x9E3779B1u) ^ arg.B;
            return true;
        }
        argSig = 0;
        return false;
    }

    // Whether an unchecked node has the judgment of a renamed copy now.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ReusedRenamedApplication(ExprId expr, in Node node, int closure)
    {
        ref readonly ValueStore.Closure entry = ref base.ClosureAt(closure);
        if (entry.Expr != expr.Value || (entry.Env & ValueStore.CaptureTag) == 0 || _scratchDepth != 0) return false;
        ReuseRenamedApplication(expr, in node, closure, in entry);
        return entry.CheckedType != 0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ReuseRenamedApplication(ExprId expr, in Node node, int closure, in ValueStore.Closure entry)
    {
        TermUnit[] loaded = LoadedTerms;
        uint loadedLen = (uint)loaded.Length;
        if (!TryArgSignature(new ExprId(node.B), node.LooseBVars, loaded, loadedLen, out uint argSig))
            return;

        uint sig;
        if (node.A == node.C)
        {
            sig = System.Numerics.BitOperations.Crc32C(
                System.Numerics.BitOperations.Crc32C(unchecked(node.C * 0x9E3779B1u), argSig), 1u);
        }
        else
        {
            ref readonly Node prevApp = ref (node.A < loadedLen
                ? ref TermNodes.At(ref MemoryMarshal.GetArrayDataReference(loaded), (nint)node.A)
                : ref TermAt(new ExprId(node.A)));
            if (!TryArgSignature(new ExprId(prevApp.B), node.LooseBVars, loaded, loadedLen, out uint arg2Sig))
                return;
            uint arityTag = prevApp.A == node.C ? 2u : 3u;
            uint h = System.Numerics.BitOperations.Crc32C(unchecked(node.C * 0x9E3779B1u), argSig);
            h = System.Numerics.BitOperations.Crc32C(h, arg2Sig);
            sig = System.Numerics.BitOperations.Crc32C(h, arityTag);
        }

        uint hash = System.Numerics.BitOperations.Crc32C(
            System.Numerics.BitOperations.Crc32C(sig, entry.Env), entry.Sub);
        int idx0 = (int)(hash & (uint)(_shifted.Length - 2));
        ref ShiftedSlot slot0 = ref Unsafe.Add(ref Table.First(in _shifted), idx0);
        ref ShiftedSlot slot1 = ref Unsafe.Add(ref slot0, 1);
        int prior0 = slot0.Closure;
        if (prior0 != 0 && slot0.Sig == sig && TryMatchShifted(expr, in node, closure, in entry, prior0))
            return;
        int prior1 = slot1.Closure;
        if (prior1 != 0 && slot1.Sig == sig && TryMatchShifted(expr, in node, closure, in entry, prior1))
            return;
        if (prior0 == 0 || base.ClosureAt(prior0).CheckedType == 0)
        {
            slot0 = new ShiftedSlot { Closure = closure, Sig = sig };
        }
        else if (prior1 == 0 || base.ClosureAt(prior1).CheckedType == 0)
        {
            slot1 = new ShiftedSlot { Closure = closure, Sig = sig };
        }
        else
        {
            slot1 = slot0;
            slot0 = new ShiftedSlot { Closure = closure, Sig = sig };
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryMatchShifted(ExprId expr, in Node node, int closure, in ValueStore.Closure entry, int prior)
    {
        ref readonly ValueStore.Closure old = ref base.ClosureAt(prior);
        if (old.CheckedType == 0 || old.Env != entry.Env || old.Sub != entry.Sub
            || !Sees(old.MaxOrder) || !UParamSetIsSubset(old.Parameters, _currentUParamSetId))
            return false;
        ExprId other = new(old.Expr);
        ref readonly Node prev = ref TermAt(other);
        if (prev.C != node.C || !SameApplication(expr, other, node.LooseBVars, prev.LooseBVars))
            return false;

        base.CheckClosure(closure, old.CheckedType, old.MaxOrder, old.Parameters);
        if (entry.Value == 0 && old.Value != 0)
            base.ForceClosure(closure, old.Value);
        return true;
    }

    [InlineArray(16)]
    private struct ExprPair16
    {
        private (ExprId, ExprId) _first;
    }

    [InlineArray(32)]
    private struct ExprPair32
    {
        private (ExprId, ExprId) _first;
    }

    // Non-recursive pending worklist for SameApplication, avoiding 256-byte
    // stack zeroing on every entry.
    private readonly (ExprId, ExprId)[] _sameAppPending = new (ExprId, ExprId)[32];

    // Both roots have one or two captured variables and the same ordered
    // pair of values. A lone variable occupies both positions. Compare only
    // applications, projections, bound variables and identical closed subexpressions.
    private bool SameApplication(ExprId left, ExprId right, uint high, uint oldHigh)
    {
        ref (ExprId, ExprId) pendBase = ref Table.First(in _sameAppPending);
        TermUnit[] loaded = LoadedTerms;
        uint loadedLen = (uint)loaded.Length;
        ref TermUnit loadedBase = ref MemoryMarshal.GetArrayDataReference(loaded);
        int count = 0;
        int remaining = 32;
        bool sameHigh = high == oldHigh;
        while (true)
        {
            while (true)
            {
                if (sameHigh && left == right) break;
                if (remaining-- == 0) return false;
                CountTraverse();
                ref readonly Node a = ref (left.Value < loadedLen
                    ? ref TermNodes.At(ref loadedBase, (nint)left.Value)
                    : ref TermAt(left));
                if (a.Loose == 0)
                {
                    if (left != right) return false;
                    break;
                }
                ref readonly Node b = ref (right.Value < loadedLen
                    ? ref TermNodes.At(ref loadedBase, (nint)right.Value)
                    : ref TermAt(right));
                if (b.Tag != a.Tag || b.Loose == 0) return false;
                if (a.Tag == ExprKind.BVar)
                {
                    if ((a.A + 1 == high) != (b.A + 1 == oldHigh)) return false;
                    break;
                }
                if (a.Tag == ExprKind.Proj)
                {
                    if (a.A != b.A || a.B != b.B) return false;
                    left = new(a.C);
                    right = new(b.C);
                    continue;
                }
                if (a.Tag != ExprKind.App) return false;
                ExprId argL = new(a.B);
                ExprId argR = new(b.B);
                if (!(sameHigh && argL == argR))
                {
                    ref readonly Node argA = ref (argL.Value < loadedLen
                        ? ref TermNodes.At(ref loadedBase, (nint)argL.Value)
                        : ref TermAt(argL));
                    if (argA.Loose == 0)
                    {
                        if (argL != argR) return false;
                    }
                    else
                    {
                        ref readonly Node argB = ref (argR.Value < loadedLen
                            ? ref TermNodes.At(ref loadedBase, (nint)argR.Value)
                            : ref TermAt(argR));
                        if (argB.Tag != argA.Tag || argB.Loose == 0) return false;
                        if (argA.Tag == ExprKind.BVar)
                        {
                            if ((argA.A + 1 == high) != (argB.A + 1 == oldHigh)) return false;
                        }
                        else if (argA.Tag == ExprKind.App)
                        {
                            if ((argA.A == argA.C) != (argB.A == argB.C)) return false;
                            if (argA.C != argB.C)
                            {
                                ref readonly Node hcA = ref (argA.C < loadedLen
                                    ? ref TermNodes.At(ref loadedBase, (nint)argA.C)
                                    : ref TermAt(new ExprId(argA.C)));
                                if (hcA.Loose == 0) return false;
                            }
                            if (count >= 32) return false;
                            Unsafe.Add(ref pendBase, count++) = (argL, argR);
                        }
                        else if (argA.Tag == ExprKind.Proj)
                        {
                            if (argA.A != argB.A || argA.B != argB.B || count >= 32) return false;
                            Unsafe.Add(ref pendBase, count++) = (new ExprId(argA.C), new ExprId(argB.C));
                        }
                        else
                        {
                            return false;
                        }
                    }
                }
                if (a.A == a.C && b.A == b.C && a.C == b.C)
                {
                    ref readonly Node hc = ref (a.C < loadedLen
                        ? ref TermNodes.At(ref loadedBase, (nint)a.C)
                        : ref TermAt(new ExprId(a.C)));
                    if (hc.Loose == 0) break;
                }
                left = new(a.A);
                right = new(b.A);
            }
            if (count == 0) return true;
            (left, right) = Unsafe.Add(ref pendBase, --count);
        }
    }
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InferCore(ExprId expr, uint envId, uint subId, bool checkMode)
        => checkMode
            ? InferCoreSpecialized<VerifyMode>(expr, envId, subId)
            : InferCoreSpecialized<TypeOnlyMode>(expr, envId, subId);

    private uint InferCoreSpecialized<TMode>(ExprId expr, uint envId, uint subId) where TMode : struct
#else
    private uint InferCore(ExprId expr, uint envId, uint subId, bool checkMode)
#endif
    {
#if DIESIS_V5
        bool checkMode = typeof(TMode) != typeof(TypeOnlyMode);
#endif
        ref readonly Node node = ref TermAt(expr);
        switch (node.Tag)
        {
            case ExprKind.BVar:
                return TypeOf(base.EnvLookup(envId, node.A));

            case ExprKind.Sort:
            {
                LevelId l = new LevelId((int)node.A);
                if (checkMode && subId == ValueStore.EmptySub) CheckLevelDeclared(l);
                return MkSort(_lv.Succ(EvalLevel(l, subId)));
            }

            case ExprKind.FVar:
                return InferExternalFVar(node.A);

            case ExprKind.MVar:
                throw new TypeCheckException("A metavariable reached the kernel.");

            case ExprKind.Const:
            {
#if DIESIS_V5
                int arity = UniverseArity(in node, checkMode && subId == ValueStore.EmptySub);
                ConstantInfo info = RequireConstant(new NameId((int)node.A));
                if (arity != info.LevelParams.Length)
                    ThrowUniverseArity(info, arity);
#else
                ReadOnlySpan<LevelId> us = _a.ConstLevels(expr);
                if (checkMode && subId == ValueStore.EmptySub)
                {
                    for (int i = 0; i < us.Length; i++) CheckLevelDeclared(us[i]);
                }

                ConstantInfo info = RequireConstant(new NameId((int)node.A));
                if (us.Length != info.LevelParams.Length)
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {us.Length}.");
#endif

#if DIESIS_V5
                uint listId = EvalList(node.B, subId);
#else
                uint listId = EvalConstLevelList(expr, subId);
#endif
                return GetConstType(info, listId);
            }

            case ExprKind.Lit:
            {
                LiteralValue lit = _a.Literal(expr);
                if (lit.Kind == LiteralKind.Nat)
                {
                    if (_natName.IsNone || FindConstant(_natName) is null)
                        throw new TypeCheckException("A numeral has a type only once Nat has been admitted as the built-in.");
                    return NatConstVal();
                }

                if (_stringName.IsNone || FindConstant(_stringName) is null)
                    throw new TypeCheckException(
                        "A string literal has a type only once Nat, Char.ofNat and String.ofList have been admitted as the built-ins.");
                return StringConstVal();
            }

            case ExprKind.App:
#if DIESIS_V5
                return InferApp(expr, in node, envId, subId, checkMode);
#else
                return InferApp(expr, envId, subId, checkMode);
#endif

            case ExprKind.Lam:
                return InferLam(expr, envId, subId, checkMode);

            case ExprKind.ForallE:
                return InferForall(expr, envId, subId, checkMode);

            case ExprKind.LetE:
                return InferLet(expr, envId, subId, checkMode);

            case ExprKind.Proj:
                return InferProj(new NameId((int)node.A), node.B, new ExprId(node.C), envId, subId, checkMode);

            default:
#if DIESIS_V5
                ThrowCannotInfer(node.Tag);
                return 0;
#else
                throw new TypeCheckException($"Cannot infer the type of kind {node.Tag}.");
#endif
        }
    }

#if DIESIS_V5
    // Messages are formatted in helpers the JIT knows never return. Inline,
    // each interpolation's handler is a local with references that every
    // call zeroes in its prolog, on the success path too.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowUniverseArity(ConstantInfo info, int given)
        => throw new TypeCheckException(
            $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {given}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowCannotInfer(ExprKind tag)
        => throw new TypeCheckException($"Cannot infer the type of kind {tag}.");

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InferApp(ExprId expr, in Node rootNode, uint envId, uint subId, bool checkMode, int demand = 0)
    {
        if (!checkMode) return InferAppSpecialized<TypeOnlyMode>(expr, in rootNode, envId, subId, demand);
        if (subId != ValueStore.EmptySub)
            return InferAppSpecialized<SubstitutedMode>(expr, in rootNode, envId, subId, demand);
        return demand == 0
            ? InferAppSpecialized<VerifyMode>(expr, in rootNode, envId, ValueStore.EmptySub, 0)
            : InferAppSpecialized<MaterializeMode>(expr, in rootNode, envId, ValueStore.EmptySub, demand);
    }

    private ExprId[] _inferArgBuf = new ExprId[1024];
    private int _inferArgTop;

    // One call's share of _inferArgBuf: 32 arguments, then the argument ids
    // PublishPrefix needs after the registers have replaced them. A plan that
    // gives the type afterwards has its temporaries in the same place.
    private const int ArgFrame = 32 + 32;

    // Second results of the calls below. The caller copies them out at once,
    // before anything else can run, so its own locals stay in registers.
    private int _outTele, _outArity, _outClosure;
    private uint _outSub, _outType, _outVal;
    private LevelId _outLevel;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryResolveClosedPrefix(
        ExprId cur,
        in Node cn,
        int count,
        int demand,
        Span<ExprId> suffix)
    {
        if (TryReuseClosedPrefixSlot(cur, count, demand, suffix, out _outArity, out _outTele, out _outSub))
        {
            _outType = 0;
            return true;
        }
        ref readonly ValueStore.CheckedExprSlot chkHit = ref base.CheckedExprSlotAt(cur);
        if (chkHit.Epoch == base.CheckedExprEpoch && (chkHit.ExprId == cur.Value || chkHit.ExprId == ~cur.Value)
            && Sees(chkHit.MaxConstOrder)
            && UParamSetIsSubset(chkHit.UParamSetId, _currentUParamSetId))
        {
            ResolvedPrefix resolved = ResolveClosedPrefixSlow(cur, in cn, count, demand, suffix);
            _outArity = resolved.Arity;
            _outTele = resolved.TeleIndex;
            _outSub = resolved.PiSub;
            _outType = resolved.PrefixType;
            return true;
        }
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowInferArgBuf() => _inferArgBuf = LargePages.NewArray<ExprId>(_inferArgBuf.Length * 2);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref uint InferArgs(nint start, int end)
    {
        ExprId[] words = _inferArgBuf;
        if (end > words.Length) return ref MoreInferArgs((int)start);
        return ref Unsafe.As<ExprId, uint>(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(words), start));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ref uint MoreInferArgs(int start)
    {
        GrowInferArgBuf();
        return ref Unsafe.As<ExprId, uint>(ref _inferArgBuf[start]);
    }

    // Children precede their parents in the loaded array. Below a loaded root
    // every spine node and argument is loaded, so decide once per application
    // rather than once per node which array to read.
    private readonly struct LoadedSyntax { }
    private readonly struct AnySyntax { }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InferAppSpecialized<TMode>(ExprId expr, in Node rootNode, uint envId, uint subId, int demand = 0) where TMode : struct
        => typeof(TMode) == typeof(VerifyMode) || typeof(TMode) == typeof(MaterializeMode)
            ? CheckApplication<TMode>(expr, envId, demand)
            : InferAppFrom<TMode>(expr, in rootNode, envId, subId, demand);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint CheckApplication<TMode>(ExprId expr, uint envId, int demand) where TMode : struct
    {
        TermUnit[] loaded = LoadedTerms;
        return expr.Value < (uint)loaded.Length
            ? CheckApplication<TMode, LoadedSyntax>(expr, ref MemoryMarshal.GetArrayDataReference(loaded), envId, demand)
            : CheckApplication<TMode, AnySyntax>(expr, ref Unsafe.NullRef<TermUnit>(), envId, demand);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly Node SyntaxNode<TSyntax>(ref TermUnit loaded, nuint expr) where TSyntax : struct
        => ref (typeof(TSyntax) == typeof(LoadedSyntax) ? ref TermNodes.At(ref loaded, expr) : ref TermAt(new ExprId((uint)expr)));

    // A node of the spine. A loaded one is addressed anew for each word that is read, as its number
    // goes into the address as it is, and a reference would be a step of its own.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly Node SpineNode<TSyntax>(nuint expr) where TSyntax : struct
        => ref (typeof(TSyntax) == typeof(LoadedSyntax) ? ref Unsafe.NullRef<Node>() : ref TermAt(new ExprId((uint)expr)));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref readonly Node SpinePart<TSyntax>(ref TermUnit loaded, nuint expr, in Node node) where TSyntax : struct
        => ref (typeof(TSyntax) == typeof(LoadedSyntax) ? ref TermNodes.At(ref loaded, expr) : ref Unsafe.AsRef(in node));

    // What one application needs only before or after its arguments, or for one
    // that does not match. In memory, it leaves the registers to the loop.
    private ref struct KeptWords
    {
        internal ref TermUnit Loaded;
        internal uint Root, RevEpoch, Head, Argument, Sub;
        // The group is one more than its number. Zero, which it begins with, stands for none.
        internal int Demand, Frame, First, Group, Tele, Start, Arity, Count;
        internal nint Steps;
    }

    // Checks an application as it is written, without a level substitution.
    // Almost every one has a constant head whose telescope takes all arguments,
    // so all else is a call: the frame of this method is entered most of all.
    // InferAppFrom has the rule for all other applications. A change to one
    // belongs in the other too.
    private uint CheckApplication<TMode, TSyntax>(ExprId expr, ref TermUnit loaded, uint envId, int demand)
        where TMode : struct where TSyntax : struct
    {
        scoped KeptWords kept = default;
        kept.Root = expr.Value;
        kept.Demand = demand;
        nint frameStart = _inferArgTop;
        int frameEnd = (int)frameStart + ArgFrame;
        // The arguments, from the last to the first, end at word 32.
        ref uint frame = ref InferArgs(frameStart, frameEnd);
        kept.Frame = (int)frameStart;
        _inferArgTop = frameEnd;
        try
        {
            // The caller proved that a loaded root lies within its array.
            ref readonly Node root = ref SyntaxNode<TSyntax>(ref loaded, expr.Value);
            kept.Loaded = ref loaded;
            nint first = 31;
            Unsafe.Add(ref frame, 31) = root.B;
            nuint cur = root.A;
            // The node of the spine lives for one round only. The calls below are rare,
            // and a node that outlives one of them is written to memory in every round.
            while (true)
            {
                ref readonly Node head = ref SpineNode<TSyntax>(cur);
                if (SpinePart<TSyntax>(ref loaded, cur, in head).Tag != ExprKind.App) break;
                if (SpinePart<TSyntax>(ref loaded, cur, in head).Loose == 0 && first > 0)
                {
                    // A closed prefix is checked once, whoever applies it to more.
                    // Under a closed root only one known already is worth stopping at.
                    if (root.Loose != 0)
                    {
                        int i = ResolveClosedPrefix(new ExprId((uint)cur), in SpinePart<TSyntax>(ref loaded, cur, in head), first, typeof(TMode) == typeof(VerifyMode) ? 0 : kept.Demand, ref frame);
                        kept.First = i;
                        if (i == 0) return ApplyRemaining(new ExprId((uint)cur), ref frame, first, _outType, envId);
                        kept.Tele = _outTele;
                        kept.Sub = _outSub;
                        first -= i;
                        cur = TermAt(new ExprId((uint)cur)).C;
                        break;
                    }
                    if (_scratchDepth == 0 && base.MayHaveCheckedClosed(new ExprId((uint)cur)))
                    {
                        if (!TryResolveClosedPrefix(new ExprId((uint)cur), in SpinePart<TSyntax>(ref loaded, cur, in head), 32 - (int)first, typeof(TMode) == typeof(VerifyMode) ? 0 : kept.Demand,
                            MemoryMarshal.CreateSpan(ref Unsafe.As<uint, ExprId>(ref frame), 32)))
                        {
                            head = ref TermAt(new ExprId((uint)cur));
                            goto next;
                        }
                        int i = _outArity;
                        kept.First = i;
                        if (i == 0) return ApplyRemaining(new ExprId((uint)cur), ref frame, first, _outType, envId);
                        kept.Tele = _outTele;
                        kept.Sub = _outSub;
                        first -= i;
                        cur = TermAt(new ExprId((uint)cur)).C;
                        break;
                    }
                }
            next:
                if (--first < 0) return CheckLongApplication(new ExprId(kept.Root), new ExprId((uint)cur), ref frame, envId);
                Unsafe.Add(ref frame, first) = SpinePart<TSyntax>(ref loaded, cur, in head).B;
                cur = SpinePart<TSyntax>(ref loaded, cur, in head).A;
            }

            if (kept.First == 0)
            {
                ref readonly Node head = ref SyntaxNode<TSyntax>(ref loaded, cur);
                if (head.Tag != ExprKind.Const)
                    return CheckOtherHead(new ExprId((uint)cur), ref frame, first, envId);
                if (!TryLinkTelescope(new ExprId((uint)cur), in head, ValueStore.EmptySub, check: true, out kept.Tele, out kept.Sub, out uint constType))
                    return ApplyRemaining(new ExprId((uint)cur), ref frame, first, constType, envId);
            }

            // Each register replaces one consumed expression id.
            // If the telescope ends early, the ids after it are still untouched.
            kept.Head = (uint)cur;
            nint count = 32 - first;
            ref uint regs = ref Unsafe.Add(ref frame, first);
            nint telescope = kept.Tele;
            nint arity = HeaderAt(telescope).Arity;
            kept.Start = HeaderAt(telescope).Start;
            kept.Arity = (int)arity;
            kept.Count = (int)count;
            nint steps = count < arity ? count : arity;
            kept.Steps = steps;
            nint start = kept.First;
            if (steps >= 5 && start == 0 && root.Loose != 0 && _linkGeneration != 0)
            {
                // Five arguments or more: the first ones are often those of an
                // earlier application in the same environment.
                int group = (int)(PrefixHash(envId, regs, Unsafe.Add(ref regs, 1), kept.Sub) & _mask16);
                // The frame holds 32 argument words and then Width more for this copy.
                // At least five of the 32 lie after regs, so reading Width words ends
                // within the frame. Source and destination can overlap. The copy
                // writes count words above its source, so it only overwrites words
                // past the last argument, and entries from the group's end on are never used.
                Unsafe.As<uint, Words>(ref Unsafe.Add(ref frame, 32)) = Unsafe.As<uint, Words>(ref regs);
                int length = steps < Width ? (int)steps : Width;
                start = PrefixLength(group, kept.Start, length, MemoryMarshal.CreateSpan(ref regs, (int)steps), envId, kept.Sub, typeof(TMode) == typeof(MaterializeMode));
                if (start < length) kept.Group = group + 1;
            }
            if (start < steps)
                CheckArguments<TMode, TSyntax>(ref regs, start, envId, ref kept);
            if (kept.Group != 0 && !_absentRead)
                PublishPrefix(kept.Group - 1, kept.Start, (int)kept.Steps < Width ? (int)kept.Steps : Width, in Unsafe.As<uint, Words>(ref Unsafe.Add(ref regs, kept.Count)),
                    MemoryMarshal.CreateReadOnlySpan(ref regs, (int)kept.Steps), envId, kept.Sub);

            // Checking the arguments may have moved the table. The start and the
            // arity in the old one stay as they are.
            // Every argument was checked and materialized in source order.
            // With a neutral constant head the interned spine is exactly the
            // value the caller would rebuild by walking the spine again. Its
            // type is a function of that value alone, so a type already known
            // for it answers without running the telescope's result again.
            if (typeof(TMode) == typeof(MaterializeMode) && kept.Count <= kept.Arity)
            {
                uint spine = MaterializeDemandedSpineEmpty(new ExprId(kept.Root), new ExprId(kept.Head), in SyntaxNode<TSyntax>(ref kept.Loaded, kept.Head), ref regs, kept.Count, kept.Demand);
                uint known = base.MemoAt(spine).Type;
                if (known != 0) return known;
                known = kept.Count < kept.Arity
                    ? EvalPartialTelescope(kept.Tele, kept.Start, kept.Count, kept.Arity, MemoryMarshal.CreateReadOnlySpan(ref regs, kept.Count), kept.Sub, ref kept.RevEpoch)
                    : EvalReturnInFrame(ref regs, ref kept);
                // Value 0 is given to nothing, so the application has a place of its own.
                if (!_absentRead) base.MemoAt(spine).Type = known;
                return known;
            }

            uint type = kept.Count < kept.Arity
                ? typeof(TMode) == typeof(VerifyMode) && kept.Demand == NoType ? ValueStore.DummyVal
                : EvalPartialTelescope(kept.Tele, kept.Start, kept.Count, kept.Arity, MemoryMarshal.CreateReadOnlySpan(ref regs, kept.Count), kept.Sub, ref kept.RevEpoch)
                : EvalReturnInFrame(ref regs, ref kept);
            return (int)kept.Steps == kept.Count ? type
                : InferRemaining(new ExprId(kept.Head), MemoryMarshal.CreateReadOnlySpan(ref Unsafe.As<uint, ExprId>(ref regs), kept.Count), (int)kept.Steps, type, envId, ValueStore.EmptySub, checkMode: true);
        }
        finally
        {
            _inferArgTop = kept.Frame;
        }
    }

    // The type of an application whose arguments fill the telescope at least. They
    // are not needed any more, except those after the telescope.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalReturnInFrame(ref uint regs, scoped ref KeptWords kept)
    {
        nint telescope = kept.Tele;
        byte tag = HeaderAt(telescope).RetTag;
        if (tag == (byte)ExprKind.BVar)
        {
            CountStep();
            nuint register = HeaderAt(telescope).RetPayload;
            nint arity = kept.Arity;
            return register >= (nuint)arity ? LooseArgument((uint)register) : Unsafe.Add(ref regs, arity - 1 - (nint)register);
        }
        if (tag == (byte)ExprKind.Sort)
        {
            CountStep();
            return HeaderAt(telescope).RetPayload == 0 ? PropVal() : ResultOfHead(kept.Head, HeaderAt(telescope).RetPayload, kept.Sub, default);
        }
        return EvalCompoundInFrame(ref regs, ref kept);
    }

    // A sort or a constant at the end of a telescope reads no argument. So it depends only on
    // the head as it is written, levels included, and is kept for the head during a session.
    private struct HeadResult
    {
        // The head above, the session below. No session is 0.
        internal ulong Key;
        internal uint Value;
    }

    // Stands for the level of a result that is a constant.
    private const uint NoLevel = uint.MaxValue;

    private readonly HeadResult[] _headResults;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ResultOfHead(uint head, uint level, uint sub, ExprId constant)
    {
        ref HeadResult slot = ref Table.AtField(in _headResults, (nint)(head & _mask16));
        return slot.Key == ((ulong)head << 32 | _mainGeneration) ? slot.Value : MakeResultOfHead(head, level, sub, constant, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint MakeResultOfHead(uint head, uint level, uint sub, ExprId constant, ref HeadResult slot)
    {
        uint value = level != NoLevel ? MkSort(EvalLevel(new LevelId((int)level), sub)) : EvalConst(constant, in TermAt(constant), sub);
        // A term made during the run can give its number back to another one.
        if (_scratchDepth == 0 && head < (uint)LoadedTerms.Length)
            slot = new HeadResult { Key = (ulong)head << 32 | _generation, Value = value };
        return value;
    }

    // Every way out is a jump. Without a copy in each caller it needs no frame, so it must not be marked NoInlining.
    [MethodImpl(NativeCode.Inline)]
    private uint EvalCompoundInFrame(ref uint regs, scoped ref KeptWords kept)
    {
        nint telescope = kept.Tele;
        int arity = kept.Arity;
        if (HeaderAt(telescope).RetAppOperands != 0)
        {
            if (HeaderAt(telescope).RetPayload != 0 && HeaderAt(telescope).RetAppMaxOffset <= (uint)arity)
                return GatherInFrame(in HeaderAt(telescope), ref regs, arity, kept.Sub);
        }
        else if (HeaderAt(telescope).RetTag < RetTagAppBVar1 && HeaderAt(telescope).RetTag != (byte)ExprKind.Const && HeaderAt(telescope).RetPayload - 1u < RetPlanSeen1 - 1u)
        {
            // Without further arguments the last one ends at word 32 of the frame. The plan
            // finds its variables before that word and has room for its temporaries after it.
            ref readonly TelePlan plan = ref Table.AtField(in _telePlans, (nint)HeaderAt(telescope).RetPayload);
            if (plan.Short && kept.Count == arity && plan.MinRegs <= arity)
            {
                CountPlan(in plan);
                return RunPlan(in plan, kept.Sub, ref Unsafe.Add(ref regs, arity));
            }
        }
        else if (HeaderAt(telescope).RetTag == (byte)ExprKind.Const)
        {
            CountStep();
            return ResultOfHead(kept.Head, NoLevel, kept.Sub, HeaderAt(telescope).RetExpr);
        }
        return EvalTelescopeReturnCompound(kept.Tele, MemoryMarshal.CreateReadOnlySpan(ref regs, arity), kept.Sub, kept.RevEpoch);
    }

    private uint GatherInFrame(in TelescopeHeader tele, ref uint regs, int arity, uint sub)
    {
        ulong operands = tele.RetAppOperands;
        CountSteps(sizeof(ulong) + 2 - (BitOperations.LeadingZeroCount(operands) >> 3));
        uint head = tele.RetPayload, fn;
        ref uint regEnd = ref Unsafe.Add(ref regs, arity);
        if ((int)head < 0) fn = base.MkConstMono(new NameId((int)(head & 0x3FFF_FFFFu)));
        else if (!base.TryGetEvalConst(tele.RetAppHead, (head & (1u << 30)) != 0 ? sub : ValueStore.EmptySub, out fn))
            return GatherNewHead(in tele, ref regEnd, sub);
        return GatherOperands(fn, operands, ref regEnd);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GatherNewHead(in TelescopeHeader tele, ref uint regEnd, uint sub)
    {
        uint head = tele.RetPayload;
        ulong operands = tele.RetAppOperands;
        uint fn = EvalConstSlow(tele.RetAppHead, new NameId((int)(head & 0x3FFF_FFFFu)),
            (head & (1u << 30)) != 0 ? sub : ValueStore.EmptySub, TermAt(tele.RetAppHead).B);
        return GatherOperands(fn, operands, ref regEnd);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ApplyRemaining(ExprId cur, ref uint frame, nint first, uint fnType, uint envId)
        => InferRemaining(cur, MemoryMarshal.CreateReadOnlySpan(ref Unsafe.As<uint, ExprId>(ref Unsafe.Add(ref frame, first)), 32 - (int)first),
            0, fnType, envId, ValueStore.EmptySub, checkMode: true);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckOtherHead(ExprId cur, ref uint frame, nint first, uint envId)
        => ApplyRemaining(cur, ref frame, first, Infer(cur, envId, ValueStore.EmptySub, checkMode: true), envId);

    // The frame is full and cur is one more application.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckLongApplication(ExprId expr, ExprId cur, ref uint frame, uint envId)
    {
        int count = 32;
        bool closedRoot = TermAt(expr).Loose == 0;
        while (true)
        {
            ref readonly Node node = ref TermAt(cur);
            if (node.Tag != ExprKind.App || (node.Loose == 0 && !closedRoot)) break;
            count++;
            cur = new ExprId(node.A);
        }
        return count == 32
            ? CheckOtherHead(cur, ref frame, 0, envId)
            : InferAppLarge(expr, cur, count, 0, false, envId, ValueStore.EmptySub, checkMode: true);
    }

    // The type of an application that is not checked, or is checked under a level
    // substitution. CheckApplication has the same rule for the rest.
    private uint InferAppFrom<TMode>(ExprId expr, in Node rootNode, uint envId, uint subId, int demand)
        where TMode : struct
    {
        bool checkMode = typeof(TMode) != typeof(TypeOnlyMode);
        bool openRoot = rootNode.Loose != 0 || subId != ValueStore.EmptySub;
        int argBase = _inferArgTop;
        if (argBase + ArgFrame > _inferArgBuf.Length) GrowInferArgBuf();
        _inferArgTop = argBase + ArgFrame;
        try
        {
            Span<ExprId> suffix = _inferArgBuf.AsSpan(argBase, 32);
            suffix[31] = new ExprId(rootNode.B);
            int count = 1;
            ExprId cur = new(rootNode.A);
            ref readonly Node cn = ref TermAt(cur);
            while (cn.Tag == ExprKind.App)
            {
                // A closed prefix has a type of its own. An open one is not looked up: the answer
                // is seldom there, and taking it gives up the telescope for the other arguments.
                if (!checkMode && openRoot && cn.Loose == 0 && subId == ValueStore.EmptySub) break;
                count++;
                if (count <= 32) suffix[32 - count] = new ExprId(cn.B);
                cur = new ExprId(cn.A);
                cn = ref TermAt(cur);
            }

            if (count > 32)
                return InferAppLarge(expr, cur, count, 0, false, envId, subId, checkMode);

            Span<ExprId> args = suffix[(32 - count)..];
            int i = 0;
            uint fnType;
            if (cn.Tag != ExprKind.Const)
                fnType = Infer(cur, envId, subId, checkMode);
            else if (TryLinkTelescope(cur, in cn, subId, checkMode, out int teleIndex, out uint piSub, out fnType))
            {
                uint revEpoch = 0;
                Span<uint> regs = MemoryMarshal.Cast<ExprId, uint>(args);
                int teleStart = HeaderAt(teleIndex).Start;
                int arity = HeaderAt(teleIndex).Arity;
                i = Math.Min(count, arity);
                ReadArguments<TMode>(regs, i, envId, subId, demand != 0, piSub, teleStart, ref revEpoch);
                uint spine = 0;
                if (demand != 0 && i == count)
                {
                    spine = MaterializeDemandedSpine(expr, cur, subId, regs, demand);
                    uint known = base.MemoAt(spine).Type;
                    if (known != 0) return known;
                }
                fnType = i < arity
                    ? EvalPartialTelescope(teleIndex, teleStart, i, arity, regs[..i], piSub, ref revEpoch)
                    : EvalTelescopeReturn(teleIndex, regs[..i], piSub, revEpoch);
                if (spine != 0)
                {
                    if (!_absentRead) base.MemoAt(spine).Type = fnType;
                    return fnType;
                }
            }
            return i == count ? fnType : InferRemaining(cur, args, i, fnType, envId, subId, checkMode);
        }
        finally
        {
            _inferArgTop = argBase;
        }
    }

    // The checked arguments of one telescope, from register i up to steps. It is
    // most of what checking does, so it keeps only the checker, both tables, the
    // index and the environment over a call, as many values as survive one in
    // registers. What else it needs is read again, and rare forms are calls.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void CheckArguments<TMode, TSyntax>(ref uint regs, nint i, uint envId, ref KeptWords kept)
        where TMode : struct where TSyntax : struct
    {
        // Checking an argument may compile telescopes and move this table.
        // The old array keeps every binder of this one. At worst it lacks
        // a domain compiled since, and the uncompiled form is as good.
        ref TelescopeBinder binders = ref Table.AtField(in _teleBinders, kept.Start);
        do
        {
            // Its number goes into the address of each word that is read, as in the walk to the head.
            nuint number = Unsafe.Add(ref regs, i);
            // It is kept in this one form: a copy with half the width would need a place of its own.
            kept.Argument = (uint)number;
            ref TermUnit loaded = ref kept.Loaded;
            ref readonly Node written = ref SpineNode<TSyntax>(number);
            nuint actual;
            if (SpinePart<TSyntax>(ref loaded, number, in written).Tag == ExprKind.App)
            {
                if (SpinePart<TSyntax>(ref loaded, number, in written).Loose == 0)
                    actual = CheckClosedArgument(new ExprId((uint)number), in SyntaxNode<TSyntax>(ref loaded, number), NeedsValue<TMode>(ref binders, i), out Unsafe.Add(ref regs, i));
                else
                {
                    ref readonly Node node = ref SyntaxNode<TSyntax>(ref loaded, number);
                    if (NextStepPassesLimit())
                    {
                        BurnAtLimit();
                        node = ref TermAt(new ExprId((uint)number));
                    }
                    else _stepsLeft--;
                    if (NeedsValue<TMode>(ref binders, i))
                        actual = VerifyOpenAppDemand(new ExprId((uint)number), in node, envId, out Unsafe.Add(ref regs, i));
                    else actual = VerifyOpenAppNoDemand<TSyntax>(new ExprId((uint)number), in node, envId, ref kept.Loaded, ref kept.Root);
                }
            }
            else if (SpinePart<TSyntax>(ref loaded, number, in written).Tag == ExprKind.BVar)
            {
                nuint value = base.EnvLookup((nuint)envId, (nuint)SpinePart<TSyntax>(ref loaded, number, in written).A);
                Unsafe.Add(ref regs, i) = (uint)value;
                actual = TypeOf(value);
            }
            else if (SpinePart<TSyntax>(ref loaded, number, in written).Tag == ExprKind.Lam && (SpinePart<TSyntax>(ref loaded, number, in written).Loose != 0 || FirstMeeting(new ExprId((uint)number))))
            {
                // Its type is never built. The domain is checked against the body.
                TelescopeBinder domain = Unsafe.Add(ref binders, i);
                InferOpenLamArg(kept.Start + (int)i, new ExprId((uint)number), envId, ValueStore.EmptySub, domain, domain.Operand,
                    MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub, ref kept.RevEpoch, (int)i);
                Unsafe.Add(ref regs, i) = ValueStore.DummyVal;
                if (NeedsValue<TMode>(ref binders, i))
                {
                    CountStep();
                    Unsafe.Add(ref regs, i) = EvalLambda(new ExprId((uint)number), in TermAt(new ExprId((uint)number)), envId, ValueStore.EmptySub);
                }
                continue;
            }
            else if (SpinePart<TSyntax>(ref loaded, number, in written).Tag == ExprKind.Const)
                actual = InferConstArg(new ExprId((uint)number), in SyntaxNode<TSyntax>(ref loaded, number), NeedsValue<TMode>(ref binders, i), out Unsafe.Add(ref regs, i));
            else if (SpinePart<TSyntax>(ref loaded, number, in written).Tag == ExprKind.LetE && SpinePart<TSyntax>(ref loaded, number, in written).Loose != 0)
                actual = CheckLetArgument(new ExprId((uint)number), envId, ref regs, (int)i, ref kept);
            else actual = CheckOtherArgument(new ExprId((uint)number), in SyntaxNode<TSyntax>(ref loaded, number), envId, NeedsValue<TMode>(ref binders, i), out Unsafe.Add(ref regs, i));

            nuint operand = Unsafe.Add(ref binders, i).Operand;
            if ((uint)operand < (uint)i)
            {
                // The domain is an earlier register.
                uint expected = Unsafe.Add(ref regs, i - 1 - (nint)operand);
                if ((uint)actual != expected)
                {
                    CountStep();
                    ConvertArgument((uint)actual, expected, new ExprId(kept.Argument), (int)i);
                }
            }
            else if ((uint)operand >= SortDomain
                ? !MatchesLeafDomain((uint)operand, ref binders, i, (uint)actual, kept.Sub)
                : (uint)operand < PatDomainBase
                    ? !MatchesAppExactly(operand, actual, ref Unsafe.Add(ref regs, i), (int)i, kept.Sub)
                        && !MatchBinderApp(kept.Start + (int)i, operand, (uint)actual, new ExprId(kept.Argument), MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub)
                    : !((uint)operand < WrapperDomainBase
                        // Most of the rest, and for these neither the place nor the domain is needed.
                        ? MatchPatRoot((int)((uint)operand - PatDomainBase), (uint)actual, MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub, new ExprId(kept.Argument))
                        : MatchBinderGeneral(kept.Start + (int)i, Unsafe.Add(ref binders, i), (uint)actual, new ExprId(kept.Argument), MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub)))
                ConvertBinderMiss(_teleBinders[kept.Start + (int)i], (uint)actual, new ExprId(kept.Argument), MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub, kept.RevEpoch, (int)i);

            if (!NeedsValue<TMode>(ref binders, i))
                Unsafe.Add(ref regs, i) = ValueStore.DummyVal;
            else if (Unsafe.Add(ref regs, i) != ValueStore.DummyVal)
                CountStep();
            else
                Unsafe.Add(ref regs, i) = EvaluateCheckedArgument(new ExprId(kept.Argument), envId);
        } while (++i < kept.Steps);
    }

    // A closed lambda is checked against its domain when it is met first. If it comes
    // back, its type is built and kept, and the next ones find it there.
    private bool FirstMeeting(ExprId lambda)
    {
        if (base.MayHaveCheckedClosed(lambda)) return false;
        base.MarkCheckedClosed(lambda);
        return true;
    }

    // A demanded neutral spine includes even the arguments that disappear
    // from its type.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool NeedsValue<TMode>(ref TelescopeBinder binders, nint i) where TMode : struct
        => typeof(TMode) == typeof(MaterializeMode) || Unsafe.Add(ref binders, i).NeedsValue;

    private uint CountAndCheckClosed(ExprId expr, in Node node)
    {
        Burn();
        return CheckClosed<VerifyMode>(expr, in node);
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint CheckClosedArgument(ExprId arg, in Node node, bool needsValue, out uint value)
    {
        if (needsValue) return VerifyClosedApplication(arg, in node, out value);
        value = ValueStore.DummyVal;
        return CountAndCheckClosed(arg, in node);
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint CheckOtherArgument(ExprId arg, in Node node, uint envId, bool needsValue, out uint value)
    {
        if (node.Tag == ExprKind.Sort) return InferSortArg(in node, ValueStore.EmptySub, needsValue, out value);
        value = ValueStore.DummyVal;
        return Infer(arg, envId, ValueStore.EmptySub, checkMode: true);
    }

    // The value of an argument whose check did not leave one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvaluateCheckedArgument(ExprId arg, uint envId)
    {
        ref readonly Node node = ref TermAt(arg);
        return node.Tag == ExprKind.App && node.Loose != 0
            ? ForceApplication(CheckedClosure(arg, in node, envId), arg, envId, ValueStore.EmptySub)
            : Eval(arg, envId, ValueStore.EmptySub);
    }

    private int CheckedClosure(ExprId arg, in Node node, uint envId)
    {
        int closure = base.ExactClosureFor(arg, envId);
        return closure != 0 ? closure : DemandOpenApplication(arg, in node, envId);
    }

    // The same for types that are only read, and for checks under a level
    // substitution.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ReadArguments<TMode>(Span<uint> regs, int steps,
        uint envId, uint subId, bool demanded, uint piSub, int teleStart, ref uint revEpoch) where TMode : struct
    {
        ref TelescopeBinder binders = ref Unsafe.Add(ref Table.First(in _teleBinders), teleStart);
        for (int i = 0; i < steps; i++)
        {
            TelescopeBinder binder = Unsafe.Add(ref binders, i);
            bool needsValue = demanded || binder.NeedsValue;
            ref uint result = ref regs[i];
            ExprId arg = new(result);
            int child = 0;
            if (typeof(TMode) != typeof(TypeOnlyMode))
            {
                ref readonly Node node = ref TermAt(arg);
                ReadOnlySpan<uint> prior = regs[..i];
                result = ValueStore.DummyVal;
                if (node.Tag == ExprKind.Lam && node.Loose != 0)
                    InferOpenLamArg(teleStart + i, arg, envId, subId, binder, binder.Operand, prior, piSub, ref revEpoch, i);
                else
                {
                    uint actual;
                    if (node.Tag == ExprKind.App && node.Loose != 0)
                    {
                        Burn();
                        actual = VerifyClosure(arg, in node, envId, subId, out child, out result, needsValue);
                    }
                    else if (node.Tag == ExprKind.BVar)
                    {
                        result = base.EnvLookup(envId, node.A);
                        actual = TypeOf(result);
                    }
                    else if (node.Tag == ExprKind.Sort)
                        actual = InferSortArg(in node, subId, needsValue, out result);
                    else actual = Infer(arg, envId, subId, checkMode: true);

                    if (binder.Operand < (uint)i)
                    {
                        uint expected = regs[i - 1 - (int)binder.Operand];
                        if (actual != expected)
                        {
                            CountStep();
                            ConvertArgument(actual, expected, arg, i);
                        }
                    }
                    else MatchArgument(teleStart + i, binder, actual, arg, prior, piSub, revEpoch);
                }
            }

            if (!needsValue)
                result = ValueStore.DummyVal;
            else if (typeof(TMode) != typeof(TypeOnlyMode) && result != ValueStore.DummyVal)
                CountStep();
            else if (child != 0)
                result = ForceApplication(child, arg, envId, subId);
            else
                result = Eval(arg, envId, subId);
        }
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private void InferOpenLamArg(
        int binderIdx, ExprId argExpr, uint envId, uint subId, TelescopeBinder binder, uint operand,
        ReadOnlySpan<uint> revEnv, uint piSub, ref uint revEpoch, int i)
    {
        // As in CheckOpenLamAgainstForall, the function has no entry of its own.
        if (operand < (uint)i)
        {
            uint expected = revEnv[i - 1 - (int)operand];
            CheckTermCore(argExpr, envId, subId, expected, null, allowEagerReduce: false, argIndex: i);
        }
        else if (_a.Kind(binder.Domain) == ExprKind.ForallE)
        {
            CheckOpenLamAgainstForall(binderIdx, argExpr, envId, subId, binder, revEnv, piSub, i);
        }
        else
        {
            uint expected = EvalBinderDomain(binder, revEnv, piSub, ref revEpoch);
            CheckTermCore(argExpr, envId, subId, expected, null, allowEagerReduce: false, argIndex: i);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferSortArg(in Node argNode, uint subId, bool needsValue, out uint argValue)
    {
        LevelId l = new((int)argNode.A);
        if (subId == ValueStore.EmptySub) CheckLevelDeclared(l);
        LevelId ev = EvalLevel(l, subId);
        argValue = needsValue
            ? (ev == LevelArena.Zero ? PropVal() : MkSort(ev))
            : ValueStore.DummyVal;
        return MkSort(_lv.Succ(ev));
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint EvalArgSlow(ExprId arg, uint envId, uint subId)
        => Eval(arg, envId, subId);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalPartialTelescope(int teleIndex, int teleStart, int i, int teleArity, ReadOnlySpan<uint> revEnv, uint piSub, ref uint revEpoch)
    {
        if (i == teleArity - 1)
            return EvalPartialLastBinder(teleIndex, _teleBinders[teleStart + i], revEnv, piSub, ref revEpoch);
        ExprId remPi = HeaderAt(teleIndex).RootPi;
        for (int k = 0; k < i; k++) remPi = new ExprId(TermAt(remPi).B);
        if (revEpoch == 0) revEpoch = NextRevEpoch();
        return EvalRev(remPi, revEnv, piSub, revEpoch);
    }

    // The arguments stand in the frame of the application, see ConstantRow.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint MaterializeDemandedSpineEmpty(ExprId expr, ExprId cur, in Node curNode, ref uint regs, int count, int demand)
    {
        CountStep();
        uint head;
        if (curNode.B == 0) head = base.MkConstMono(new NameId((int)curNode.A));
        else if (!base.TryGetEvalConst(cur, ValueStore.EmptySub, out head))
            head = EvalConstSlow(cur, new NameId((int)curNode.A), ValueStore.EmptySub, curNode.B);
        uint spine = base.ConstantRow(head, ref regs, count);
        if (demand > 0) base.ForceClosure(demand, spine);
        else base.PutEvalClosed(expr, ValueStore.EmptySub, spine);
        return spine;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint MaterializeDemandedSpine(ExprId expr, ExprId cur, uint subId, ReadOnlySpan<uint> revEnv, int demand)
    {
        CountStep();
        uint head = EvalConst(cur, in TermAt(cur), subId);
        uint spine = base.ConstantApplication(head, revEnv);
        if (demand > 0) base.ForceClosure(demand, spine);
        else base.PutEvalClosed(expr, ValueStore.EmptySub, spine);
        return spine;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferRemaining(ExprId cur, ReadOnlySpan<ExprId> args, int i, uint fnType,
        uint envId, uint subId, bool checkMode)
    {
        int count = args.Length;
#else
#if DIESIS_V2
    private uint InferApp(ExprId expr, uint envId, uint subId, bool checkMode, int demand = 0)
#else
    private uint InferApp(ExprId expr, uint envId, uint subId, bool checkMode)
#endif
    {
        ref readonly Node rootNode = ref TermAt(expr);
        bool rootClosed = rootNode.Loose == 0 && subId == ValueStore.EmptySub;
        // Collect the suffix as we search for a checked prefix. A prefix
        // that supplies the function type contributes no arguments here.
        Span<ExprId> suffix = stackalloc ExprId[32];
        suffix[^1] = new ExprId(rootNode.B);
        int count = 1;
        ExprId cur = new ExprId(rootNode.A);
        uint prefixType = 0;
        bool hasPrefixType = false;
#if DIESIS_V3
        int checkedPrefix = 0;
#endif
        while (true)
        {
            ref readonly Node cn = ref TermAt(cur);
            if (cn.Tag != ExprKind.App) break;
            if (!rootClosed)
            {
                if (cn.Loose == 0 && subId == ValueStore.EmptySub)
                {
#if DIESIS_V3
                    ExprId head = new ExprId(cn.C);
                    if (checkMode && count < suffix.Length && _a.Kind(head) == ExprKind.Const)
                    {
                        ExprId walk = cur;
                        int total = count;
                        while (walk != head && total < suffix.Length)
                        {
                            ref readonly Node app = ref TermAt(walk);
                            total++;
                            suffix[^total] = new ExprId(app.B);
                            walk = new ExprId(app.A);
                        }
                        if (walk == head)
                        {
                            Infer(cur, envId, subId, checkMode: true);
                            checkedPrefix = total - count;
                            count = total;
                            cur = head;
                        }
                    }
#endif
                    break;
                }
                if ((!checkMode || base.MayHaveCheckedOpen(cur))
                    && TryLookupCachedInfer(cur, envId, subId, checkMode, out prefixType))
                {
                    hasPrefixType = true;
                    break;
                }
            }
            if (count < suffix.Length)
                suffix[suffix.Length - 1 - count] = new ExprId(cn.B);
            count++;
            cur = new ExprId(cn.A);
        }

        if (count > suffix.Length)
            return InferAppLarge(expr, cur, count, prefixType, hasPrefixType, envId, subId, checkMode);

        Span<ExprId> args = suffix[^count..];

        uint fnType;
        int i = 0;

        // Fast path: Const head -> peel leading ForallE binders directly on a stack array
        // without calling GetConstType, Whnf, MkForall, EnvPush, or EnvFrame.
        if (!hasPrefixType && _a.Kind(cur) == ExprKind.Const)
        {
            ref readonly Node cNode = ref TermAt(cur);
#if DIESIS_V2
            if (TryLink(cur, in cNode, subId, checkMode, out ExprId piExpr, out uint piSub, out fnType))
            {
#else
            ReadOnlySpan<LevelId> us = _a.ConstLevels(cur);
            if (checkMode && subId == ValueStore.EmptySub)
            {
                for (int u = 0; u < us.Length; u++) CheckLevelDeclared(us[u]);
            }

            ConstantInfo info = RequireConstant(new NameId((int)cNode.A));
            if (us.Length != info.LevelParams.Length)
                throw new TypeCheckException(
                    $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {us.Length}.");

            uint listId = EvalConstLevelList(cur, subId);
            ExprId piExpr = info.Type;
            ref readonly Node piRoot = ref TermAt(piExpr);

            if (piRoot.Tag == ExprKind.ForallE)
            {
                uint piSub = (piRoot.Flags & ExprTraits.HasLevelParam) != 0
                    ? base.InternSubForConst(info.Name, info.LevelParams, listId)
                    : ValueStore.EmptySub;
#endif
                uint revEpoch = NextRevEpoch();
                Span<uint> revEnv = stackalloc uint[count];
                while (i < count)
                {
#if DIESIS_V2
                    BinderCode instruction = Binder(piExpr);
                    if (instruction.Key == 0) break;
                    ExprId domExpr = instruction.Domain;
                    ExprId bodyExpr = instruction.Body;
                    bool needsValue = instruction.NeedsValue;
#else
                    ref readonly Node pn = ref TermAt(piExpr);
                    if (pn.Tag != ExprKind.ForallE) break;

                    ExprId domExpr = new ExprId(pn.A);
                    ExprId bodyExpr = new ExprId(pn.B);
#endif
                    uint argValue = ValueStore.DummyVal;
#if DIESIS_GRAPH
                    int child = 0;
#endif
#if DIESIS_V3
                    if (checkMode && i >= checkedPrefix)
#else
                    if (checkMode)
#endif
                    {
                        ExprId argExpr = args[i];
                        ref readonly Node argNode = ref TermAt(argExpr);
                        {
                            uint actualVal;
                            if (argNode.Tag == ExprKind.BVar)
                            {
                                argValue = base.EnvLookup(envId, argNode.A);
                                actualVal = TypeOf(argValue);
                            }
#if DIESIS_GRAPH
                            else if (argNode.Tag == ExprKind.App && argNode.Loose != 0)
                            {
                                Burn();
#if DIESIS_V2
                                actualVal = VerifyClosure(argExpr, in argNode, envId, subId, out child, needsValue);
#else
                                actualVal = VerifyClosure(argExpr, in argNode, envId, subId, out child);
#endif
                            }
#endif
                            else actualVal = Infer(argExpr, envId, subId, checkMode: true);
#if DIESIS_V2
                            if (instruction.Register >= (uint)i || actualVal != revEnv[i - 1 - (int)instruction.Register])
#endif
                            {
                                uint domVal = EvalRev(domExpr, revEnv[..i], piSub, revEpoch);
                                if (actualVal != domVal)
                                {
                                    bool setEager = IsEagerReduceApp(argExpr);
                                    bool equal;
                                    if (setEager && !_eagerReduce)
                                    {
                                        _eagerReduce = true;
                                        try { equal = IsDefEq(actualVal, domVal); }
                                        finally { _eagerReduce = false; }
                                    }
                                    else
                                    {
                                        equal = IsDefEq(actualVal, domVal);
                                    }
                                    if (!equal)
                                        throw new TypeCheckException($"Argument {i} has the wrong type.");
                                }
                            }
                        }
                    }

#if DIESIS_V2
                    if (!needsValue)
                    {
                        revEnv[i] = ValueStore.DummyVal;
                        demand = 0;
                    }
#else
                    if (!_a.UsesBVar0(bodyExpr)) revEnv[i] = ValueStore.DummyVal;
#endif
                    else if (argValue != ValueStore.DummyVal)
                    {
                        CountStep();
                        revEnv[i] = argValue;
                    }
#if DIESIS_GRAPH
                    else if (child != 0)
                    {
#if DIESIS_V4
                        revEnv[i] = ForceApplication(child, args[i], envId, subId);
#else
                        CountStep();
                        uint forced = base.ClosureAt(child).Value;
                        revEnv[i] = forced == 0
                            ? EvalCompound(args[i], in TermAt(args[i]), envId, subId, child)
                            : forced;
#endif
                    }
#endif
                    else revEnv[i] = Eval(args[i], envId, subId);
                    piExpr = bodyExpr;
                    i++;
                }

                fnType = EvalRev(piExpr, revEnv[..i], piSub, revEpoch);
#if DIESIS_V2
                // Every argument was checked and materialized in source order.
                // With a neutral constant head this is exactly the value that
                // the caller would reconstruct by walking the spine again.
                if (demand != 0 && i == count)
                {
                    CountStep();
                    uint head = EvalConst(cur, in cNode, subId);
                    base.ForceClosure(demand, base.MkApp(head, revEnv));
                }
#endif
            }
#if !DIESIS_V2
            else
            {
                fnType = GetConstType(info, listId);
            }
#endif
        }
        else
        {
            fnType = hasPrefixType ? prefixType : Infer(cur, envId, subId, checkMode);
        }
#endif
        while (i < count)
        {
#if DIESIS_V5
            ref readonly ValNode fnNode = ref base.ValueAt(fnType);
            ValKind fk = fnNode.Kind;
            if (!IsForallKind(fk))
            {
                fnType = Whnf(fnType);
                fnNode = ref base.ValueAt(fnType);
                fk = fnNode.Kind;
                if (!IsForallKind(fk))
                    ThrowNotFunction(FullArgIndex(cur, i));
            }

            if (fk == ValKind.ForallConst)
            {
                uint domVal = fnNode.A;
                uint nextType = fnNode.B;
                if (checkMode)
                {
                    ExprId argExpr = args[i];
                    ref readonly Node argNode = ref TermAt(argExpr);
                    if (argNode.Tag == ExprKind.Lam && argNode.Loose != 0)
                    {
                        CheckTerm(argExpr, envId, subId, domVal, null, argIndex: _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                    }
                    else
                    {
                        uint actualVal;
                        if (argNode.Tag == ExprKind.BVar)
                            actualVal = TypeOfVariable(envId, argNode.A);
                        else if (argNode.Tag == ExprKind.App && argNode.Loose != 0 && subId == ValueStore.EmptySub)
                        {
                            Burn();
                            actualVal = CheckOpenBody(argExpr, in argNode, envId);
                        }
                        else actualVal = Infer(argExpr, envId, subId, checkMode: true);
                        if (actualVal != domVal)
                            ConvertArgument(actualVal, domVal, argExpr, _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                    }
                }
                fnType = nextType;
                i++;
                continue;
            }

            uint depDom = base.BinderWord(fnType);
            ExprId piBodyExpr = new(fnNode.A);
            uint piBodyEnv = fnNode.B;
            uint piBodySub = fnNode.C;
            bool uses = _a.UsesBVar0(piBodyExpr);
            int child = 0;
            uint argValCached = ValueStore.DummyVal;
            if (checkMode)
            {
                ExprId argExpr = args[i];
                ref readonly Node argNode = ref TermAt(argExpr);
                if (argNode.Tag == ExprKind.Lam && argNode.Loose != 0)
                {
                    CheckTerm(argExpr, envId, subId, depDom, null, argIndex: _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                }
                else
                {
                    uint actualVal;
                    if (argNode.Tag == ExprKind.BVar)
                    {
                        actualVal = TypeOfVariable(envId, argNode.A);
                        argValCached = _outVal;
                    }
                    else if (uses && argNode.Tag == ExprKind.App && argNode.Loose != 0)
                    {
                        Burn();
                        // Under a substitution in a method of its own. Its locals would be cleared here each time.
                        actualVal = subId == ValueStore.EmptySub
                            ? VerifyOpenAppDemandOut(argExpr, in argNode, envId)
                            : VerifyClosureOut(argExpr, in argNode, envId, subId, demand: true);
                        child = _outClosure;
                        argValCached = _outVal;
                    }
                    else if (uses && argNode.Tag == ExprKind.App && subId == ValueStore.EmptySub)
                        actualVal = VerifyClosedApplication(argExpr, in argNode, out argValCached);
                    else actualVal = Infer(argExpr, envId, subId, checkMode: true);
                    if (actualVal != depDom)
                        ConvertArgument(actualVal, depDom, argExpr, _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                }
            }

            if (fk == ValKind.Forall && i + 1 < count && _a.Kind(piBodyExpr) == ExprKind.ForallE)
            {
                uint argVal0;
                if (!uses) argVal0 = ValueStore.DummyVal;
                else if (argValCached != ValueStore.DummyVal) { CountStep(); argVal0 = argValCached; }
                else if (child != 0) argVal0 = ForceApplication(child, args[i], envId, subId);
                else argVal0 = EvalApart(args[i], envId, subId);
                fnType = InferRemainingPis(cur, args, i + 1, argVal0, piBodyEnv, piBodySub, piBodyExpr, envId, subId, checkMode);
                i = _outArity;
                continue;
            }

            if (!uses)
            {
                fnType = InstForallApart(fnType, ValueStore.DummyVal);
            }
            else
            {
                uint argVal;
                if (argValCached != ValueStore.DummyVal) { CountStep(); argVal = argValCached; }
                else if (child != 0) argVal = ForceApplication(child, args[i], envId, subId);
                else argVal = EvalApart(args[i], envId, subId);
                fnType = InstForallApart(fnType, argVal);
            }
#else
            fnType = Whnf(fnType);
            if (!IsForallKind(base.ValueAt(fnType).Kind))
                throw new TypeCheckException($"Applied a term of non-function type at argument {FullArgIndex(cur, i)}.");

            uint domVal = ForallDomain(fnType);
            if (checkMode)
            {
                ExprId argExpr = args[i];
                uint actualVal = _a.Kind(argExpr) == ExprKind.BVar
                    ? TypeOf(base.EnvLookup(envId, TermAt(argExpr).A))
                    : Infer(argExpr, envId, subId, checkMode: true);
                if (actualVal != domVal)
                {
                    bool setEager = IsEagerReduceApp(argExpr);
                    bool equal;
                    if (setEager && !_eagerReduce)
                    {
                        _eagerReduce = true;
                        try { equal = IsDefEq(actualVal, domVal); }
                        finally { _eagerReduce = false; }
                    }
                    else
                    {
                        equal = IsDefEq(actualVal, domVal);
                    }
                    if (!equal)
                        throw new TypeCheckException($"Argument {(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i)} has the wrong type.");
                }
            }

            if (!ForallUsesArg(fnType))
            {
                fnType = InstForall(fnType, ValueStore.DummyVal);
            }
            else
            {
                uint argVal = Eval(args[i], envId, subId);
                fnType = InstForall(fnType, argVal);
            }
#endif
            i++;
        }

        return fnType;
    }

#if DIESIS_V5
    // The type of the value that an environment gives to a variable, which is left in _outVal.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint TypeOfVariable(uint env, uint index)
    {
        uint value = base.EnvLookup(env, index);
        uint type = TypeOf(value);
        _outVal = value;
        return type;
    }

    // The arguments from number i on, as far as the type is written as one function type in
    // another. The value of the argument before them is the innermost binding. The number of the
    // first one after them is left in _outArity. In a method of its own: its places in the frame
    // would be cleared for every application that has none of this.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferRemainingPis(ExprId cur, ReadOnlySpan<ExprId> args, int i, uint before, uint piEnv, uint piSub, ExprId piExpr,
        uint envId, uint subId, bool checkMode)
    {
        int count = args.Length;
        piEnv = base.EnvPush(piEnv, before);
        while (i < count)
        {
            ref readonly Node pn = ref TermAt(piExpr);
            if (pn.Tag != ExprKind.ForallE) break;
            ExprId nextBody = new(pn.B);
            bool nextUses = _a.UsesBVar0(nextBody);
            int nextChild = 0;
            uint nextCached = ValueStore.DummyVal;
            if (checkMode)
            {
                uint nextDom = EvalApart(new ExprId(pn.A), piEnv, piSub);
                ExprId argExpr = args[i];
                ref readonly Node argNode = ref TermAt(argExpr);
                if (argNode.Tag == ExprKind.Lam && argNode.Loose != 0)
                {
                    CheckTerm(argExpr, envId, subId, nextDom, null, argIndex: _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                }
                else
                {
                    uint actualVal;
                    if (argNode.Tag == ExprKind.BVar)
                    {
                        nextCached = base.EnvLookup(envId, argNode.A);
                        actualVal = TypeOf(nextCached);
                    }
                    else if (nextUses && argNode.Tag == ExprKind.App && argNode.Loose != 0)
                    {
                        Burn();
                        actualVal = subId == ValueStore.EmptySub
                            ? VerifyOpenAppDemandOut(argExpr, in argNode, envId)
                            : VerifyClosureOut(argExpr, in argNode, envId, subId, demand: true);
                        nextChild = _outClosure;
                        nextCached = _outVal;
                    }
                    else if (nextUses && argNode.Tag == ExprKind.App && subId == ValueStore.EmptySub)
                        actualVal = VerifyClosedApplication(argExpr, in argNode, out nextCached);
                    else actualVal = Infer(argExpr, envId, subId, checkMode: true);
                    if (actualVal != nextDom)
                        ConvertArgument(actualVal, nextDom, argExpr, _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                }
            }
            uint nextArgVal;
            if (!nextUses) nextArgVal = ValueStore.DummyVal;
            else if (nextCached != ValueStore.DummyVal) { CountStep(); nextArgVal = nextCached; }
            else if (nextChild != 0) nextArgVal = ForceApplication(nextChild, args[i], envId, subId);
            else nextArgVal = EvalApart(args[i], envId, subId);
            piEnv = base.EnvPush(piEnv, nextArgVal);
            piExpr = nextBody;
            i++;
        }
        uint type = EvalApart(piExpr, piEnv, piSub);
        _outArity = i;
        return type;
    }
#endif

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferAppLarge(
        ExprId expr,
        ExprId cur,
        int count,
        uint prefixType,
        bool hasPrefixType,
        uint envId,
        uint subId,
        bool checkMode)
    {
        ExprId[] rentedArgs = ArrayPool<ExprId>.Shared.Rent(count);
        try
        {
            Span<ExprId> args = rentedArgs.AsSpan(0, count);
            ExprId walk = expr;
            for (int k = count - 1; k >= 0; k--)
            {
                ref readonly Node wn = ref TermAt(walk);
                args[k] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint fnType;
            int i = 0;

            if (!hasPrefixType && _a.Kind(cur) == ExprKind.Const)
            {
                ref readonly Node cNode = ref TermAt(cur);
                ReadOnlySpan<LevelId> us = _a.ConstLevels(cur);
                if (checkMode && subId == ValueStore.EmptySub)
                {
                    for (int u = 0; u < us.Length; u++) CheckLevelDeclared(us[u]);
                }

                ConstantInfo info = RequireConstant(new NameId((int)cNode.A));
                if (us.Length != info.LevelParams.Length)
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {us.Length}.");

                uint listId = EvalConstLevelList(cur, subId);
                ExprId piExpr = info.Type;
                ref readonly Node piRoot = ref TermAt(piExpr);

                if (piRoot.Tag == ExprKind.ForallE)
                {
                    uint piSub = (piRoot.Flags & ExprTraits.HasLevelParam) != 0
                        ? base.InternSubForConst(info.Name, info.LevelParams, listId)
                        : ValueStore.EmptySub;
                    uint revEpoch = NextRevEpoch();
                    uint[] rentedRev = ArrayPool<uint>.Shared.Rent(count);
                    try
                    {
                        Span<uint> revEnv = rentedRev.AsSpan(0, count);
                        while (i < count)
                        {
                            ref readonly Node pn = ref TermAt(piExpr);
                            if (pn.Tag != ExprKind.ForallE) break;

                            ExprId domExpr = new ExprId(pn.A);
                            ExprId bodyExpr = new ExprId(pn.B);
                            if (checkMode)
                            {
                                ExprId argExpr = args[i];
                                ref readonly Node argNode = ref TermAt(argExpr);
                                uint actualVal = argNode.Tag == ExprKind.BVar
                                    ? TypeOf(base.EnvLookup(envId, argNode.A))
                                    : Infer(argExpr, envId, subId, checkMode: true);
                                uint domVal = EvalRev(domExpr, revEnv[..i], piSub, revEpoch);
                                if (actualVal != domVal)
                                {
                                    bool setEager = IsEagerReduceApp(argExpr);
                                    bool equal;
                                    if (setEager && !_eagerReduce)
                                    {
                                        _eagerReduce = true;
                                        try { equal = IsDefEq(actualVal, domVal); }
                                        finally { _eagerReduce = false; }
                                    }
                                    else
                                    {
                                        equal = IsDefEq(actualVal, domVal);
                                    }
                                    if (!equal)
#if DIESIS_V5
                                        ThrowArgumentType(i);
#else
                                        throw new TypeCheckException($"Argument {i} has the wrong type.");
#endif
                                }
                            }

                            revEnv[i] = !_a.IsClosed(bodyExpr) && _a.UsesBVar0(bodyExpr)
                                ? Eval(args[i], envId, subId)
                                : ValueStore.DummyVal;
                            piExpr = bodyExpr;
                            i++;
                        }

                        fnType = EvalRev(piExpr, revEnv[..i], piSub, revEpoch);
                    }
                    finally
                    {
                        ArrayPool<uint>.Shared.Return(rentedRev);
                    }
                }
                else
                {
                    fnType = GetConstType(info, listId);
                }
            }
            else
            {
                fnType = hasPrefixType ? prefixType : Infer(cur, envId, subId, checkMode);
            }

            while (i < count)
            {
                fnType = Whnf(fnType);
                if (!IsForallKind(base.ValueAt(fnType).Kind))
#if DIESIS_V5
                    ThrowNotFunction(FullArgIndex(cur, i));
#else
                    throw new TypeCheckException($"Applied a term of non-function type at argument {FullArgIndex(cur, i)}.");
#endif

                uint domVal = ForallDomain(fnType);
                if (checkMode)
                {
                    ExprId argExpr = args[i];
                    uint actualVal = _a.Kind(argExpr) == ExprKind.BVar
                        ? TypeOf(base.EnvLookup(envId, TermAt(argExpr).A))
                        : Infer(argExpr, envId, subId, checkMode: true);
                    if (actualVal != domVal)
                    {
                        bool setEager = IsEagerReduceApp(argExpr);
                        bool equal;
                        if (setEager && !_eagerReduce)
                        {
                            _eagerReduce = true;
                            try { equal = IsDefEq(actualVal, domVal); }
                            finally { _eagerReduce = false; }
                        }
                        else
                        {
                            equal = IsDefEq(actualVal, domVal);
                        }
                        if (!equal)
#if DIESIS_V5
                            ThrowArgumentType(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
#else
                            throw new TypeCheckException($"Argument {(_a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i)} has the wrong type.");
#endif
                    }
                }

                if (!ForallUsesArg(fnType))
                    fnType = InstForall(fnType, ValueStore.DummyVal);
                else
                    fnType = InstForall(fnType, Eval(args[i], envId, subId));
                i++;
            }

            return fnType;
        }
        finally
        {
            ArrayPool<ExprId>.Shared.Return(rentedArgs);
        }
    }

    private bool TryLookupCachedInfer(ExprId expr, uint envId, uint subId, bool checkMode, out uint typeVal)
    {
        if (_a.IsClosed(expr) && subId == ValueStore.EmptySub)
        {
            if (checkMode)
            {
                ref readonly ValueStore.CheckedExprSlot cached = ref base.CheckedExprSlotAt(expr);
                if (cached.Epoch == base.CheckedExprEpoch && cached.ExprId == expr.Value
                    && Sees(cached.MaxConstOrder)
                    && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
                {
                    NoteRead(cached.MaxConstOrder);
                    typeVal = cached.TypeVal;
                    return true;
                }
                typeVal = 0;
                return false;
            }
            else
            {
                ref readonly ValueStore.CheckedExprSlot checkedHit = ref base.CheckedExprSlotAt(expr);
                if (checkedHit.Epoch == base.CheckedExprEpoch && checkedHit.ExprId == expr.Value
                    && Sees(checkedHit.MaxConstOrder))
                {
                    NoteRead(checkedHit.MaxConstOrder);
                    typeVal = checkedHit.TypeVal;
                    return true;
                }
                return base.TryGetInferOnly(expr, _visibleBelow, out typeVal);
            }
        }

        uint effSub = (_a.Flags(expr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        if (checkMode)
        {
#if DIESIS_V5
            // An open function is nearly always checked against an expected
            // type, which leaves no judgment of its own. Fewer than one search
            // in fifty found one, so the caller checks the function instead.
            if (_a.Kind(expr) == ExprKind.Lam)
            {
                typeVal = 0;
                return false;
            }
#endif
            if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot openHit)
                && Sees(openHit.MaxConstOrder)
                && UParamSetIsSubset(openHit.UParamSetId, _currentUParamSetId))
            {
                NoteRead(openHit.MaxConstOrder);
                typeVal = openHit.TypeVal;
                return true;
            }
            typeVal = 0;
            return false;
        }

        if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot openChecked)
            && Sees(openChecked.MaxConstOrder))
        {
            NoteRead(openChecked.MaxConstOrder);
            typeVal = openChecked.TypeVal;
            return true;
        }
        return TryInferOnlyOpen(expr, envId, effSub, out typeVal);
    }

    private uint InferLam(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        ExprId domExpr = _a.BindingDomain(expr);
        ExprId bodyExpr = _a.BindingBody(expr);
#if DIESIS_V4
        uint domVal = EvaluateDomain(domExpr, envId, subId, checkMode);
#else
        if (checkMode) EnsureSort(domExpr, envId, subId, checkMode: true);
        uint domVal = Eval(domExpr, envId, subId);
#endif

        if (checkMode)
        {
            uint savedDepth = _depth;
            uint loc = OpenNamedLocal(domVal, bodyExpr);
            uint bodyTy;
            try
            {
                bodyTy = Infer(bodyExpr, base.EnvPush(envId, loc), subId, checkMode: true);
            }
            finally
            {
                _depth = savedDepth;
            }

            if (!_a.UsesBVar0(bodyExpr) || !base.IsOpen(bodyTy))
                return base.MkForallConst(domVal, bodyTy);

            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return base.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
        else
        {
            if (!_a.UsesBVar0(bodyExpr))
            {
                uint bodyTy = Infer(bodyExpr, base.EnvPush(envId, ValueStore.DummyVal), subId, checkMode: false);
                return base.MkForallConst(domVal, bodyTy);
            }
            // The type of fun y : A => y names no y. WithWrittenType puts such a function in the place of a value.
            if (TypesNeedNotChain && _a.Kind(bodyExpr) == ExprKind.BVar) return base.MkForallConst(domVal, domVal);

            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return base.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
    }

    private uint InferForall(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        int count = 0;
        ExprId cur = expr;
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            count++;
            cur = _a.BindingBody(cur);
        }

        LevelId[]? rented = count <= 32 ? null : ArrayPool<LevelId>.Shared.Rent(count);
        Unsafe.SkipInit(out Inline32<LevelId> domLevelsFrame);
        Span<LevelId> domLevels = rented is null ? domLevelsFrame[..count] : rented.AsSpan(0, count);
        uint savedDepth = _depth;
        try
        {
            cur = expr;
            for (int i = 0; i < count; i++)
            {
                ExprId domExpr = _a.BindingDomain(cur);
#if DIESIS_V4
                uint domVal;
                if (checkMode)
                {
                    domVal = EvaluateDomain(domExpr, envId, subId, true);
                    domLevels[i] = _outLevel;
                }
                else
                {
                    domLevels[i] = EnsureSort(domExpr, envId, subId, checkMode: false);
                    domVal = Eval(domExpr, envId, subId);
                }
#else
                domLevels[i] = EnsureSort(domExpr, envId, subId, checkMode);
                uint domVal = Eval(domExpr, envId, subId);
#endif
                cur = _a.BindingBody(cur);
                uint loc = OpenNamedLocal(domVal, cur);
                envId = base.EnvPush(envId, loc);
            }

            LevelId bodyLevel = EnsureSort(cur, envId, subId, checkMode);
#if DIESIS_V5
            // For a long telescope, cache each suffix before constructing
            // its parent. Normalizing the final sort must not recurse down
            // the entire telescope we just traversed iteratively.
            if (rented is not null)
            {
                for (int i = count - 1; i >= 0; i--)
                    bodyLevel = _lv.Normalize(_lv.IMax(domLevels[i], bodyLevel), _levelStep);
                return MkSort(bodyLevel);
            }
#endif
            for (int i = count - 1; i >= 0; i--)
                bodyLevel = _lv.IMax(domLevels[i], bodyLevel);
            return MkSort(bodyLevel);
        }
        finally
        {
            _depth = savedDepth;
            if (rented is not null) ArrayPool<LevelId>.Shared.Return(rented);
        }
    }

    // Whether two types that both equal a third can fail to be found equal themselves. That takes a recursor from
    // a proof into data, which the rules up to 4.37 grant and those of 4.38 only outside a file (Env.LooksIntoProofs).
    // Where types chain, two proofs that come to one value have types that are found equal, and nothing need be asked.
    // Proof arguments go uncompared only where no recursor does so (TypeChecker.LeavesProofsUncompared).
    private bool TypesNeedNotChain
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => !LeanProfile.Renovated || (!_proofArgumentsMasked && _env.LooksIntoProofs);
    }

    // A variable that stands for a value has the type that is written for it, in a let and as the parameter of
    // a function. An environment holds the value alone, and that can have another type that is equal to the
    // written one. Where equality chains, either will do. Where it does not, the body is changed.
    // The slot gets the function (fun _ : Type => (fun y : A => y) v), and the body names it as a call with the
    // argument Prop. The call evaluates to v and has the type A. As A and v are values in the environment of that
    // function, the body stays small, and whatever is kept for it is kept for this type and this value.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private (ExprId Body, uint Value) WithWrittenType(uint type, uint value, ExprId body, bool check)
    {
        if (!_a.UsesBVar0(body) || (!check && !ReadsTypeOfVariable(body))) return (body, value);
        try
        {
            if (TypeOf(value) == type) return (body, value);
        }
        catch (TypeCheckException) { ResumeAfterFailure(); }

        _slotTermsMade = true;
        ExprId identity = _a.Lam(NameId.Anonymous, _a.BVar(2), _a.BVar(0));
        ExprId typed = _a.Lam(NameId.Anonymous, _a.Sort(_lv.Succ(LevelArena.Zero)), _a.App(identity, _a.BVar(1)));
        uint slot = Eval(typed, base.EnvPush(base.EnvPush(ValueStore.EmptyEnv, type), value), ValueStore.EmptySub);
        return (Subst.ReplaceVariable(_a, body, _a.App(_a.BVar(0), _a.Sort(LevelArena.Zero))), slot);
    }

    // Whether the type of a term is found by way of the type of its variable 0. To check a term reads the type of each
    // variable in it. To find the type of a checked one does so for the head of an application and never for an argument.
    // A walk that gets too long answers yes, which costs time and changes nothing.
    private bool ReadsTypeOfVariable(ExprId term)
    {
        uint variable = 0;
        for (int visits = 0; visits < 32; visits++)
        {
            ref readonly Node node = ref TermAt(term);
            if (node.Loose <= variable) return false;
            switch (node.Tag)
            {
                case ExprKind.BVar:
                    return node.A == variable;
                case ExprKind.App:
                    term = new ExprId(node.A);
                    break;
                case ExprKind.Proj:
                    term = new ExprId(node.C);
                    break;
                case ExprKind.Lam:
                    term = new ExprId(node.B);
                    variable++;
                    break;
                case ExprKind.LetE:
                    term = new ExprId(node.C);
                    variable++;
                    break;
                default:
                    return true;
            }
        }

        return true;
    }

    // The terms made above stay in the arena as long as it lasts, so that what a session keeps of them stays true.
    // A checker that moves to another arena starts a new session if there are any (RebindForNextRound).
    private bool _slotTermsMade;

    private uint InferLet(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        while (_a.Kind(expr) == ExprKind.LetE)
        {
            ExprId tyExpr = _a.LetType(expr);
            ExprId valExpr = _a.LetValue(expr);
            uint written = 0;
            if (checkMode)
            {
#if DIESIS_V4
                uint tyVal = EvaluateDomain(tyExpr, envId, subId, true);
#else
                EnsureSort(tyExpr, envId, subId, checkMode: true);
                uint tyVal = Eval(tyExpr, envId, subId);
#endif
#if DIESIS_V5
                // A body that reads the binding needs the value next. Keep
                // the one the application check materializes.
                ref readonly Node valNode = ref TermAt(valExpr);
                int child = 0;
                uint actualVal;
                if (valNode.Tag == ExprKind.BVar)
                    actualVal = TypeOf(base.EnvLookup(envId, valNode.A));
                else if (valNode.Tag == ExprKind.App && !TypesNeedNotChain && _a.UsesBVar0(_a.LetBody(expr)))
                {
                    if (valNode.Loose != 0)
                    {
                        Burn();
                        actualVal = VerifyClosure(valExpr, in valNode, envId, subId, out child, demand: true);
                    }
                    else if (subId == ValueStore.EmptySub)
                        actualVal = VerifyClosedApplication(valExpr, in valNode);
                    else actualVal = Infer(valExpr, envId, subId, checkMode: true);
                }
                else actualVal = Infer(valExpr, envId, subId, checkMode: true);
                if (actualVal != tyVal && !IsDefEq(actualVal, tyVal))
                    throw new TypeCheckException("A let binding's value does not match its declared type.");
                if (child != 0)
                {
                    envId = base.EnvPush(envId, ForceApplication(child, valExpr, envId, subId));
                    expr = _a.LetBody(expr);
                    continue;
                }
#else
                uint actualVal = _a.Kind(valExpr) == ExprKind.BVar
                    ? TypeOf(base.EnvLookup(envId, TermAt(valExpr).A))
                    : Infer(valExpr, envId, subId, checkMode: true);
                if (actualVal != tyVal && !IsDefEq(actualVal, tyVal))
                    throw new TypeCheckException("A let binding's value does not match its declared type.");
#endif
                written = tyVal;
            }
            ExprId bodyExpr = _a.LetBody(expr);
            uint valVal = ValueStore.DummyVal;
            if (_a.UsesBVar0(bodyExpr))
            {
                valVal = Eval(valExpr, envId, subId);
                if (TypesNeedNotChain)
                    (bodyExpr, valVal) = WithWrittenType(checkMode ? written : Eval(tyExpr, envId, subId), valVal, bodyExpr, checkMode);
            }
            envId = base.EnvPush(envId, valVal);
            expr = bodyExpr;
            ref readonly Node nextNode = ref TermAt(expr);
            if (nextNode.Tag == ExprKind.LetE && nextNode.Loose == 0 && subId == ValueStore.EmptySub
                && TryHitCheckedClosedLet(expr, checkMode, out uint cachedTy))
                return cachedTy;
        }

        return Infer(expr, envId, subId, checkMode);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryHitCheckedClosedLet(ExprId expr, bool checkMode, out uint typeVal)
    {
        ref readonly ValueStore.CheckedExprSlot hit = ref base.CheckedExprSlotAt(expr);
        if (hit.Epoch == base.CheckedExprEpoch && hit.ExprId == expr.Value
            && Sees(hit.MaxConstOrder)
            && (!checkMode || UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId)))
        {
            NoteRead(hit.MaxConstOrder);
            typeVal = hit.TypeVal;
            return true;
        }
        typeVal = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int FullArgIndex(ExprId head, int suffixIndex)
    {
        int prefix = 0;
        while (_a.Kind(head) == ExprKind.App)
        {
            prefix++;
            head = _a.AppFn(head);
        }
        return prefix + suffixIndex;
    }

#if DIESIS_V5
    // The declaration's own value is checked against its declared type with
    // this marker in place of a message, so a successful check formats nothing.
    private const string DeclaredValueMismatch = "\0declared value";

    private NameId _checkedName;

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private void ThrowMismatch(string? mismatchMessage, int argIndex)
        => throw new TypeCheckException(
            ReferenceEquals(mismatchMessage, DeclaredValueMismatch)
                ? $"The value of #{_checkedName.Value} does not have its declared type."
                : mismatchMessage ?? $"Argument {argIndex} has the wrong type.");
#else
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowMismatch(string? mismatchMessage, int argIndex)
        => throw new TypeCheckException(mismatchMessage ?? $"Argument {argIndex} has the wrong type.");
#endif

    private const string LetValueMismatch = "A let binding's value does not match its declared type.";

#if DIESIS_V5
    // While a declaration's value is checked, the body of a let whose variable
    // is a proof is checked with a local in place of that proof, as the body of
    // a function is. If b : E holds for every h : P, where E does not mention h,
    // then b[v/h] : E holds for a proof v of P, so accepting is sound. A body
    // that needs to compute with v can fail this way. CheckDeclaration then
    // checks the whole declaration again with every value in place.
    private bool _openLetProofs;
    private bool _openedLetProof;

    // A let in the place of an argument is checked against the domain, so its
    // body is too, and no type has to be found for the let first. The domain is
    // then the type of the argument.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckLetArgument(ExprId arg, uint envId, ref uint regs, int index, ref KeptWords kept)
    {
        TelescopeBinder binder = _teleBinders[kept.Start + index];
        ReadOnlySpan<uint> prior = MemoryMarshal.CreateReadOnlySpan(ref regs, index);
        uint expected = binder.Operand < (uint)index
            ? prior[index - 1 - (int)binder.Operand]
            : EvalBinderDomain(binder, prior, kept.Sub, ref kept.RevEpoch);
        CheckTermCore(arg, envId, ValueStore.EmptySub, expected, null, allowEagerReduce: false, argIndex: index);
        Unsafe.Add(ref regs, index) = ValueStore.DummyVal;
        return expected;
    }
#endif

    private void CheckTerm(
        ExprId term,
        uint envId,
        uint subId,
        uint expectedTypeVal,
        string? mismatchMessage,
        bool allowEagerReduce = false,
        int argIndex = -1)
    {
        if (_a.Kind(term) == ExprKind.Lam)
        {
            uint effSub = (_a.Flags(term) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            if (base.TryGetLamCheck(term, envId, effSub, expectedTypeVal, out ValueStore.LamCheckSlot lamHit)
                && Sees(lamHit.MaxConstOrder)
#if DIESIS_V5
                && (UParamSetIsSubset(lamHit.UParamSetId, _currentUParamSetId)
                    || (subId == ValueStore.EmptySub && LevelsDeclared(term))))
#else
                && UParamSetIsSubset(lamHit.UParamSetId, _currentUParamSetId))
#endif
            {
                NoteRead(lamHit.MaxConstOrder);
                return;
            }

            int outerMax = _subtreeMaxOrder;
            _subtreeMaxOrder = -1;
            bool outerAbsent = _absentRead;
            _absentRead = false;
            CheckTermCore(term, envId, subId, expectedTypeVal, mismatchMessage, allowEagerReduce, argIndex);

            int myMax = _subtreeMaxOrder;
            _subtreeMaxOrder = Math.Max(outerMax, myMax);
            bool hadAbsent = _absentRead;
            _absentRead = outerAbsent | hadAbsent;

            if (!hadAbsent)
            {
                uint upSet = (_a.Flags(term) & ExprTraits.HasLevelParam) != 0 && subId == ValueStore.EmptySub
                    ? _currentUParamSetId
                    : 0u;
                base.PutLamCheck(term, envId, effSub, expectedTypeVal, myMax, upSet);
            }
            return;
        }

        CheckTermCore(term, envId, subId, expectedTypeVal, mismatchMessage, allowEagerReduce, argIndex);
    }

    // A let in the place of a let's value is remembered like a function. A chain
    // of lets, each naming the one before it twice, would otherwise be checked
    // once for every path. A let that is an argument needs no entry of its own,
    // as the judgment of the application around it is kept.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckLetValue(ExprId term, uint envId, uint subId, uint expected)
    {
        if (_a.Kind(term) != ExprKind.LetE)
        {
            CheckTerm(term, envId, subId, expected, LetValueMismatch);
            return;
        }

        uint sub = (_a.Flags(term) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
        uint key = TrimEnv(envId, term);
        if (base.TryGetLamCheck(term, key, sub, expected, out ValueStore.LamCheckSlot hit)
            && Sees(hit.MaxConstOrder)
            && UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId))
        {
            NoteRead(hit.MaxConstOrder);
            return;
        }

        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        CheckTermCore(term, envId, subId, expected, LetValueMismatch, allowEagerReduce: false, argIndex: -1);

        int ownMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, ownMax);
        if (!_absentRead)
            base.PutLamCheck(term, key, sub, expected, ownMax,
                (_a.Flags(term) & ExprTraits.HasLevelParam) != 0 && subId == ValueStore.EmptySub ? _currentUParamSetId : 0u);
        _absentRead |= outerAbsent;
    }

    private void CheckTermCore(
        ExprId term,
        uint envId,
        uint subId,
        uint expectedTypeVal,
        string? mismatchMessage,
        bool allowEagerReduce,
        int argIndex)
    {
        uint savedDepth = _depth;
#if DIESIS_V5
        bool hasPi = false;
        ExprId piExpr = default;
        uint piEnv = 0;
        uint piSub = 0;
#endif
        try
        {
            while (true)
            {
                ref readonly Node tn = ref TermAt(term);
                ExprKind k = tn.Tag;
                if (k == ExprKind.BVar)
                {
#if DIESIS_V5
                    if (hasPi) { expectedTypeVal = Eval(piExpr, piEnv, piSub); hasPi = false; }
#endif
                    uint actualBVar = TypeOf(base.EnvLookup(envId, tn.A));
                    if (actualBVar != expectedTypeVal && !IsDefEq(actualBVar, expectedTypeVal))
                        ThrowMismatch(mismatchMessage, argIndex);
                    return;
                }

                if (k == ExprKind.LetE)
                {
                    Burn();
                    ExprId tyExpr = new ExprId(tn.A);
                    ExprId valExpr = new ExprId(tn.B);
#if DIESIS_V5
                    uint tyVal = EvaluateDomain(tyExpr, envId, subId, true);
                    LevelId tyLevel = _outLevel;
                    ExprId letBody = new ExprId(tn.C);
                    if (!_a.UsesBVar0(letBody))
                    {
                        CheckLetValue(valExpr, envId, subId, tyVal);
                        envId = base.EnvPush(envId, ValueStore.DummyVal);
                        term = letBody;
                        continue;
                    }
                    if (_openLetProofs && tyLevel == LevelArena.Zero)
                    {
                        // The body almost never depends on which proof this is.
                        CheckLetValue(valExpr, envId, subId, tyVal);
                        _openedLetProof = true;
                        envId = base.EnvPush(envId, OpenLocal(tyVal));
                        term = letBody;
                        continue;
                    }
                    ref readonly Node vn = ref TermAt(valExpr);
                    if (vn.Tag == ExprKind.App && vn.Loose != 0 && !TypesNeedNotChain)
                    {
                        // Keep the value the application check materializes.
                        Burn();
                        uint actualLet = VerifyClosure(valExpr, in vn, envId, subId, out int child, demand: true);
                        if (actualLet != tyVal && !IsDefEq(actualLet, tyVal))
                            throw new TypeCheckException(LetValueMismatch);
                        envId = base.EnvPush(envId, ForceApplication(child, valExpr, envId, subId));
                        term = letBody;
                        continue;
                    }
#elif DIESIS_V4
                    uint tyVal = EvaluateDomain(tyExpr, envId, subId, true);
#else
                    EnsureSort(tyExpr, envId, subId, checkMode: true);
                    uint tyVal = Eval(tyExpr, envId, subId);
#endif
                    CheckLetValue(valExpr, envId, subId, tyVal);
                    uint valVal = Eval(valExpr, envId, subId);
                    term = new ExprId(tn.C);
                    if (TypesNeedNotChain) (term, valVal) = WithWrittenType(tyVal, valVal, term, check: true);
                    envId = base.EnvPush(envId, valVal);
                    continue;
                }

                if (k == ExprKind.Lam)
                {
                    Burn();
#if DIESIS_V5
                    if (hasPi)
                    {
                        ref readonly Node pn = ref TermAt(piExpr);
                        if (pn.Tag == ExprKind.ForallE)
                        {
                            ExprId domExpr = new ExprId(tn.A);
                            ExprId piDomExpr = new ExprId(pn.A);
                            uint domVal = EvaluateDomain(domExpr, envId, subId, true);
                            if (!(domExpr == piDomExpr
                                && (subId == piSub || (TermAt(domExpr).Flags & ExprTraits.HasLevelParam) == 0)
                                && (TermAt(domExpr).Loose == 0 || envId == piEnv || EnvsAgreeOnExprSupport(domExpr, envId, piEnv))))
                            {
                                uint expDom = Eval(piDomExpr, piEnv, piSub);
                                if (domVal != expDom && !IsDefEq(domVal, expDom))
                                    ThrowMismatch(mismatchMessage, argIndex);
                            }

                            piExpr = new ExprId(pn.B);
                            term = new ExprId(tn.B);
                            uint loc = OpenNamedLocal(domVal, term, piExpr);
                            uint nextEnv = base.EnvPush(envId, loc);
                            piEnv = piEnv == envId ? nextEnv : base.EnvPush(piEnv, loc);
                            envId = nextEnv;
                            allowEagerReduce = false;
                            continue;
                        }
                        expectedTypeVal = Eval(piExpr, piEnv, piSub);
                        hasPi = false;
                    }

#if DIESIS_V5
                    if (tn.Loose == 0 && subId == ValueStore.EmptySub
#else
                    if ((tn.Loose == 0 || base.MayHaveCheckedOpen(term))
#endif
                        && TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
                    {
                        if (cachedLamType != expectedTypeVal && !IsDefEq(cachedLamType, expectedTypeVal))
                            ThrowMismatch(mismatchMessage, argIndex);
                        return;
                    }

                    uint expW = IsForallKind(base.ValueAt(expectedTypeVal).Kind)
                        ? expectedTypeVal
                        : Whnf(expectedTypeVal);
                    ref readonly ValNode expNode = ref base.ValueAt(expW);
                    ValKind expKind = expNode.Kind;
                    if (IsForallKind(expKind))
                    {
                        bool isConst = expKind == ValKind.ForallConst;
                        uint expDom = isConst ? expNode.A : base.BinderWord(expW);
                        uint nextExp = isConst ? expNode.B : 0;
                        ExprId domExpr = new ExprId(tn.A);
                        uint domVal = EvaluateDomain(domExpr, envId, subId, true);
                        if (domVal != expDom && !IsDefEq(domVal, expDom))
                            ThrowMismatch(mismatchMessage, argIndex);

                        // A type that names no variable leaves only the body to do so.
                        uint loc = isConst ? OpenNamedLocal(domVal, new ExprId(tn.B)) : OpenLocal(domVal);
                        uint nextEnv = base.EnvPush(envId, loc);
                        if (isConst)
                        {
                            expectedTypeVal = nextExp;
                        }
                        else if (expKind == ValKind.Forall)
                        {
                            ref readonly ValNode curExp = ref base.ValueAt(expW);
                            hasPi = true;
                            piExpr = new ExprId(curExp.A);
                            piEnv = curExp.B == envId ? nextEnv : base.EnvPush(curExp.B, loc);
                            piSub = curExp.C;
                        }
                        else
                        {
                            expectedTypeVal = InstForall(expW, loc);
                        }
                        envId = nextEnv;
                        term = new ExprId(tn.B);
                        allowEagerReduce = false;
                        continue;
                    }
#else
                    if (TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
                    {
                        if (cachedLamType != expectedTypeVal && !IsDefEq(cachedLamType, expectedTypeVal))
                            ThrowMismatch(mismatchMessage, argIndex);
                        return;
                    }

                    uint expW = Whnf(expectedTypeVal);
                    if (IsForallKind(base.ValueAt(expW).Kind))
                    {
                        ExprId domExpr = new ExprId(tn.A);
#if DIESIS_V4
                        uint domVal = EvaluateDomain(domExpr, envId, subId, true);
#else
                        EnsureSort(domExpr, envId, subId, checkMode: true);
                        uint domVal = Eval(domExpr, envId, subId);
#endif
                        uint expDom = ForallDomain(expW);
                        if (domVal != expDom && !IsDefEq(domVal, expDom))
                            ThrowMismatch(mismatchMessage, argIndex);

                        uint loc = OpenLocal(domVal);
                        expectedTypeVal = InstForall(expW, loc);
                        envId = base.EnvPush(envId, loc);
                        term = new ExprId(tn.B);
                        allowEagerReduce = false;
                        continue;
                    }
#endif
                }

#if DIESIS_V5
                if (hasPi) { expectedTypeVal = Eval(piExpr, piEnv, piSub); hasPi = false; }
#endif
#if DIESIS_V5
                uint actualVal = CheckBody(term, in tn, envId, subId);
#else
                uint actualVal = Infer(term, envId, subId, checkMode: true);
#endif
                if (actualVal == expectedTypeVal) return;

                bool setEager = allowEagerReduce && IsEagerReduceApp(term);
                bool equal;
                if (setEager && !_eagerReduce)
                {
                    _eagerReduce = true;
                    try { equal = IsDefEq(actualVal, expectedTypeVal); }
                    finally { _eagerReduce = false; }
                }
                else
                {
                    equal = IsDefEq(actualVal, expectedTypeVal);
                }

                if (!equal)
                    ThrowMismatch(mismatchMessage, argIndex);
                return;
            }
        }
        finally
        {
            _depth = savedDepth;
        }
    }

#if DIESIS_V5
    // Wrappers such as outParam, semiOutParam, optParam and autoParam are
    // definitions that return one of their arguments. An application of one
    // unfolds to that argument by delta and beta, so a type equal to the
    // argument is equal to the application. Only the structural test of the
    // argument is added here. Any other outcome still reaches conversion.
    private struct WrapperSlot
    {
        public uint Epoch;
        public int NameRaw;
        public ConstantInfo? Definition;
        public int Arity;   // Number of leading binders, or zero when the constant is no wrapper
        public int Pick;    // Position of the returned argument, counted from the first
    }

    private const int WrapperCacheMask = 1023;
    private readonly WrapperSlot[] _wrapperSlots = new WrapperSlot[WrapperCacheMask + 1];

    private int WrapperShape(ConstantInfo info, out int pick)
    {
        pick = 0;
        if (info.Kind != ConstantKind.Definition || info.Value is not { } value) return 0;
        int binders = 0;
        ExprId body = value;
        while (_a.Kind(body) == ExprKind.Lam)
        {
            body = _a.BindingBody(body);
            binders++;
        }
        ref readonly Node node = ref TermAt(body);
        if (binders == 0 || node.Tag != ExprKind.BVar || node.A >= (uint)binders) return 0;
        pick = binders - 1 - (int)node.A;
        return binders;
    }

    // Keep conversion and its exception handler off the binder loop's stack.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ConvertArgument(uint actual, uint expected, ExprId expression, int index)
    {
        if (actual != expected && !base.HasDefEqPos(actual, expected)) ConvertOtherArgument(actual, expected, expression, index);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ConvertOtherArgument(uint actual, uint expected, ExprId expression, int index)
    {
        bool equal;
        if (!_eagerReduce && IsEagerReduceApp(expression))
        {
            _eagerReduce = true;
            try { equal = IsDefEq(actual, expected); }
            finally { _eagerReduce = false; }
        }
        else equal = IsDefEq(actual, expected);
        if (!equal) ThrowArgumentType(index);
    }
#endif

    [MethodImpl(NativeCode.Inline)]
    private bool IsEagerReduceApp(ExprId term)
    {
        NameId eager = _owner.EagerReduce;
        if (eager.IsAnonymous) return false;
        // An application records the head of its spine. Almost no argument
        // is headed by this constant, so read that node before the arity.
        ref readonly Node node = ref TermAt(term);
        if (node.Tag != ExprKind.App) return false;
        ref readonly Node head = ref TermAt(new ExprId(node.C));
        if (head.Tag != ExprKind.Const || new NameId((int)head.A) != eager) return false;
        ref readonly Node fn = ref TermAt(new ExprId(node.A));
        return fn.Tag == ExprKind.App && fn.A == node.C;
    }

#if DIESIS_V4
    // A domain needs a sort judgment and its value. Keep the handle returned
    // by verification across reduction, even if the graph moves in between.
    private uint EvaluateDomain(ExprId expr, uint env, uint sub, bool check)
    {
        ref readonly Node node = ref TermAt(expr);
#if DIESIS_V5
        if (node.Tag == ExprKind.BVar)
        {
            CountStep();
            uint val = base.EnvLookup(env, node.A);
            if (check)
            {
                uint ty = TypeOf(val);
                ref readonly ValNode tn = ref base.ValueAt(ty);
                _outLevel = tn.Kind == ValKind.Sort ? new LevelId((int)tn.A) : EnsureSortVal(val);
            }
            else _outLevel = default;
            return val;
        }
        if (node.Tag == ExprKind.Sort)
        {
            CountStep();
            LevelId l = new((int)node.A);
            if (check && sub == ValueStore.EmptySub) CheckLevelDeclared(l);
            LevelId ev = EvalLevel(l, sub);
            _outLevel = check ? _lv.Succ(ev) : default;
            return ev == LevelArena.Zero ? PropVal() : MkSort(ev);
        }
#endif
        if (check && node.Tag == ExprKind.App && node.Loose != 0)
        {
#if DIESIS_V5
            BurnOnly();
            uint type = sub == ValueStore.EmptySub
                ? VerifyOpenAppDemandOut(expr, in node, env)
                : VerifyClosureOut(expr, in node, env, sub, demand: true);
            uint available = _outVal;
            LevelId lvl;
            uint val;
            if (available != ValueStore.DummyVal)
            {
                lvl = SortLevel(type);
                CountStep();
                val = available;
            }
            else
            {
                // Before the sort, whose reduction can check something else.
                int child = _outClosure;
                lvl = SortLevel(type);
                val = ForceApplication(child, expr, env, sub);
            }
            _outLevel = lvl;
            return val;
#else
            Burn();
            uint type = VerifyClosure(expr, in node, env, sub, out int child, demand: true);
            uint sort = Whnf(type);
            if (base.ValueAt(sort).Kind != ValKind.Sort)
                throw new TypeCheckException("Expected a type.");
            LevelId lvl = new LevelId((int)base.ValueAt(sort).A);
            uint val = ForceApplication(child, expr, env, sub);
            _outLevel = lvl;
            return val;
#endif
        }
#if DIESIS_V5
        if (check && node.Tag == ExprKind.App && sub == ValueStore.EmptySub)
        {
            uint type = VerifyClosedApplication(expr, in node);
            LevelId lvl = SortLevel(type);
            uint val = Eval(expr, env, sub);
            _outLevel = lvl;
            return val;
        }
#endif
        LevelId resLvl = check ? EnsureSort(expr, env, sub, checkMode: true) : default;
        uint resVal = Eval(expr, env, sub);
        _outLevel = resLvl;
        return resVal;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ForceApplication(int child, ExprId expr, uint env, uint sub)
    {
        CountStep();
        uint forced = base.ClosureAt(child).Value;
#if DIESIS_V5
        return forced == 0 ? EvalApp(expr, in TermAt(expr), env, sub, child) : forced;
#else
        return forced == 0 ? EvalCompound(expr, in TermAt(expr), env, sub, child) : forced;
#endif
    }
#endif

#if DIESIS_V5
    // The level of a type that is a sort, or reduces to one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LevelId SortLevel(uint type)
    {
        ref readonly ValNode node = ref base.ValueAt(type);
        return node.Kind == ValKind.Sort ? new LevelId((int)node.A) : ReducedSortLevel(type);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private LevelId ReducedSortLevel(uint type)
    {
        // Reduction can move the table, so the node is read afterwards.
        uint sort = Whnf(type);
        ref readonly ValNode node = ref base.ValueAt(sort);
        if (node.Kind != ValKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return new LevelId((int)node.A);
    }
#endif

    private LevelId EnsureSort(ExprId expr, uint envId, uint subId, bool checkMode)
    {
#if DIESIS_V5
        return SortLevel(Infer(expr, envId, subId, checkMode));
#else
        uint ty = Whnf(Infer(expr, envId, subId, checkMode));
        ref readonly ValNode n = ref base.ValueAt(ty);
        if (n.Kind != ValKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return new LevelId((int)n.A);
#endif
    }

    // ---- value-level TypeOf & projection typing --------------------------

#if DIESIS_V5
    // Nearly every request reads the memo. Keep that read in the caller.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint TypeOf(uint val)
    {
        uint cached = base.MemoAt(val).Type;
        return cached != 0 ? cached : TypeOfUnknown(val);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private nuint TypeOf(nuint val)
    {
        nuint cached = base.MemoAt(val).Type;
        return cached != 0 ? cached : TypeOfUnknown((uint)val);
    }

    private uint TypeOfUnknown(uint val)
    {
#else
    private uint TypeOf(uint val)
    {
        uint cached = base.MemoAt(val).Type;
        if (cached != 0) return cached;

#endif
        uint res = TypeOfCore(val);
        if (!_absentRead) base.MemoAt(val).Type = res;
        return res;
    }

    private uint TypeOfCore(uint val)
    {
        Burn();
        ref readonly ValNode n = ref base.ValueAt(val);
        switch (n.Kind)
        {
            case ValKind.NeuLocal:
                if (n.B == ValueStore.DummyVal)
                {
                    if (_externalFVarByLocalId.TryGetValue(n.A, out uint fvarId))
#if DIESIS_V5
                        ThrowNotInContext(fvarId);
#else
                        throw new TypeCheckException($"Free variable {fvarId} is not in the local context.");
#endif
                    if (_looseBVarByLocalId.TryGetValue(n.A, out uint looseIdx))
#if DIESIS_V5
                        LooseArgument(looseIdx);
#else
                        throw new TypeCheckException($"Loose bound variable #{looseIdx} reached inference; the term is not closed.");
#endif
                }
                return n.B;

            case ValKind.Sort:
                return MkSort(_lv.Succ(new LevelId((int)n.A)));

            case ValKind.LitNatSmall:
                if (_natName.IsNone || FindConstant(_natName) is null)
                    throw new TypeCheckException("A numeral has a type only once Nat has been admitted as the built-in.");
                return NatConstVal();

            case ValKind.LitRef:
            {
                LiteralValue lit = base.RefLiterals[(int)n.A];
                if (lit.Kind == LiteralKind.Nat)
                {
                    if (_natName.IsNone || FindConstant(_natName) is null)
                        throw new TypeCheckException("A numeral has a type only once Nat has been admitted as the built-in.");
                    return NatConstVal();
                }
                if (_stringName.IsNone || FindConstant(_stringName) is null)
                    throw new TypeCheckException(
                        "A string literal has a type only once Nat, Char.ofNat and String.ofList have been admitted as the built-ins.");
                return StringConstVal();
            }

            case ValKind.NeuConst:
            {
                ConstantInfo info = RequireConstant(new NameId((int)n.A));
                if (base.LevelListLen[n.B] != info.LevelParams.Length)
#if DIESIS_V5
                    ThrowUniverseArity(info, base.LevelListLen[n.B]);
#else
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {base.LevelListLen[n.B]}.");
#endif
                return GetConstType(info, n.B);
            }

            case ValKind.Lam:
            {
                ExprId lamExpr = new ExprId(n.A);
                uint lamEnv = n.B;
                uint lamSub = n.C;
                uint domVal = ForceLamDomain(val);
                ExprId bodyExpr = _a.BindingBody(lamExpr);
                if (!_a.UsesBVar0(bodyExpr))
                {
                    uint cod = Infer(bodyExpr, base.EnvPush(lamEnv, ValueStore.DummyVal), lamSub, checkMode: false);
                    return base.MkForallConst(domVal, cod);
                }

                uint bodyEnv = TrimEnvForBinderBody(lamEnv, bodyExpr);
                uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? lamSub : ValueStore.EmptySub;
                return base.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
            }

            case ValKind.ForallConst:
            {
                uint dom = n.A;
                uint cod = n.B;
                LevelId d = EnsureSortVal(dom);
                LevelId c = EnsureSortVal(cod);
                return MkSort(_lv.IMax(d, c));
            }

            case ValKind.Forall:
            case ValKind.ForallLam:
            {
                uint domVal = base.BinderWord(val);
                LevelId d = EnsureSortVal(domVal);
                uint loc = OpenLocal(domVal);
                LevelId c;
                try
                {
                    c = EnsureSortVal(InstForall(val, loc));
                }
                finally
                {
                    _depth--;
                }
                return MkSort(_lv.IMax(d, c));
            }

            case ValKind.NeuApp:
            {
                int spineStart = (int)n.B;
                int spineLen = (int)n.C;
                int consumed = 0;
                uint headType;
#if DIESIS_V3
                if (base.ValueAt(n.A).Kind == ValKind.NeuConst)
                    headType = ConstantSpineType(n.A, base.SpinePool.AsSpan(spineStart, spineLen), out consumed);
                else
#endif
                    headType = TypeOf(n.A);
                for (int i = consumed; i < spineLen; i++)
                {
                    headType = Whnf(headType);
                    if (!IsForallKind(base.ValueAt(headType).Kind))
#if DIESIS_V5
                        ThrowNotFunction(i);
#else
                        throw new TypeCheckException($"Applied a term of non-function type at argument {i}.");
#endif
                    headType = InstForall(headType, base.SpinePool[spineStart + i]);
                }
                return headType;
            }

            case ValKind.NeuProj:
            {
                NameId structName = new NameId((int)n.A);
                uint fieldIdx = n.B;
                uint target = n.C;
                uint targetType = Whnf(TypeOf(target));
                return ProjType(structName, fieldIdx, target, targetType);
            }

            default:
#if DIESIS_V5
                ThrowCannotInferValue(n.Kind);
                return default;
#else
                throw new TypeCheckException($"Cannot infer the type of value kind {n.Kind}.");
#endif
        }
    }

#if DIESIS_V3
    // TypeOf runs on values. Argument verification stays in InferApp. For
    // an explicit telescope, substitution into the result needs no domains.
    // The spine is already in EvalRev order (last argument is variable zero).
    private uint ConstantSpineType(uint head, ReadOnlySpan<uint> args, out int consumed)
    {
        ref readonly ValNode node = ref base.ValueAt(head);
        ConstantInfo info = RequireConstant(new NameId((int)node.A));
        uint levels = node.B;
        consumed = 0;
        if (base.LevelListLen[levels] != info.LevelParams.Length)
            return TypeOf(head);

        ExprId tail = info.Type;
#if DIESIS_V5
        if (_a.Kind(tail) == ExprKind.ForallE)
        {
            int teleIndex = GetOrCompileTelescope(tail);
            ref readonly TelescopeHeader tele = ref HeaderAt(teleIndex);
            int arity = tele.Arity;
            if (args.Length >= arity && tele.RetTag != (byte)ExprKind.ForallE)
            {
                consumed = arity;
                CountSteps(arity);
                uint teleSub = (_a.Flags(tele.RetExpr) & ExprTraits.HasLevelParam) != 0
                    ? base.InternSubForConst(info.Name, info.LevelParams, levels)
                    : ValueStore.EmptySub;
                return EvalTelescopeReturn(teleIndex, args[..arity], teleSub, revEpoch: 0);
            }
        }
#endif
        while (consumed < args.Length && _a.Kind(tail) == ExprKind.ForallE)
        {
            CountTraverse();
            tail = _a.BindingBody(tail);
            consumed++;
        }
        if (consumed == 0) return TypeOf(head);

        uint sub = (_a.Flags(tail) & ExprTraits.HasLevelParam) != 0
            ? base.InternSubForConst(info.Name, info.LevelParams, levels)
            : ValueStore.EmptySub;
        return EvalRev(tail, args[..consumed], sub, NextRevEpoch());
    }
#endif

    private LevelId EnsureSortVal(uint typeVal)
    {
#if DIESIS_V5
        return SortLevel(TypeOf(typeVal));
#else
        uint s = Whnf(TypeOf(typeVal));
        ref readonly ValNode n = ref base.ValueAt(s);
        if (n.Kind != ValKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return new LevelId((int)n.A);
#endif
    }

#if DIESIS_V5
    // A type's propositional status is fixed for the session. Keep only a
    // complete answer, never one that read an absent constant or followed a
    // failed inference. An exception passes through without a record.
    private bool IsPropVal(uint typeVal)
    {
        if (base.TryGetTypeFact(typeVal, ValueStore.PropFact, out bool known)) return known;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        bool result, complete;
        try
        {
            result = IsPropValCore(typeVal, out complete);
        }
        finally
        {
            bool hadAbsent = _absentRead;
            _absentRead = outerAbsent | hadAbsent;
            outerAbsent = hadAbsent;
        }
        if (complete && !outerAbsent) base.PutTypeFact(typeVal, ValueStore.PropFact, result);
        return result;
    }

    private bool IsPropValCore(uint typeVal, out bool complete)
    {
        complete = false;
#else
    private bool IsPropVal(uint typeVal)
    {
#endif
        try
        {
            uint cur = typeVal;
            uint savedDepth = _depth;
            try
            {
                while (true)
                {
                    ref readonly ValNode n = ref base.ValueAt(cur);
                    if (n.Kind == ValKind.ForallConst)
                    {
                        cur = n.B;
                        continue;
                    }
                    if (n.Kind is ValKind.Forall or ValKind.ForallLam)
                    {
                        uint loc = OpenLocal(base.BinderWord(cur));
                        cur = InstForall(cur, loc);
                        continue;
                    }
                    break;
                }

                uint s = Whnf(TypeOf(cur));
                ref readonly ValNode sn = ref base.ValueAt(s);
#if DIESIS_V5
                // Max drops zero operands, IMax(_, Zero) constructs Zero and
                // every other level can be positive with all parameters positive.
                // The sort therefore denotes Prop exactly when its level id is zero.
                complete = true;
                return sn.Kind == ValKind.Sort && sn.A == 0;
#else
                return sn.Kind == ValKind.Sort && _lv.IsZero(_lv.Normalize(new LevelId((int)sn.A), _levelStep));
#endif
            }
            finally
            {
                _depth = savedDepth;
            }
        }
        catch (TypeCheckException)
        {
            ResumeAfterFailure();
            return false;
        }
    }

    private uint InferProj(NameId structName, uint fieldIdx, ExprId targetExpr, uint envId, uint subId, bool checkMode)
    {
        RequireConstant(structName);
        uint targetType = Whnf(Infer(targetExpr, envId, subId, checkMode));
        uint targetVal = Eval(targetExpr, envId, subId);
        return ProjType(structName, fieldIdx, targetVal, targetType);
    }

    private uint ProjType(NameId structName, uint fieldIdx, uint targetVal, uint targetType)
    {
        RequireConstant(structName);
        ref readonly ValNode tn = ref base.ValueAt(targetType);
        uint head;
        int spineStart = 0;
        int spineLen = 0;
        if (tn.Kind == ValKind.NeuConst)
        {
            head = targetType;
        }
        else if (tn.Kind == ValKind.NeuApp)
        {
            head = tn.A;
            spineStart = (int)tn.B;
            spineLen = (int)tn.C;
        }
        else
        {
#if DIESIS_V5
            ThrowProjectionTarget(structName);
            return 0;
#else
            throw new TypeCheckException($"projection expects a value of the structure it names (#{structName.Value})");
#endif
        }

        ref readonly ValNode hn = ref base.ValueAt(head);
        if (hn.Kind != ValKind.NeuConst || new NameId((int)hn.A) != structName)
#if DIESIS_V5
            ThrowProjectionTarget(structName);
#else
            throw new TypeCheckException($"projection expects a value of the structure it names (#{structName.Value})");
#endif

        if (!TryVisibleStructureConstructor(structName, out NameId ctorName))
#if DIESIS_V5
            ThrowNotStructure(structName);
#else
            throw new TypeCheckException($"#{structName.Value} is not a single-constructor type and has no projections");
#endif

        ConstantInfo ctor = RequireConstant(ctorName);
#if DIESIS_V5
        ConstructorMeta? found = FindVisibleConstructor(ctorName);
        if (found is null) ThrowNotStructure(structName);
        ConstructorMeta meta = found;
#else
        ConstructorMeta meta = FindVisibleConstructor(ctorName)
            ?? throw new TypeCheckException($"#{structName.Value} is not a single-constructor type and has no projections");
#endif

        if (spineLen < (int)meta.NumParams)
            throw new TypeCheckException("the structure type is not fully applied to its parameters");

        uint structLevels = hn.B;
        if (base.LevelListLen[structLevels] != ctor.LevelParams.Length)
            throw new TypeCheckException("structure universe argument count mismatch");

#if DIESIS_V5
        bool structIsProp = EnsureSortVal(targetType) == LevelArena.Zero;
#else
        bool structIsProp = _lv.IsZero(_lv.Normalize(EnsureSortVal(targetType), _levelStep));
#endif
        if (!structIsProp)
        {
            ExprId fieldBinder = ctor.Type;
            uint pEnv = ValueStore.EmptyEnv;
            for (int i = 0; i < meta.NumParams; i++)
            {
                if (_a.Kind(fieldBinder) != ExprKind.ForallE)
                    throw new TypeCheckException("the constructor has fewer parameters than declared");
                pEnv = base.EnvPush(pEnv, base.SpinePool[spineStart + i]);
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            for (uint j = 0; j < fieldIdx; j++)
            {
                if (_a.Kind(fieldBinder) != ExprKind.ForallE)
#if DIESIS_V5
                    ThrowNoField(fieldIdx);
#else
                    throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif
                pEnv = base.EnvPush(pEnv, base.MkProj(structName, j, targetVal));
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            if (_a.Kind(fieldBinder) != ExprKind.ForallE)
#if DIESIS_V5
                ThrowNoField(fieldIdx);
#else
                throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

            uint ctorSub = base.InternSub(ctor.LevelParams, structLevels);
            return Eval(_a.BindingDomain(fieldBinder), pEnv, ctorSub);
        }

        uint ctorType = GetConstType(ctor, structLevels);
        for (int i = 0; i < meta.NumParams; i++)
        {
            uint w = Whnf(ctorType);
            if (!IsForallKind(base.ValueAt(w).Kind))
                throw new TypeCheckException("the constructor has fewer parameters than declared");
            ctorType = InstForall(w, base.SpinePool[spineStart + i]);
        }

        for (uint j = 0; j < fieldIdx; j++)
        {
            uint w = Whnf(ctorType);
            if (!IsForallKind(base.ValueAt(w).Kind))
#if DIESIS_V5
                ThrowNoField(fieldIdx);
#else
                throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

            if (ForallUsesArg(w))
            {
#if DIESIS_V5
                if (EnsureSortVal(ForallDomain(w)) != LevelArena.Zero)
#else
                if (!_lv.IsZero(_lv.Normalize(EnsureSortVal(ForallDomain(w)), _levelStep)))
#endif
#if DIESIS_V5
                    ThrowFieldDependsOnData(fieldIdx, j);
#else
                    throw new TypeCheckException(
                        $"field {fieldIdx} of a proposition depends on field {j}, which is not a proof");
#endif
                ctorType = InstForall(w, base.MkProj(structName, j, targetVal));
            }
            else
            {
                ctorType = InstForall(w, ValueStore.DummyVal);
            }
        }

        uint fieldPi = Whnf(ctorType);
        if (!IsForallKind(base.ValueAt(fieldPi).Kind))
#if DIESIS_V5
            ThrowNoField(fieldIdx);
#else
            throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

        uint fieldType = ForallDomain(fieldPi);
#if DIESIS_V5
        if (EnsureSortVal(fieldType) != LevelArena.Zero)
#else
        if (!_lv.IsZero(_lv.Normalize(EnsureSortVal(fieldType), _levelStep)))
#endif
#if DIESIS_V5
            ThrowFieldNotProof(fieldIdx);
#else
            throw new TypeCheckException(
                $"field {fieldIdx} of a proposition is not a proof and cannot be projected");
#endif

        return fieldType;
    }

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowProjectionTarget(NameId structName)
        => throw new TypeCheckException($"projection expects a value of the structure it names (#{structName.Value})");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotStructure(NameId structName)
        => throw new TypeCheckException($"#{structName.Value} is not a single-constructor type and has no projections");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNoField(uint fieldIdx)
        => throw new TypeCheckException($"the structure has no field {fieldIdx}");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowFieldDependsOnData(uint fieldIdx, uint j)
        => throw new TypeCheckException($"field {fieldIdx} of a proposition depends on field {j}, which is not a proof");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowFieldNotProof(uint fieldIdx)
        => throw new TypeCheckException($"field {fieldIdx} of a proposition is not a proof and cannot be projected");
#endif
}
