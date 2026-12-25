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
        internal int Start, Order, Len;
        internal uint Epoch, Env, Sub, Parameters;
        internal Words Args, Values;
    }
    private readonly GroupFact[] _facts = LargePages.NewArray<GroupFact>(16384);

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
        ref readonly GroupFact fact = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_facts), index);
        if (fact.Epoch != _prefixEpoch || fact.Epoch == 0 || fact.Env != env || fact.Sub != sub
            || fact.Parameters != _currentUParamSetId || fact.Order >= _visibleBelow) return 0;
        int checkLim = limit < fact.Len ? limit : fact.Len;
        ref uint regBase = ref MemoryMarshal.GetReference(regs);
        ref uint factArgs = ref Unsafe.As<Words, uint>(ref Unsafe.AsRef(in fact.Args));
        ref uint factVals = ref Unsafe.As<Words, uint>(ref Unsafe.AsRef(in fact.Values));
        ref TelescopeBinder binders = ref MemoryMarshal.GetArrayDataReference(_teleBinders);
        int i = 0;
        while (i < checkLim && Unsafe.Add(ref regBase, i) == Unsafe.Add(ref factArgs, i))
        {
            TelescopeBinder binder = Unsafe.Add(ref binders, start + i);
            if (start != fact.Start && binder.Domain != Unsafe.Add(ref binders, fact.Start + i).Domain) break;
            uint value = ValueStore.DummyVal;
            if (demand || binder.NeedsValue)
            {
                value = Unsafe.Add(ref factVals, i);
                if (value == ValueStore.DummyVal) break;
                CountStep();
            }
            Unsafe.Add(ref regBase, i++) = value;
        }
        if (i > 0 && fact.Order > _subtreeMaxOrder) _subtreeMaxOrder = fact.Order;
        return i;
    }

    private void PublishPrefix(int index, int start, int len, in Words original, ReadOnlySpan<uint> regs, uint env, uint sub)
    {
        ref GroupFact fact = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_facts), index);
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
        ref readonly Node node = ref _a[expr];
        ExprKind tag = node.Tag;
        if (tag is ExprKind.BVar or ExprKind.Sort or ExprKind.Lit or ExprKind.FVar)
            return InferCore(expr, envId, subId, checkMode);

        Burn();
        if (node.LooseBVars == 0 && subId == ValueStore.EmptySub)
        {
            if (checkMode)
            {
#if DIESIS_V5
                return CheckClosed<VerifyMode>(expr, in node);
#else
                ref readonly ValueStore.CheckedExprSlot cached = ref _store.CheckedExprSlotAt(expr);
                if (cached.Epoch == _store.CheckedExprEpoch && cached.ExprId == expr.Value
                    && cached.MaxConstOrder < _visibleBelow
                    && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
                {
                    if (cached.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = cached.MaxConstOrder;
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
                    _store.PutCheckedExpr(expr, result, myMax, upSet);
                }
                return result;
#endif
            }
            else
            {
                ref readonly ValueStore.CheckedExprSlot checkedHit = ref _store.CheckedExprSlotAt(expr);
                if (checkedHit.Epoch == _store.CheckedExprEpoch && checkedHit.ExprId == expr.Value
                    && checkedHit.MaxConstOrder < _visibleBelow)
                {
                    if (checkedHit.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = checkedHit.MaxConstOrder;
                    return checkedHit.TypeVal;
                }
                if (_store.TryGetInferOnly(expr, _visibleBelow, out uint cached))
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
                    _store.PutInferOnly(expr, result, myMax);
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
                    return VerifyOpenAppNoDemand<AnySyntax>(expr, in node, envId, ref Unsafe.NullRef<Node>(), ref Unsafe.NullRef<uint>());
#endif
                return VerifyClosure(expr, in node, envId, subId, out _);
            }
            else
            {
                if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot checkedHit)
                    && checkedHit.MaxConstOrder < _visibleBelow)
                {
                    if (checkedHit.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = checkedHit.MaxConstOrder;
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
                    _store.PutInferOnlyOpen(expr, envId, effSub, res, myMax);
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
            int exact = _store.ExactClosureFor(expr, envId);
            if (exact != 0)
            {
                ref readonly ValueStore.Closure entry = ref _store.Graph[exact];
                if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow
                    && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
                {
                    if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
                    closure = exact;
                    uint value = entry.ValuePlusOne;
                    available = value != 0 ? value - 1 : ValueStore.DummyVal;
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
    private readonly CheckOnlySlot[] _checkOnly = LargePages.NewArray<CheckOnlySlot>(8192);

    // The length is a power of two, so the masked index lies in the table.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref CheckOnlySlot CheckOnly(ExprId expr)
    {
        CheckOnlySlot[] slots = _checkOnly;
        return ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nint)(expr.Value & (uint)(slots.Length - 1)));
    }

    private bool CanStageCheck
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        // A traversal ceiling or a budget puts the bound below every count.
        get => _scratchDepth == 0 && _checkDeclaredLevels && _boundLimit == TypeChecker.NoLimit;
    }

    // A judgment names the whole parameter list it was made under, but it
    // depends on that list only through the proof that the levels written in
    // the term are declared. Under another list, repeat that proof alone.
    // The answer is only ever yes when each parameter written in the term is
    // in the current list. A walk that gets too long answers no, and the
    // caller checks the term again.
    private readonly ExprId[] _declaredPending = new ExprId[64];
    private const int DeclaredVisits = 512;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool LevelsDeclared(ExprId expr)
    {
        if (!_checkDeclaredLevels) return false;
        ExprId[] pending = _declaredPending;
        int count = 0;
        for (int visits = DeclaredVisits; visits > 0; visits--)
        {
            ref readonly Node node = ref _a[expr];
            if ((node.Flags & ExprTraits.HasLevelParam) != 0)
            {
                switch (node.Tag)
                {
                    case ExprKind.App:
                        if ((uint)count >= (uint)pending.Length) return false;
                        pending[count++] = new ExprId(node.B);
                        expr = new ExprId(node.A);
                        continue;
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
                        ref readonly CheckedList known = ref _checkedLists[node.B & (uint)(_checkedLists.Length - 1)];
                        if (known.List == node.B && known.Generation == _generation && known.Parameters == _currentUParamSetId) break;
                        foreach (LevelId level in _a.LevelList((int)node.B))
                            if (!IsLevelDeclared(level, ref visits, 0)) return false;
                        break;
                    default:
                        return false;
                }
            }
            if (count == 0) return true;
            expr = pending[--count];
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
        _store.Graph[closure].Parameters = _currentUParamSetId;
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool AdoptClosed(ExprId expr, in ValueStore.CheckedExprSlot known)
    {
        if (!LevelsDeclared(expr)) return false;
        _store.PutCheckedExpr(expr, known.TypeVal, known.MaxConstOrder, _currentUParamSetId);
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint RecentCheck(ExprId expr, in Node node, uint env)
    {
        ref readonly CheckOnlySlot slot = ref CheckOnly(expr);
        if (slot.Expr != expr.Value || slot.Epoch != _generation || slot.Order >= _visibleBelow
            || (slot.Env != env && (TopBindingsDiffer(in node, env, slot.Env)
                || !SameBindings(expr, in node, env, slot.Env)))
            || !(UParamSetIsSubset(slot.Parameters, _currentUParamSetId) || LevelsDeclared(expr))) return 0;
        if (slot.Order > _subtreeMaxOrder) _subtreeMaxOrder = slot.Order;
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
        if (_store.Graph[closure].CheckedType == 0)
            _store.CheckClosure(closure, first.Type, first.Order, first.Parameters);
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
    private uint StageCheck<TSyntax>(ExprId expr, uint env, ref Node loaded, ref uint local) where TSyntax : struct
    {
        if (typeof(TSyntax) == typeof(LoadedSyntax)) EnsureStack(ref local);
        else EnsureStack();
        uint result = typeof(TSyntax) == typeof(LoadedSyntax)
            ? CheckApplication<VerifyMode, LoadedSyntax>(expr, ref loaded, env, 0)
            : InferAppSpecialized<VerifyMode>(expr, in _a[expr], env, ValueStore.EmptySub);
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
        if (node.Tag == ExprKind.App && node.LooseBVars != 0 && subId == ValueStore.EmptySub)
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
        return VerifyOpenAppNoDemand<AnySyntax>(expr, in node, envId, ref Unsafe.NullRef<Node>(), ref Unsafe.NullRef<uint>());
    }

    // A judgment made under another list of parameters. The caller has tested all else.
    // It is a call of its own so that a caller keeps nothing for this rare case. If the
    // list does not serve either, the full lookup follows as for any other miss.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint UnderOtherParameters(ExprId expr, uint envId, int closure, out uint available)
    {
        ref readonly ValueStore.Closure entry = ref _store.Graph[closure];
        if (UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
        {
            if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
            available = entry.ValuePlusOne != 0 ? entry.ValuePlusOne - 1 : ValueStore.DummyVal;
            return entry.CheckedType;
        }
        ref ValueStore.ExactClosure slot = ref _store.ExactClosureSlot(expr, envId);
        return VerifyOpenAppDemandResolve(expr, in _a[expr], envId, out available, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint UnderOtherParameters(ExprId expr, uint envId, int closure)
    {
        ref readonly ValueStore.Closure entry = ref _store.Graph[closure];
        if (!UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
            return VerifyOpenAppNoDemandResolve(expr, in _a[expr], envId, ref _store.ExactClosureSlot(expr, envId));
        if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
        return entry.CheckedType;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint VerifyOpenAppNoDemand<TSyntax>(ExprId expr, in Node term, uint envId, ref Node loaded, ref uint local) where TSyntax : struct
    {
        ref readonly Node node = ref term;
        ref ulong marks = ref _store.CheckedOpenWord(expr);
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
            node = ref _a[expr];
        }
        ref ValueStore.ExactClosure slot = ref _store.ExactClosureSlot(expr, envId);
        if (slot.Expr == expr.Value && slot.Env == envId && slot.Epoch == _store.Epoch)
        {
            ref readonly ValueStore.Closure entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), slot.Closure);
            if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow)
            {
                if (entry.Parameters != 0 && entry.Parameters != _currentUParamSetId)
                    return UnderOtherParameters(expr, envId, slot.Closure);
                if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
                return entry.CheckedType;
            }
        }
        return VerifyOpenAppNoDemandResolve(expr, in node, envId, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyOpenAppNoDemandResolve(ExprId expr, in Node node, uint envId, ref ValueStore.ExactClosure exactSlot)
    {
        EnsureStack();
        int closure = DemandNode(expr, in node, envId, ValueStore.EmptySub, create: true);
        exactSlot = new ValueStore.ExactClosure { Expr = expr.Value, Env = envId, Epoch = _store.Epoch, Closure = closure };
        ref readonly ValueStore.Closure entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), closure);
        // Nearly every application was loaded, and then only the search at the load
        // looks for copies of it.
        if (entry.CheckedType == 0
            && (expr.Value < (uint)_shapeLoaded.Length || !ReusedRenamedApplication(expr, in node, closure))) goto Check;
        if (entry.MaxOrder < _visibleBelow
            && (UParamSetIsSubset(entry.Parameters, _currentUParamSetId) || AdoptClosure(expr, closure)))
        {
            if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
            return entry.CheckedType;
        }

    Check:
        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        uint res;
        if (MayBeCheckedUnderOthers(in entry))
        {
            res = CheckedUnderOthers(expr, in node, envId, closure, in entry, false);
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
            ref ValueStore.Closure done = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), (nint)(uint)closure);
            _store.CheckClosure(ref done, res, myMax, upSet);
            RememberShapeCheck(closure, in done);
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
        ref ValueStore.ExactClosure slot = ref _store.ExactClosureSlot(expr, envId);
        if (slot.Expr == expr.Value && slot.Env == envId && slot.Epoch == _store.Epoch)
        {
            int exact = slot.Closure;
            ref readonly ValueStore.Closure entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), exact);
            if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow
                && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
            {
                if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
                _outClosure = exact;
                uint value = entry.ValuePlusOne;
                _outVal = value != 0 ? value - 1 : ValueStore.DummyVal;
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
    private uint VerifyOpenAppDemand(ExprId expr, in Node node, uint envId, out uint available)
    {
        ref ValueStore.ExactClosure slot = ref _store.ExactClosureSlot(expr, envId);
        if (slot.Expr == expr.Value && slot.Env == envId && slot.Epoch == _store.Epoch)
        {
            ref readonly ValueStore.Closure entry = ref _store.Graph[slot.Closure];
            if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow)
            {
                if (entry.Parameters != 0 && entry.Parameters != _currentUParamSetId)
                    return UnderOtherParameters(expr, envId, slot.Closure, out available);
                if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
                uint value = entry.ValuePlusOne;
                available = value != 0 ? value - 1 : ValueStore.DummyVal;
                return entry.CheckedType;
            }
        }
        return VerifyOpenAppDemandResolve(expr, in node, envId, out available, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint VerifyOpenAppDemandResolve(ExprId expr, in Node node, uint envId, out uint available, ref ValueStore.ExactClosure exactSlot)
    {
        EnsureStack();
        available = ValueStore.DummyVal;
        int closure = DemandNode(expr, in node, envId, ValueStore.EmptySub, create: true);
        exactSlot = new ValueStore.ExactClosure { Expr = expr.Value, Env = envId, Epoch = _store.Epoch, Closure = closure };
        ref readonly ValueStore.Closure entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), closure);
        // Nearly every application was loaded, and then only the search at the load
        // looks for copies of it.
        if (entry.CheckedType == 0
            && (expr.Value < (uint)_shapeLoaded.Length || !ReusedRenamedApplication(expr, in node, closure))) goto Check;
        if (entry.MaxOrder < _visibleBelow
            && (UParamSetIsSubset(entry.Parameters, _currentUParamSetId) || AdoptClosure(expr, closure)))
        {
            if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
            if (entry.ValuePlusOne != 0) available = entry.ValuePlusOne - 1;
            _outClosure = closure;
            return entry.CheckedType;
        }

    Check:
        if (CheckOnly(expr).Expr == expr.Value && CanStageCheck)
        {
            uint known = RecentCheck(expr, in node, envId);
            if (known != 0)
            {
                if (entry.ValuePlusOne != 0) available = entry.ValuePlusOne - 1;
                _outClosure = closure;
                return known;
            }
        }

        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
        uint res;
        if (MayBeCheckedUnderOthers(in entry))
        {
            res = CheckedUnderOthers(expr, in node, envId, closure, in entry, true);
            if (res != ValueStore.DummyVal) goto Checked;
        }
        res = entry.ValuePlusOne == 0
            ? InferAppSpecialized<MaterializeMode>(expr, in node, envId, ValueStore.EmptySub, closure)
            : InferAppSpecialized<VerifyMode>(expr, in node, envId, ValueStore.EmptySub, 0);

    Checked:

        int myMax = _subtreeMaxOrder;
        _subtreeMaxOrder = Math.Max(outerMax, myMax);
        bool hadAbsent = _absentRead;
        _absentRead = outerAbsent | hadAbsent;

        // Checking the arguments can move the graph. Find the node again.
        ref ValueStore.Closure done = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), (nint)(uint)closure);
        if (!hadAbsent)
        {
            uint upSet = (node.Flags & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0u;
            _store.CheckClosure(ref done, res, myMax, upSet);
            RememberShapeCheck(closure, in done);
        }
        uint forced = done.ValuePlusOne;
        if (forced != 0) available = forced - 1;
        _outClosure = closure;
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
        if (subId == ValueStore.EmptySub) _store.RememberExactClosure(expr, envId, closure);
#else
        closure = OpenClosure(expr, envId, effSub, create: true);
#endif
        ref readonly ValueStore.Closure entry = ref _store.Graph[closure];
#if DIESIS_V5
        if (entry.Expr != expr.Value) _store.MarkCheckedOpen(expr);
        else if (entry.CheckedType == 0 && (entry.Env & ValueStore.CaptureTag) != 0
            && node.Tag == ExprKind.App && subId == ValueStore.EmptySub && _scratchDepth == 0
            && expr.Value >= (uint)_shapeLoaded.Length)
            ReuseRenamedApplication(expr, in node, closure, in entry);
        if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow
            && (UParamSetIsSubset(entry.Parameters, _currentUParamSetId)
                || (subId == ValueStore.EmptySub && AdoptClosure(expr, closure))))
#else
        if (entry.CheckedType != 0 && entry.MaxOrder < _visibleBelow
            && UParamSetIsSubset(entry.Parameters, _currentUParamSetId))
#endif
        {
            if (entry.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = entry.MaxOrder;
#if DIESIS_V5
            // A verified hit already has its graph entry in hand. Pass the value
            // through without forcing an erased argument or retaining a graph ref.
            if (entry.ValuePlusOne != 0) available = entry.ValuePlusOne - 1;
#endif
            return entry.CheckedType;
        }
#else
        closure = 0;
        if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot hit)
            && hit.MaxConstOrder < _visibleBelow
            && UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId))
        {
            if (hit.MaxConstOrder > _subtreeMaxOrder) _subtreeMaxOrder = hit.MaxConstOrder;
            return hit.TypeVal;
        }
#endif
        int outerMax = _subtreeMaxOrder;
        _subtreeMaxOrder = -1;
        bool outerAbsent = _absentRead;
        _absentRead = false;
#if DIESIS_V5
        uint res = node.Tag != ExprKind.App || subId != ValueStore.EmptySub ? ValueStore.DummyVal : CheckedUnderOthers(expr, in node, envId, closure, in entry, demand);
        if (res == ValueStore.DummyVal) res = node.Tag == ExprKind.App
            ? InferApp(expr, in node, envId, subId, checkMode: true,
                demand: demand && entry.ValuePlusOne == 0 ? closure : 0)
            : InferCore(expr, envId, subId, checkMode: true);
#elif DIESIS_V2
        uint res = demand && node.Tag == ExprKind.App && entry.ValuePlusOne == 0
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
            _store.CheckClosure(closure, res, myMax, upSet);
#if DIESIS_V5
            if (node.Tag == ExprKind.App && subId == ValueStore.EmptySub) RememberShapeCheck(closure);
#endif
#else
            _store.PutInferCheckOpen(expr, envId, effSub, res, myMax, upSet);
#endif
        }
#if DIESIS_V5
        if (demand)
        {
            uint forced = _store.Graph[closure].ValuePlusOne;
            if (forced != 0) available = forced - 1;
        }
#endif
        return res;
    }

#if DIESIS_V5
    // Requests the closed evaluation memo as InferApp's demand target.
    private const int ClosedDemand = -1;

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
        uint cachedPlus1 = _store.EvalClosedPlus1(expr, ValueStore.EmptySub);
        argValue = cachedPlus1 != 0 ? cachedPlus1 - 1 : ValueStore.DummyVal;
        return type;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InferConstArg(ExprId expr, in Node node, bool needsValue, out uint argValue)
    {
        Burn();
        ref readonly ValueStore.CheckedExprSlot cached = ref _store.CheckedExprSlotAt(expr);
        if (cached.Epoch == _store.CheckedExprEpoch && cached.ExprId == expr.Value
            && cached.MaxConstOrder < _visibleBelow
            && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
        {
            if (cached.MaxConstOrder > _subtreeMaxOrder)
                _subtreeMaxOrder = cached.MaxConstOrder;
            argValue = needsValue
                ? (node.B == 0 ? _store.MkConstMono(new NameId((int)node.A)) : EvalConst(expr, in node, ValueStore.EmptySub))
                : ValueStore.DummyVal;
            return cached.TypeVal;
        }
        uint typeVal = CheckClosed<VerifyMode>(expr, in node);
        argValue = needsValue
            ? (node.B == 0 ? _store.MkConstMono(new NameId((int)node.A)) : EvalConst(expr, in node, ValueStore.EmptySub))
            : ValueStore.DummyVal;
        return typeVal;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckClosed<TMode>(ExprId expr, in Node node) where TMode : struct
    {
        ref readonly ValueStore.CheckedExprSlot cached = ref _store.CheckedExprSlotAt(expr);
        if (cached.Epoch == _store.CheckedExprEpoch && cached.ExprId == expr.Value
            && cached.MaxConstOrder < _visibleBelow
            && (UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId) || AdoptClosed(expr, in cached)))
        {
            if (cached.MaxConstOrder > _subtreeMaxOrder)
                _subtreeMaxOrder = cached.MaxConstOrder;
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
            result = typeof(TMode) == typeof(DemandMode)
                ? (_store.EvalClosedPlus1(expr, ValueStore.EmptySub) != 0
                    ? InferAppSpecialized<VerifyMode>(expr, in node, ValueStore.EmptyEnv, ValueStore.EmptySub, 0)
                    : InferAppSpecialized<MaterializeMode>(expr, in node, ValueStore.EmptyEnv, ValueStore.EmptySub, ClosedDemand))
                : (node.Tag == ExprKind.App
                    ? InferAppSpecialized<VerifyMode>(expr, in node, ValueStore.EmptyEnv, ValueStore.EmptySub, 0)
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
            _store.PutCheckedExpr(expr, result, myMax, upSet);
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

    private readonly ShiftedSlot[] _shifted = LargePages.NewArray<ShiftedSlot>(8192);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryArgSignature(ExprId argId, uint rootLoose, Node[] loaded, uint loadedLen, out uint argSig)
    {
        ref Node loadedBase = ref MemoryMarshal.GetArrayDataReference(loaded);
        ref readonly Node arg = ref (argId.Value < loadedLen
            ? ref Unsafe.Add(ref loadedBase, (nint)argId.Value)
            : ref _a[argId]);
        if (arg.LooseBVars == 0)
        {
            argSig = argId.Value;
            return true;
        }
        if (arg.Tag == ExprKind.BVar)
        {
            argSig = 0x8000_0000u | (arg.LooseBVars == rootLoose ? 1u : 0u);
            return true;
        }
        if (arg.Tag == ExprKind.App)
        {
            ref readonly Node argHead = ref (arg.C < loadedLen
                ? ref Unsafe.Add(ref loadedBase, (nint)arg.C)
                : ref _a[new ExprId(arg.C)]);
            uint headPart = argHead.LooseBVars == 0 ? arg.C : (0x1000_0000u | (uint)argHead.Tag);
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
        ref readonly ValueStore.Closure entry = ref _store.Graph[closure];
        if (entry.Expr != expr.Value || (entry.Env & ValueStore.CaptureTag) == 0 || _scratchDepth != 0) return false;
        ReuseRenamedApplication(expr, in node, closure, in entry);
        return entry.CheckedType != 0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ReuseRenamedApplication(ExprId expr, in Node node, int closure, in ValueStore.Closure entry)
    {
        Node[] loaded = _a.LoadedNodes;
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
                ? ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(loaded), (nint)node.A)
                : ref _a[new ExprId(node.A)]);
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
        ref ShiftedSlot slot0 = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shifted), idx0);
        ref ShiftedSlot slot1 = ref Unsafe.Add(ref slot0, 1);
        int prior0 = slot0.Closure;
        if (prior0 != 0 && slot0.Sig == sig && TryMatchShifted(expr, in node, closure, in entry, prior0))
            return;
        int prior1 = slot1.Closure;
        if (prior1 != 0 && slot1.Sig == sig && TryMatchShifted(expr, in node, closure, in entry, prior1))
            return;
        if (prior0 == 0 || _store.Graph[prior0].CheckedType == 0)
        {
            slot0 = new ShiftedSlot { Closure = closure, Sig = sig };
        }
        else if (prior1 == 0 || _store.Graph[prior1].CheckedType == 0)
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
        ref readonly ValueStore.Closure old = ref _store.Graph[prior];
        if (old.CheckedType == 0 || old.Env != entry.Env || old.Sub != entry.Sub
            || old.MaxOrder >= _visibleBelow || !UParamSetIsSubset(old.Parameters, _currentUParamSetId))
            return false;
        ExprId other = new(old.Expr);
        ref readonly Node prev = ref _a[other];
        if (prev.C != node.C || !SameApplication(expr, other, node.LooseBVars, prev.LooseBVars))
            return false;

        _store.CheckClosure(closure, old.CheckedType, old.MaxOrder, old.Parameters);
        if (entry.ValuePlusOne == 0 && old.ValuePlusOne != 0)
            _store.ForceClosure(closure, old.ValuePlusOne - 1);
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
        ref (ExprId, ExprId) pendBase = ref MemoryMarshal.GetArrayDataReference(_sameAppPending);
        Node[] loaded = _a.LoadedNodes;
        uint loadedLen = (uint)loaded.Length;
        ref Node loadedBase = ref MemoryMarshal.GetArrayDataReference(loaded);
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
                    ? ref Unsafe.Add(ref loadedBase, (nint)left.Value)
                    : ref _a[left]);
                if (a.LooseBVars == 0)
                {
                    if (left != right) return false;
                    break;
                }
                ref readonly Node b = ref (right.Value < loadedLen
                    ? ref Unsafe.Add(ref loadedBase, (nint)right.Value)
                    : ref _a[right]);
                if (b.Tag != a.Tag || b.LooseBVars == 0) return false;
                if (a.Tag == ExprKind.BVar)
                {
                    if ((a.LooseBVars == high) != (b.LooseBVars == oldHigh)) return false;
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
                        ? ref Unsafe.Add(ref loadedBase, (nint)argL.Value)
                        : ref _a[argL]);
                    if (argA.LooseBVars == 0)
                    {
                        if (argL != argR) return false;
                    }
                    else
                    {
                        ref readonly Node argB = ref (argR.Value < loadedLen
                            ? ref Unsafe.Add(ref loadedBase, (nint)argR.Value)
                            : ref _a[argR]);
                        if (argB.Tag != argA.Tag || argB.LooseBVars == 0) return false;
                        if (argA.Tag == ExprKind.BVar)
                        {
                            if ((argA.LooseBVars == high) != (argB.LooseBVars == oldHigh)) return false;
                        }
                        else if (argA.Tag == ExprKind.App)
                        {
                            if ((argA.A == argA.C) != (argB.A == argB.C)) return false;
                            if (argA.C != argB.C)
                            {
                                ref readonly Node hcA = ref (argA.C < loadedLen
                                    ? ref Unsafe.Add(ref loadedBase, (nint)argA.C)
                                    : ref _a[new ExprId(argA.C)]);
                                if (hcA.LooseBVars == 0) return false;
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
                        ? ref Unsafe.Add(ref loadedBase, (nint)a.C)
                        : ref _a[new ExprId(a.C)]);
                    if (hc.LooseBVars == 0) break;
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
        ref readonly Node node = ref _a[expr];
        switch (node.Tag)
        {
            case ExprKind.BVar:
                return TypeOf(_store.EnvLookup(envId, node.A));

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
        ref readonly ValueStore.CheckedExprSlot chkHit = ref _store.CheckedExprSlotAt(cur);
        if (chkHit.Epoch == _store.CheckedExprEpoch && chkHit.ExprId == cur.Value
            && chkHit.MaxConstOrder < _visibleBelow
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
    private ref uint InferArgs(int start, int end)
    {
        ExprId[] words = _inferArgBuf;
        if (end > words.Length) return ref MoreInferArgs(start);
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
        Node[] loaded = _a.LoadedNodes;
        return expr.Value < (uint)loaded.Length
            ? CheckApplication<TMode, LoadedSyntax>(expr, ref MemoryMarshal.GetArrayDataReference(loaded), envId, demand)
            : CheckApplication<TMode, AnySyntax>(expr, ref Unsafe.NullRef<Node>(), envId, demand);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly Node SyntaxNode<TSyntax>(ref Node loaded, nuint expr) where TSyntax : struct
        => ref (typeof(TSyntax) == typeof(LoadedSyntax) ? ref Unsafe.Add(ref loaded, expr) : ref _a[new ExprId((uint)expr)]);

    // What one application needs only before or after its arguments, or for one
    // that does not match. In memory, it leaves the registers to the loop.
    private ref struct KeptWords
    {
        internal ref Node Loaded;
        internal uint Root, RevEpoch, Head, Argument, Sub;
        internal int Demand, Frame, First, Group, Tele, Start, Arity, Count;
        internal nint Steps;
    }

    // Checks an application as it is written, without a level substitution.
    // Almost every one has a constant head whose telescope takes all arguments,
    // so all else is a call: the frame of this method is entered most of all.
    // InferAppFrom has the rule for all other applications. A change to one
    // belongs in the other too.
    private uint CheckApplication<TMode, TSyntax>(ExprId expr, ref Node loaded, uint envId, int demand)
        where TMode : struct where TSyntax : struct
    {
        scoped KeptWords kept = default;
        kept.Root = expr.Value;
        kept.Demand = demand;
        int frameStart = _inferArgTop;
        int frameEnd = frameStart + ArgFrame;
        // The arguments, from the last to the first, end at word 32.
        ref uint frame = ref InferArgs(frameStart, frameEnd);
        kept.Frame = frameStart;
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
                ref readonly Node head = ref SyntaxNode<TSyntax>(ref loaded, cur);
                if (head.Tag != ExprKind.App) break;
                if (head.LooseBVars == 0 && first > 0)
                {
                    // A closed prefix is checked once, whoever applies it to more.
                    // Under a closed root only one known already is worth stopping at.
                    Span<ExprId> suffix = MemoryMarshal.CreateSpan(ref Unsafe.As<uint, ExprId>(ref frame), 32);
                    if (root.LooseBVars != 0)
                    {
                        int i = ResolveClosedPrefix(new ExprId((uint)cur), in head, 32 - (int)first, kept.Demand, suffix);
                        kept.First = i;
                        if (i == 0) return ApplyRemaining(new ExprId((uint)cur), ref frame, first, _outType, envId);
                        kept.Tele = _outTele;
                        kept.Sub = _outSub;
                        first -= i;
                        cur = _a[new ExprId((uint)cur)].C;
                        break;
                    }
                    if (_scratchDepth == 0 && _store.MayHaveCheckedClosed(new ExprId((uint)cur)))
                    {
                        if (!TryResolveClosedPrefix(new ExprId((uint)cur), in head, 32 - (int)first, kept.Demand, suffix))
                        {
                            head = ref _a[new ExprId((uint)cur)];
                            goto next;
                        }
                        int i = _outArity;
                        kept.First = i;
                        if (i == 0) return ApplyRemaining(new ExprId((uint)cur), ref frame, first, _outType, envId);
                        kept.Tele = _outTele;
                        kept.Sub = _outSub;
                        first -= i;
                        cur = _a[new ExprId((uint)cur)].C;
                        break;
                    }
                }
            next:
                if (first == 0) return CheckLongApplication(new ExprId(kept.Root), new ExprId((uint)cur), ref frame, envId);
                first--;
                Unsafe.Add(ref frame, first) = head.B;
                cur = head.A;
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
            int count = 32 - (int)first;
            ref uint regs = ref Unsafe.Add(ref frame, first);
            ref readonly TelescopeHeader header = ref _telescopes[kept.Tele];
            int arity = header.Arity;
            kept.Start = header.Start;
            kept.Arity = arity;
            kept.Count = count;
            int steps = count < arity ? count : arity;
            kept.Steps = steps;
            kept.Group = -1;
            int start = kept.First;
            if (steps >= 5 && start == 0 && root.LooseBVars != 0 && _scratchDepth == 0 && _checkDeclaredLevels)
            {
                // Five arguments or more: the first ones are often those of an
                // earlier application in the same environment.
                int group = (int)(PrefixHash(envId, regs, Unsafe.Add(ref regs, 1), kept.Sub) & 16383);
                // The frame holds 32 argument words and then Width more for this copy.
                // At least five of the 32 lie after regs, so reading Width words ends
                // within the frame. Source and destination can overlap. The copy
                // writes count words above its source, so it only overwrites words
                // past the last argument, and entries from the group's end on are never used.
                Unsafe.As<uint, Words>(ref Unsafe.Add(ref frame, 32)) = Unsafe.As<uint, Words>(ref regs);
                int length = steps < Width ? steps : Width;
                start = PrefixLength(group, kept.Start, length, MemoryMarshal.CreateSpan(ref regs, steps), envId, kept.Sub, typeof(TMode) == typeof(MaterializeMode));
                if (start < length) kept.Group = group;
            }
            if (start < steps)
                CheckArguments<TMode, TSyntax>(ref regs, start, envId, ref kept);
            if (kept.Group >= 0 && !_absentRead)
                PublishPrefix(kept.Group, kept.Start, (int)kept.Steps < Width ? (int)kept.Steps : Width, in Unsafe.As<uint, Words>(ref Unsafe.Add(ref regs, kept.Count)),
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
                uint spine = MaterializeDemandedSpine(new ExprId(kept.Root), new ExprId(kept.Head), ValueStore.EmptySub, MemoryMarshal.CreateReadOnlySpan(ref regs, kept.Count), kept.Demand);
                uint known = _store.Memos[spine].TypePlus1;
                if (known != 0) return known - 1;
                known = kept.Count < kept.Arity
                    ? EvalPartialTelescope(kept.Tele, kept.Start, kept.Count, kept.Arity, MemoryMarshal.CreateReadOnlySpan(ref regs, kept.Count), kept.Sub, ref kept.RevEpoch)
                    : EvalReturnInFrame(ref regs, ref kept);
                // Value 0 is given to nothing, so the application has a place of its own.
                if (!_absentRead) _store.Memos[spine].TypePlus1 = known + 1;
                return known;
            }

            uint type = kept.Count < kept.Arity
                ? EvalPartialTelescope(kept.Tele, kept.Start, kept.Count, kept.Arity, MemoryMarshal.CreateReadOnlySpan(ref regs, kept.Count), kept.Sub, ref kept.RevEpoch)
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
        ref readonly TelescopeHeader tele = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_telescopes), kept.Tele);
        byte tag = tele.RetTag;
        if (tag == (byte)ExprKind.BVar)
        {
            CountStep();
            uint register = tele.RetPayload;
            int arity = kept.Arity;
            return register >= (uint)arity ? LooseArgument(register) : Unsafe.Add(ref regs, arity - 1 - (int)register);
        }
        if (tag != (byte)ExprKind.Sort) return EvalCompoundInFrame(ref regs, ref kept);
        CountStep();
        uint level = tele.RetPayload;
        return level == 0 ? PropVal() : MkSort(EvalLevel(new LevelId((int)level), kept.Sub));
    }

    // Not marked NoInlining: the runtime never leaves such a method by a jump, and
    // here every way out is one. So it needs no frame.
    private uint EvalCompoundInFrame(ref uint regs, scoped ref KeptWords kept)
    {
        ref readonly TelescopeHeader tele = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_telescopes), kept.Tele);
        int arity = kept.Arity;
        if (tele.RetAppOperands != 0)
        {
            if (tele.RetPayload != 0 && tele.RetAppMaxOffset <= (uint)arity)
                return GatherInFrame(in tele, ref regs, arity, kept.Sub);
        }
        else if (tele.RetTag < RetTagAppBVar1 && tele.RetTag != (byte)ExprKind.Const && tele.RetPayload - 1u < RetPlanSeen1 - 1u)
        {
            // Without further arguments the last one ends at word 32 of the frame. The plan
            // finds its variables before that word and has room for its temporaries after it.
            ref readonly TelePlan plan = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_telePlans), (nuint)tele.RetPayload);
            if (plan.Short && kept.Count == arity && plan.MinRegs <= arity)
            {
                CountPlan(in plan);
                return RunPlan(in plan, kept.Sub, ref Unsafe.Add(ref regs, arity));
            }
        }
        return EvalTelescopeReturnCompound(kept.Tele, MemoryMarshal.CreateReadOnlySpan(ref regs, arity), kept.Sub, kept.RevEpoch);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GatherInFrame(in TelescopeHeader tele, ref uint regs, int arity, uint sub)
    {
        ulong operands = tele.RetAppOperands;
        _traverseSteps += sizeof(ulong) + 2 - (BitOperations.LeadingZeroCount(operands) >> 3);
        if (_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
        uint head = tele.RetPayload, fn;
        ref uint regEnd = ref Unsafe.Add(ref regs, arity);
        if ((int)head < 0) fn = _store.MkConstMono(new NameId((int)(head & 0x3FFF_FFFFu)));
        else if (!_store.TryGetEvalConst(tele.RetAppHead, (head & (1u << 30)) != 0 ? sub : ValueStore.EmptySub, out fn))
            return GatherNewHead(in tele, ref regEnd, sub);
        return GatherOperands(fn, operands, ref regEnd);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GatherNewHead(in TelescopeHeader tele, ref uint regEnd, uint sub)
    {
        uint head = tele.RetPayload;
        ulong operands = tele.RetAppOperands;
        uint fn = EvalConstSlow(tele.RetAppHead, new NameId((int)(head & 0x3FFF_FFFFu)),
            (head & (1u << 30)) != 0 ? sub : ValueStore.EmptySub, _a[tele.RetAppHead].B);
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
        bool closedRoot = _a[expr].LooseBVars == 0;
        while (true)
        {
            ref readonly Node node = ref _a[cur];
            if (node.Tag != ExprKind.App || (node.LooseBVars == 0 && !closedRoot)) break;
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
        bool openRoot = rootNode.LooseBVars != 0 || subId != ValueStore.EmptySub;
        int argBase = _inferArgTop;
        if (argBase + ArgFrame > _inferArgBuf.Length) GrowInferArgBuf();
        _inferArgTop = argBase + ArgFrame;
        try
        {
            Span<ExprId> suffix = _inferArgBuf.AsSpan(argBase, 32);
            suffix[31] = new ExprId(rootNode.B);
            int count = 1;
            ExprId cur = new(rootNode.A);
            ref readonly Node cn = ref _a[cur];
            while (cn.Tag == ExprKind.App)
            {
                // A closed prefix has a type of its own. An open one is not looked up: the answer
                // is seldom there, and taking it gives up the telescope for the other arguments.
                if (!checkMode && openRoot && cn.LooseBVars == 0 && subId == ValueStore.EmptySub) break;
                count++;
                if (count <= 32) suffix[32 - count] = new ExprId(cn.B);
                cur = new ExprId(cn.A);
                cn = ref _a[cur];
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
                int teleStart = _telescopes[teleIndex].Start;
                int arity = _telescopes[teleIndex].Arity;
                i = Math.Min(count, arity);
                ReadArguments<TMode>(regs, i, envId, subId, demand != 0, piSub, teleStart, ref revEpoch);
                uint spine = 0;
                if (demand != 0 && i == count)
                {
                    spine = MaterializeDemandedSpine(expr, cur, subId, regs, demand);
                    uint known = _store.Memos[spine].TypePlus1;
                    if (known != 0) return known - 1;
                }
                fnType = i < arity
                    ? EvalPartialTelescope(teleIndex, teleStart, i, arity, regs[..i], piSub, ref revEpoch)
                    : EvalTelescopeReturn(teleIndex, regs[..i], piSub, revEpoch);
                if (spine != 0)
                {
                    if (!_absentRead) _store.Memos[spine].TypePlus1 = fnType + 1;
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
        ref TelescopeBinder binders = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_teleBinders), kept.Start);
        do
        {
            ExprId arg = new(Unsafe.Add(ref regs, i));
            kept.Argument = arg.Value;
            ref readonly Node node = ref SyntaxNode<TSyntax>(ref kept.Loaded, arg.Value);
            uint actual;
            if (node.Tag == ExprKind.App)
            {
                if (node.LooseBVars == 0)
                    actual = CheckClosedArgument(arg, in node, NeedsValue<TMode>(ref binders, i), out Unsafe.Add(ref regs, i));
                else
                {
                    if (++_fuelBurned > _burnLimit)
                    {
                        BurnAtLimit();
                        node = ref _a[arg];
                    }
                    actual = NeedsValue<TMode>(ref binders, i)
                        ? VerifyOpenAppDemand(arg, in node, envId, out Unsafe.Add(ref regs, i))
                        : VerifyOpenAppNoDemand<TSyntax>(arg, in node, envId, ref kept.Loaded, ref kept.Root);
                }
            }
            else if (node.Tag == ExprKind.BVar)
            {
                uint value = _store.EnvLookup(envId, node.A);
                Unsafe.Add(ref regs, i) = value;
                actual = TypeOf(value);
            }
            else if (node.Tag == ExprKind.Lam && node.LooseBVars != 0)
            {
                // Its type is never built. The domain is checked against the body.
                TelescopeBinder domain = Unsafe.Add(ref binders, i);
                InferOpenLamArg(kept.Start + (int)i, arg, envId, ValueStore.EmptySub, domain, domain.Operand,
                    MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub, ref kept.RevEpoch, (int)i);
                Unsafe.Add(ref regs, i) = ValueStore.DummyVal;
                if (NeedsValue<TMode>(ref binders, i))
                {
                    CountStep();
                    Unsafe.Add(ref regs, i) = EvalLambda(arg, in _a[arg], envId, ValueStore.EmptySub);
                }
                continue;
            }
            else if (node.Tag == ExprKind.LetE && node.LooseBVars != 0)
                actual = CheckLetArgument(arg, envId, ref regs, (int)i, ref kept);
            else actual = CheckOtherArgument(arg, in node, envId, NeedsValue<TMode>(ref binders, i), out Unsafe.Add(ref regs, i));

            uint operand = Unsafe.Add(ref binders, i).Operand;
            if (operand < (uint)i)
            {
                // The domain is an earlier register.
                uint expected = Unsafe.Add(ref regs, i - 1 - (nint)operand);
                if (actual != expected)
                {
                    CountStep();
                    ConvertArgument(actual, expected, new ExprId(kept.Argument), (int)i);
                }
            }
            else if (operand >= SortDomain
                ? !MatchesLeafDomain(operand, in Unsafe.Add(ref binders, i), actual, kept.Sub)
                : operand - AppDomainBase < PatDomainBase - AppDomainBase
                    ? !MatchesAppExactly(operand - AppDomainBase, actual, ref Unsafe.Add(ref regs, i), (int)i, kept.Sub)
                        && !MatchBinderApp(kept.Start + (int)i, (int)(operand - AppDomainBase), actual, new ExprId(kept.Argument), MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub)
                    : !MatchBinderGeneral(kept.Start + (int)i, Unsafe.Add(ref binders, i), actual, new ExprId(kept.Argument), MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub))
                ConvertBinderMiss(_teleBinders[kept.Start + (int)i], actual, new ExprId(kept.Argument), MemoryMarshal.CreateReadOnlySpan(ref regs, (int)i), kept.Sub, kept.RevEpoch, (int)i);

            if (!NeedsValue<TMode>(ref binders, i))
                Unsafe.Add(ref regs, i) = ValueStore.DummyVal;
            else if (Unsafe.Add(ref regs, i) != ValueStore.DummyVal)
                CountStep();
            else
                Unsafe.Add(ref regs, i) = EvaluateCheckedArgument(new ExprId(kept.Argument), envId);
        } while (++i < kept.Steps);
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
        if (node.Tag == ExprKind.Const) return InferConstArg(arg, in node, needsValue, out value);
        if (node.Tag == ExprKind.Sort) return InferSortArg(in node, ValueStore.EmptySub, needsValue, out value);
        value = ValueStore.DummyVal;
        return Infer(arg, envId, ValueStore.EmptySub, checkMode: true);
    }

    // The value of an argument whose check did not leave one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvaluateCheckedArgument(ExprId arg, uint envId)
    {
        ref readonly Node node = ref _a[arg];
        return node.Tag == ExprKind.App && node.LooseBVars != 0
            ? ForceApplication(CheckedClosure(arg, in node, envId), arg, envId, ValueStore.EmptySub)
            : Eval(arg, envId, ValueStore.EmptySub);
    }

    private int CheckedClosure(ExprId arg, in Node node, uint envId)
    {
        int closure = _store.ExactClosureFor(arg, envId);
        return closure != 0 ? closure : DemandNode(arg, in node, envId, ValueStore.EmptySub, create: true);
    }

    // The same for types that are only read, and for checks under a level
    // substitution.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ReadArguments<TMode>(Span<uint> regs, int steps,
        uint envId, uint subId, bool demanded, uint piSub, int teleStart, ref uint revEpoch) where TMode : struct
    {
        ref TelescopeBinder binders = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_teleBinders), teleStart);
        for (int i = 0; i < steps; i++)
        {
            TelescopeBinder binder = Unsafe.Add(ref binders, i);
            bool needsValue = demanded || binder.NeedsValue;
            ref uint result = ref regs[i];
            ExprId arg = new(result);
            int child = 0;
            if (typeof(TMode) != typeof(TypeOnlyMode))
            {
                ref readonly Node node = ref _a[arg];
                ReadOnlySpan<uint> prior = regs[..i];
                result = ValueStore.DummyVal;
                if (node.Tag == ExprKind.Lam && node.LooseBVars != 0)
                    InferOpenLamArg(teleStart + i, arg, envId, subId, binder, binder.Operand, prior, piSub, ref revEpoch, i);
                else
                {
                    uint actual;
                    if (node.Tag == ExprKind.App && node.LooseBVars != 0)
                    {
                        Burn();
                        actual = VerifyClosure(arg, in node, envId, subId, out child, out result, needsValue);
                    }
                    else if (node.Tag == ExprKind.BVar)
                    {
                        result = _store.EnvLookup(envId, node.A);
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
        if (operand < (uint)i)
        {
            uint expected = revEnv[i - 1 - (int)operand];
            CheckTerm(argExpr, envId, subId, expected, null, argIndex: i);
        }
        else if (_a.Kind(binder.Domain) == ExprKind.ForallE)
        {
            CheckOpenLamAgainstForall(binderIdx, argExpr, envId, subId, binder, revEnv, piSub, i);
        }
        else
        {
            uint expected = EvalBinderDomain(binder, revEnv, piSub, ref revEpoch);
            CheckTerm(argExpr, envId, subId, expected, null, argIndex: i);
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
        ExprId remPi = _telescopes[teleIndex].RootPi;
        for (int k = 0; k < i; k++) remPi = new ExprId(_a[remPi].B);
        if (revEpoch == 0) revEpoch = NextRevEpoch();
        return EvalRev(remPi, revEnv, piSub, revEpoch);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint MaterializeDemandedSpine(ExprId expr, ExprId cur, uint subId, ReadOnlySpan<uint> revEnv, int demand)
    {
        CountStep();
        uint head = EvalConst(cur, in _a[cur], subId);
        uint spine = _store.ConstantApplication(head, revEnv);
        if (demand > 0) _store.ForceClosure(demand, spine);
        else _store.PutEvalClosed(expr, ValueStore.EmptySub, spine);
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
        ref readonly Node rootNode = ref _a[expr];
        bool rootClosed = rootNode.LooseBVars == 0 && subId == ValueStore.EmptySub;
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
            ref readonly Node cn = ref _a[cur];
            if (cn.Tag != ExprKind.App) break;
            if (!rootClosed)
            {
                if (cn.LooseBVars == 0 && subId == ValueStore.EmptySub)
                {
#if DIESIS_V3
                    ExprId head = new ExprId(cn.C);
                    if (checkMode && count < suffix.Length && _a.Kind(head) == ExprKind.Const)
                    {
                        ExprId walk = cur;
                        int total = count;
                        while (walk != head && total < suffix.Length)
                        {
                            ref readonly Node app = ref _a[walk];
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
                if ((!checkMode || _store.MayHaveCheckedOpen(cur))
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
            ref readonly Node cNode = ref _a[cur];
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
            ref readonly Node piRoot = ref _a[piExpr];

            if (piRoot.Tag == ExprKind.ForallE)
            {
                uint piSub = (piRoot.Flags & ExprTraits.HasLevelParam) != 0
                    ? _store.InternSubForConst(info.Name, info.LevelParams, listId)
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
                    ref readonly Node pn = ref _a[piExpr];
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
                        ref readonly Node argNode = ref _a[argExpr];
                        {
                            uint actualVal;
                            if (argNode.Tag == ExprKind.BVar)
                            {
                                argValue = _store.EnvLookup(envId, argNode.A);
                                actualVal = TypeOf(argValue);
                            }
#if DIESIS_GRAPH
                            else if (argNode.Tag == ExprKind.App && argNode.LooseBVars != 0)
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
                            bool matched = instruction.Register < (uint)i
                                ? actualVal == revEnv[i - 1 - (int)instruction.Register]
                                : MatchesValRev(actualVal, domExpr, revEnv[..i], piSub);
                            if (!matched)
#else
                            if (!MatchesValRev(actualVal, domExpr, revEnv[..i], piSub))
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
                        uint forced = _store.Graph[child].ValuePlusOne;
                        revEnv[i] = forced == 0
                            ? EvalCompound(args[i], in _a[args[i]], envId, subId, child)
                            : forced - 1;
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
                    _store.ForceClosure(demand, _store.MkApp(head, revEnv));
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
            ref readonly ValNode fnNode = ref _store.Nodes[fnType];
            ValKind fk = fnNode.Kind;
            if (!IsForallKind(fk))
            {
                fnType = Whnf(fnType);
                fnNode = ref _store.Nodes[fnType];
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
                    ref readonly Node argNode = ref _a[argExpr];
                    if (argNode.Tag == ExprKind.Lam && argNode.LooseBVars != 0)
                    {
                        CheckTerm(argExpr, envId, subId, domVal, null, argIndex: _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                    }
                    else
                    {
                        uint actualVal;
                        if (argNode.Tag == ExprKind.BVar)
                            actualVal = TypeOf(_store.EnvLookup(envId, argNode.A));
                        else if (argNode.Tag == ExprKind.App && argNode.LooseBVars != 0 && subId == ValueStore.EmptySub)
                        {
                            Burn();
                            actualVal = VerifyOpenAppNoDemand<AnySyntax>(argExpr, in argNode, envId, ref Unsafe.NullRef<Node>(), ref Unsafe.NullRef<uint>());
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

            uint depDom = _store.BinderWord(fnType);
            ExprId piBodyExpr = new(fnNode.A);
            uint piBodyEnv = fnNode.B;
            uint piBodySub = fnNode.C;
            bool uses = _a.UsesBVar0(piBodyExpr);
            int child = 0;
            uint argValCached = ValueStore.DummyVal;
            if (checkMode)
            {
                ExprId argExpr = args[i];
                ref readonly Node argNode = ref _a[argExpr];
                if (argNode.Tag == ExprKind.Lam && argNode.LooseBVars != 0)
                {
                    CheckTerm(argExpr, envId, subId, depDom, null, argIndex: _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                }
                else
                {
                    uint actualVal;
                    if (argNode.Tag == ExprKind.BVar)
                    {
                        argValCached = _store.EnvLookup(envId, argNode.A);
                        actualVal = TypeOf(argValCached);
                    }
                    else if (uses && argNode.Tag == ExprKind.App && argNode.LooseBVars != 0)
                    {
                        Burn();
                        actualVal = subId == ValueStore.EmptySub
                            ? VerifyOpenAppDemand(argExpr, in argNode, envId, out child, out argValCached)
                            : VerifyClosure(argExpr, in argNode, envId, subId, out child, out argValCached, demand: true);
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
                else argVal0 = Eval(args[i], envId, subId);
                uint piEnv = _store.EnvPush(piBodyEnv, argVal0);
                uint piSub = piBodySub;
                ExprId piExpr = piBodyExpr;
                i++;
                while (i < count)
                {
                    ref readonly Node pn = ref _a[piExpr];
                    if (pn.Tag != ExprKind.ForallE) break;
                    ExprId nextBody = new(pn.B);
                    bool nextUses = _a.UsesBVar0(nextBody);
                    int nextChild = 0;
                    uint nextCached = ValueStore.DummyVal;
                    if (checkMode)
                    {
                        uint nextDom = Eval(new ExprId(pn.A), piEnv, piSub);
                        ExprId argExpr = args[i];
                        ref readonly Node argNode = ref _a[argExpr];
                        if (argNode.Tag == ExprKind.Lam && argNode.LooseBVars != 0)
                        {
                            CheckTerm(argExpr, envId, subId, nextDom, null, argIndex: _a.Kind(cur) == ExprKind.App ? FullArgIndex(cur, i) : i);
                        }
                        else
                        {
                            uint actualVal;
                            if (argNode.Tag == ExprKind.BVar)
                            {
                                nextCached = _store.EnvLookup(envId, argNode.A);
                                actualVal = TypeOf(nextCached);
                            }
                            else if (nextUses && argNode.Tag == ExprKind.App && argNode.LooseBVars != 0)
                            {
                                Burn();
                                actualVal = subId == ValueStore.EmptySub
                                    ? VerifyOpenAppDemand(argExpr, in argNode, envId, out nextChild, out nextCached)
                                    : VerifyClosure(argExpr, in argNode, envId, subId, out nextChild, out nextCached, demand: true);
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
                    else nextArgVal = Eval(args[i], envId, subId);
                    piEnv = _store.EnvPush(piEnv, nextArgVal);
                    piExpr = nextBody;
                    i++;
                }
                fnType = Eval(piExpr, piEnv, piSub);
                continue;
            }

            if (!uses)
            {
                fnType = InstForall(fnType, ValueStore.DummyVal);
            }
            else
            {
                uint argVal;
                if (argValCached != ValueStore.DummyVal) { CountStep(); argVal = argValCached; }
                else if (child != 0) argVal = ForceApplication(child, args[i], envId, subId);
                else argVal = Eval(args[i], envId, subId);
                fnType = InstForall(fnType, argVal);
            }
#else
            fnType = Whnf(fnType);
            if (!IsForallKind(_store.Nodes[fnType].Kind))
                throw new TypeCheckException($"Applied a term of non-function type at argument {FullArgIndex(cur, i)}.");

            uint domVal = ForallDomain(fnType);
            if (checkMode)
            {
                ExprId argExpr = args[i];
                uint actualVal = _a.Kind(argExpr) == ExprKind.BVar
                    ? TypeOf(_store.EnvLookup(envId, _a[argExpr].A))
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
                ref readonly Node wn = ref _a[walk];
                args[k] = new ExprId(wn.B);
                walk = new ExprId(wn.A);
            }

            uint fnType;
            int i = 0;

            if (!hasPrefixType && _a.Kind(cur) == ExprKind.Const)
            {
                ref readonly Node cNode = ref _a[cur];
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
                ref readonly Node piRoot = ref _a[piExpr];

                if (piRoot.Tag == ExprKind.ForallE)
                {
                    uint piSub = (piRoot.Flags & ExprTraits.HasLevelParam) != 0
                        ? _store.InternSubForConst(info.Name, info.LevelParams, listId)
                        : ValueStore.EmptySub;
                    uint revEpoch = NextRevEpoch();
                    uint[] rentedRev = ArrayPool<uint>.Shared.Rent(count);
                    try
                    {
                        Span<uint> revEnv = rentedRev.AsSpan(0, count);
                        while (i < count)
                        {
                            ref readonly Node pn = ref _a[piExpr];
                            if (pn.Tag != ExprKind.ForallE) break;

                            ExprId domExpr = new ExprId(pn.A);
                            ExprId bodyExpr = new ExprId(pn.B);
                            if (checkMode)
                            {
                                ExprId argExpr = args[i];
                                ref readonly Node argNode = ref _a[argExpr];
                                uint actualVal = argNode.Tag == ExprKind.BVar
                                    ? TypeOf(_store.EnvLookup(envId, argNode.A))
                                    : Infer(argExpr, envId, subId, checkMode: true);
                                if (!MatchesValRev(actualVal, domExpr, revEnv[..i], piSub))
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
#if DIESIS_V5
                                            ThrowArgumentType(i);
#else
                                            throw new TypeCheckException($"Argument {i} has the wrong type.");
#endif
                                    }
                                }
                            }

                            revEnv[i] = _a.LooseBVars(bodyExpr) != 0 && _a.UsesBVar0(bodyExpr)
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
                if (!IsForallKind(_store.Nodes[fnType].Kind))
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
                        ? TypeOf(_store.EnvLookup(envId, _a[argExpr].A))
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
                ref readonly ValueStore.CheckedExprSlot cached = ref _store.CheckedExprSlotAt(expr);
                if (cached.Epoch == _store.CheckedExprEpoch && cached.ExprId == expr.Value
                    && cached.MaxConstOrder < _visibleBelow
                    && UParamSetIsSubset(cached.UParamSetId, _currentUParamSetId))
                {
                    if (cached.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = cached.MaxConstOrder;
                    typeVal = cached.TypeVal;
                    return true;
                }
                typeVal = 0;
                return false;
            }
            else
            {
                ref readonly ValueStore.CheckedExprSlot checkedHit = ref _store.CheckedExprSlotAt(expr);
                if (checkedHit.Epoch == _store.CheckedExprEpoch && checkedHit.ExprId == expr.Value
                    && checkedHit.MaxConstOrder < _visibleBelow)
                {
                    if (checkedHit.MaxConstOrder > _subtreeMaxOrder)
                        _subtreeMaxOrder = checkedHit.MaxConstOrder;
                    typeVal = checkedHit.TypeVal;
                    return true;
                }
                return _store.TryGetInferOnly(expr, _visibleBelow, out typeVal);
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
                && openHit.MaxConstOrder < _visibleBelow
                && UParamSetIsSubset(openHit.UParamSetId, _currentUParamSetId))
            {
                if (openHit.MaxConstOrder > _subtreeMaxOrder)
                    _subtreeMaxOrder = openHit.MaxConstOrder;
                typeVal = openHit.TypeVal;
                return true;
            }
            typeVal = 0;
            return false;
        }

        if (TryInferCheckOpen(expr, envId, effSub, out ValueStore.InferCheckOpenSlot openChecked)
            && openChecked.MaxConstOrder < _visibleBelow)
        {
            if (openChecked.MaxConstOrder > _subtreeMaxOrder)
                _subtreeMaxOrder = openChecked.MaxConstOrder;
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
            uint loc = OpenLocal(domVal);
            uint bodyTy;
            try
            {
                bodyTy = Infer(bodyExpr, _store.EnvPush(envId, loc), subId, checkMode: true);
            }
            finally
            {
                _depth--;
            }

            if (!_a.UsesBVar0(bodyExpr) || !_store.IsOpen(bodyTy))
                return _store.MkForallConst(domVal, bodyTy);

            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return _store.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
        }
        else
        {
            if (!_a.UsesBVar0(bodyExpr))
            {
                uint bodyTy = Infer(bodyExpr, _store.EnvPush(envId, ValueStore.DummyVal), subId, checkMode: false);
                return _store.MkForallConst(domVal, bodyTy);
            }

            uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
            uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? subId : ValueStore.EmptySub;
            return _store.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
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
                uint loc = OpenLocal(domVal);
                envId = _store.EnvPush(envId, loc);
                cur = _a.BindingBody(cur);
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

    private uint InferLet(ExprId expr, uint envId, uint subId, bool checkMode)
    {
        while (_a.Kind(expr) == ExprKind.LetE)
        {
            ExprId tyExpr = _a.LetType(expr);
            ExprId valExpr = _a.LetValue(expr);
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
                ref readonly Node valNode = ref _a[valExpr];
                int child = 0;
                uint actualVal;
                if (valNode.Tag == ExprKind.BVar)
                    actualVal = TypeOf(_store.EnvLookup(envId, valNode.A));
                else if (valNode.Tag == ExprKind.App && _a.UsesBVar0(_a.LetBody(expr)))
                {
                    if (valNode.LooseBVars != 0)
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
                    envId = _store.EnvPush(envId, ForceApplication(child, valExpr, envId, subId));
                    expr = _a.LetBody(expr);
                    continue;
                }
#else
                uint actualVal = _a.Kind(valExpr) == ExprKind.BVar
                    ? TypeOf(_store.EnvLookup(envId, _a[valExpr].A))
                    : Infer(valExpr, envId, subId, checkMode: true);
                if (actualVal != tyVal && !IsDefEq(actualVal, tyVal))
                    throw new TypeCheckException("A let binding's value does not match its declared type.");
#endif
            }
            ExprId bodyExpr = _a.LetBody(expr);
            uint valVal = _a.UsesBVar0(bodyExpr) ? Eval(valExpr, envId, subId) : ValueStore.DummyVal;
            envId = _store.EnvPush(envId, valVal);
            expr = bodyExpr;
            ref readonly Node nextNode = ref _a[expr];
            if (nextNode.Tag == ExprKind.LetE && nextNode.LooseBVars == 0 && subId == ValueStore.EmptySub)
            {
                ref readonly ValueStore.CheckedExprSlot hit = ref _store.CheckedExprSlotAt(expr);
                if (hit.Epoch == _store.CheckedExprEpoch && hit.ExprId == expr.Value
                    && hit.MaxConstOrder < _visibleBelow
                    && (!checkMode || UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId)))
                {
                    if (hit.MaxConstOrder > _subtreeMaxOrder) _subtreeMaxOrder = hit.MaxConstOrder;
                    return hit.TypeVal;
                }
            }
        }

        return Infer(expr, envId, subId, checkMode);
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
            if (_store.TryGetLamCheck(term, envId, effSub, expectedTypeVal, out ValueStore.LamCheckSlot lamHit)
                && lamHit.MaxConstOrder < _visibleBelow
#if DIESIS_V5
                && (UParamSetIsSubset(lamHit.UParamSetId, _currentUParamSetId)
                    || (subId == ValueStore.EmptySub && LevelsDeclared(term))))
#else
                && UParamSetIsSubset(lamHit.UParamSetId, _currentUParamSetId))
#endif
            {
                if (lamHit.MaxConstOrder > _subtreeMaxOrder)
                    _subtreeMaxOrder = lamHit.MaxConstOrder;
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
                _store.PutLamCheck(term, envId, effSub, expectedTypeVal, myMax, upSet);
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
        if (_store.TryGetLamCheck(term, key, sub, expected, out ValueStore.LamCheckSlot hit)
            && hit.MaxConstOrder < _visibleBelow
            && UParamSetIsSubset(hit.UParamSetId, _currentUParamSetId))
        {
            if (hit.MaxConstOrder > _subtreeMaxOrder) _subtreeMaxOrder = hit.MaxConstOrder;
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
            _store.PutLamCheck(term, key, sub, expected, ownMax,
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
                ref readonly Node tn = ref _a[term];
                ExprKind k = tn.Tag;
                if (k == ExprKind.BVar)
                {
#if DIESIS_V5
                    if (hasPi) { expectedTypeVal = Eval(piExpr, piEnv, piSub); hasPi = false; }
#endif
                    uint actualBVar = TypeOf(_store.EnvLookup(envId, tn.A));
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
                        envId = _store.EnvPush(envId, ValueStore.DummyVal);
                        term = letBody;
                        continue;
                    }
                    if (_openLetProofs && tyLevel == LevelArena.Zero)
                    {
                        // The body almost never depends on which proof this is.
                        CheckLetValue(valExpr, envId, subId, tyVal);
                        _openedLetProof = true;
                        envId = _store.EnvPush(envId, OpenLocal(tyVal));
                        term = letBody;
                        continue;
                    }
                    ref readonly Node vn = ref _a[valExpr];
                    if (vn.Tag == ExprKind.App && vn.LooseBVars != 0)
                    {
                        // Keep the value the application check materializes.
                        Burn();
                        uint actualLet = VerifyClosure(valExpr, in vn, envId, subId, out int child, demand: true);
                        if (actualLet != tyVal && !IsDefEq(actualLet, tyVal))
                            throw new TypeCheckException(LetValueMismatch);
                        envId = _store.EnvPush(envId, ForceApplication(child, valExpr, envId, subId));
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
                    envId = _store.EnvPush(envId, valVal);
                    term = new ExprId(tn.C);
                    continue;
                }

                if (k == ExprKind.Lam)
                {
                    Burn();
#if DIESIS_V5
                    if (hasPi)
                    {
                        ref readonly Node pn = ref _a[piExpr];
                        if (pn.Tag == ExprKind.ForallE)
                        {
                            ExprId domExpr = new ExprId(tn.A);
                            ExprId piDomExpr = new ExprId(pn.A);
                            uint domVal = EvaluateDomain(domExpr, envId, subId, true);
                            if (!(domExpr == piDomExpr
                                && (subId == piSub || (_a[domExpr].Flags & ExprTraits.HasLevelParam) == 0)
                                && (_a[domExpr].LooseBVars == 0 || envId == piEnv || EnvsAgreeOnExprSupport(domExpr, envId, piEnv))))
                            {
                                uint expDom = Eval(piDomExpr, piEnv, piSub);
                                if (domVal != expDom && !IsDefEq(domVal, expDom))
                                    ThrowMismatch(mismatchMessage, argIndex);
                            }

                            uint loc = OpenLocal(domVal);
                            uint nextEnv = _store.EnvPush(envId, loc);
                            piEnv = piEnv == envId ? nextEnv : _store.EnvPush(piEnv, loc);
                            envId = nextEnv;
                            piExpr = new ExprId(pn.B);
                            term = new ExprId(tn.B);
                            allowEagerReduce = false;
                            continue;
                        }
                        expectedTypeVal = Eval(piExpr, piEnv, piSub);
                        hasPi = false;
                    }

#if DIESIS_V5
                    if (tn.LooseBVars == 0 && subId == ValueStore.EmptySub
#else
                    if ((tn.LooseBVars == 0 || _store.MayHaveCheckedOpen(term))
#endif
                        && TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
                    {
                        if (cachedLamType != expectedTypeVal && !IsDefEq(cachedLamType, expectedTypeVal))
                            ThrowMismatch(mismatchMessage, argIndex);
                        return;
                    }

                    uint expW = IsForallKind(_store.Nodes[expectedTypeVal].Kind)
                        ? expectedTypeVal
                        : Whnf(expectedTypeVal);
                    ref readonly ValNode expNode = ref _store.Nodes[expW];
                    ValKind expKind = expNode.Kind;
                    if (IsForallKind(expKind))
                    {
                        bool isConst = expKind == ValKind.ForallConst;
                        uint expDom = isConst ? expNode.A : _store.BinderWord(expW);
                        uint nextExp = isConst ? expNode.B : 0;
                        ExprId domExpr = new ExprId(tn.A);
                        uint domVal = EvaluateDomain(domExpr, envId, subId, true);
                        if (domVal != expDom && !IsDefEq(domVal, expDom))
                            ThrowMismatch(mismatchMessage, argIndex);

                        uint loc = OpenLocal(domVal);
                        uint nextEnv = _store.EnvPush(envId, loc);
                        if (isConst)
                        {
                            expectedTypeVal = nextExp;
                        }
                        else if (expKind == ValKind.Forall)
                        {
                            ref readonly ValNode curExp = ref _store.Nodes[expW];
                            hasPi = true;
                            piExpr = new ExprId(curExp.A);
                            piEnv = curExp.B == envId ? nextEnv : _store.EnvPush(curExp.B, loc);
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
                    if (IsForallKind(_store.Nodes[expW].Kind))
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
                        envId = _store.EnvPush(envId, loc);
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

    private const int WrapperCacheMask = 255;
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
        ref readonly Node node = ref _a[body];
        if (binders == 0 || node.Tag != ExprKind.BVar || node.A >= (uint)binders) return 0;
        pick = binders - 1 - (int)node.A;
        return binders;
    }

    // Keep conversion and its exception handler off the binder loop's stack.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ConvertArgument(uint actual, uint expected, ExprId expression, int index)
    {
        if (actual == expected) return;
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
        ref readonly Node node = ref _a[term];
        if (node.Tag != ExprKind.App) return false;
        ref readonly Node head = ref _a[new ExprId(node.C)];
        if (head.Tag != ExprKind.Const || new NameId((int)head.A) != eager) return false;
        ref readonly Node fn = ref _a[new ExprId(node.A)];
        return fn.Tag == ExprKind.App && fn.A == node.C;
    }

#if DIESIS_V4
    // A domain needs a sort judgment and its value. Keep the handle returned
    // by verification across reduction, even if the graph moves in between.
    private uint EvaluateDomain(ExprId expr, uint env, uint sub, bool check)
    {
        ref readonly Node node = ref _a[expr];
#if DIESIS_V5
        if (node.Tag == ExprKind.BVar)
        {
            CountStep();
            uint val = _store.EnvLookup(env, node.A);
            if (check)
            {
                uint ty = TypeOf(val);
                ref readonly ValNode tn = ref _store.Nodes[ty];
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
        if (check && node.Tag == ExprKind.App && node.LooseBVars != 0)
        {
#if DIESIS_V5
            BurnOnly();
            uint type = sub == ValueStore.EmptySub
                ? VerifyOpenAppDemandOut(expr, in node, env)
                : VerifyClosureOut(expr, in node, env, sub, demand: true);
            int child = _outClosure;
            uint available = _outVal;
            LevelId lvl = SortLevel(type);
            uint val;
            if (available != ValueStore.DummyVal)
            {
                CountStep();
                val = available;
            }
            else
            {
                val = ForceApplication(child, expr, env, sub);
            }
            _outLevel = lvl;
            return val;
#else
            Burn();
            uint type = VerifyClosure(expr, in node, env, sub, out int child, demand: true);
            uint sort = Whnf(type);
            if (_store.Nodes[sort].Kind != ValKind.Sort)
                throw new TypeCheckException("Expected a type.");
            LevelId lvl = new LevelId((int)_store.Nodes[sort].A);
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
        uint forced = _store.Graph[child].ValuePlusOne;
#if DIESIS_V5
        return forced == 0 ? EvalApp(expr, in _a[expr], env, sub, child) : forced - 1;
#else
        return forced == 0 ? EvalCompound(expr, in _a[expr], env, sub, child) : forced - 1;
#endif
    }
#endif

#if DIESIS_V5
    // The level of a type that is a sort, or reduces to one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LevelId SortLevel(uint type)
    {
        ref readonly ValNode node = ref _store.Nodes[type];
        return node.Kind == ValKind.Sort ? new LevelId((int)node.A) : ReducedSortLevel(type);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private LevelId ReducedSortLevel(uint type)
    {
        // Reduction can move the table, so the node is read afterwards.
        uint sort = Whnf(type);
        ref readonly ValNode node = ref _store.Nodes[sort];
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
        ref readonly ValNode n = ref _store.Nodes[ty];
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
        uint cached = _store.Memos[val].TypePlus1;
        return cached != 0 ? cached - 1 : TypeOfUnknown(val);
    }

    private uint TypeOfUnknown(uint val)
    {
#else
    private uint TypeOf(uint val)
    {
        uint cached = _store.Memos[val].TypePlus1;
        if (cached != 0) return cached - 1;

#endif
        uint res = TypeOfCore(val);
        if (!_absentRead) _store.Memos[val].TypePlus1 = res + 1;
        return res;
    }

    private uint TypeOfCore(uint val)
    {
        Burn();
        ref readonly ValNode n = ref _store.Nodes[val];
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
                LiteralValue lit = _store.RefLiterals[(int)n.A];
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
                if (_store.LevelListLen[n.B] != info.LevelParams.Length)
#if DIESIS_V5
                    ThrowUniverseArity(info, _store.LevelListLen[n.B]);
#else
                    throw new TypeCheckException(
                        $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {_store.LevelListLen[n.B]}.");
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
                    uint cod = Infer(bodyExpr, _store.EnvPush(lamEnv, ValueStore.DummyVal), lamSub, checkMode: false);
                    return _store.MkForallConst(domVal, cod);
                }

                uint bodyEnv = TrimEnvForBinderBody(lamEnv, bodyExpr);
                uint bodySub = (_a.Flags(bodyExpr) & ExprTraits.HasLevelParam) != 0 ? lamSub : ValueStore.EmptySub;
                return _store.MkForallLam(domVal, bodyExpr, bodyEnv, bodySub, (_a.Flags(bodyExpr) & NamesVariable) != 0);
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
                uint domVal = _store.BinderWord(val);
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
                if (_store.Nodes[n.A].Kind == ValKind.NeuConst)
                    headType = ConstantSpineType(n.A, _store.SpinePool.AsSpan(spineStart, spineLen), out consumed);
                else
#endif
                    headType = TypeOf(n.A);
                for (int i = consumed; i < spineLen; i++)
                {
                    headType = Whnf(headType);
                    if (!IsForallKind(_store.Nodes[headType].Kind))
#if DIESIS_V5
                        ThrowNotFunction(i);
#else
                        throw new TypeCheckException($"Applied a term of non-function type at argument {i}.");
#endif
                    headType = InstForall(headType, _store.SpinePool[spineStart + i]);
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
        ref readonly ValNode node = ref _store.Nodes[head];
        ConstantInfo info = RequireConstant(new NameId((int)node.A));
        uint levels = node.B;
        consumed = 0;
        if (_store.LevelListLen[levels] != info.LevelParams.Length)
            return TypeOf(head);

        ExprId tail = info.Type;
#if DIESIS_V5
        if (_a.Kind(tail) == ExprKind.ForallE)
        {
            int teleIndex = GetOrCompileTelescope(tail);
            ref readonly TelescopeHeader tele = ref _telescopes[teleIndex];
            int arity = tele.Arity;
            if (args.Length >= arity && tele.RetTag != (byte)ExprKind.ForallE)
            {
                consumed = arity;
                _traverseSteps += arity;
                if (_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
                uint teleSub = (_a.Flags(tele.RetExpr) & ExprTraits.HasLevelParam) != 0
                    ? _store.InternSubForConst(info.Name, info.LevelParams, levels)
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
            ? _store.InternSubForConst(info.Name, info.LevelParams, levels)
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
        ref readonly ValNode n = ref _store.Nodes[s];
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
        if (_store.TryGetTypeFact(typeVal, ValueStore.PropFact, out bool known)) return known;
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
        if (complete && !outerAbsent) _store.PutTypeFact(typeVal, ValueStore.PropFact, result);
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
                    ref readonly ValNode n = ref _store.Nodes[cur];
                    if (n.Kind == ValKind.ForallConst)
                    {
                        cur = n.B;
                        continue;
                    }
                    if (n.Kind is ValKind.Forall or ValKind.ForallLam)
                    {
                        uint loc = OpenLocal(_store.BinderWord(cur));
                        cur = InstForall(cur, loc);
                        continue;
                    }
                    break;
                }

                uint s = Whnf(TypeOf(cur));
                ref readonly ValNode sn = ref _store.Nodes[s];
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
        ref readonly ValNode tn = ref _store.Nodes[targetType];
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

        ref readonly ValNode hn = ref _store.Nodes[head];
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
        if (_store.LevelListLen[structLevels] != ctor.LevelParams.Length)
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
                pEnv = _store.EnvPush(pEnv, _store.SpinePool[spineStart + i]);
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
                pEnv = _store.EnvPush(pEnv, _store.MkProj(structName, j, targetVal));
                fieldBinder = _a.BindingBody(fieldBinder);
            }

            if (_a.Kind(fieldBinder) != ExprKind.ForallE)
#if DIESIS_V5
                ThrowNoField(fieldIdx);
#else
                throw new TypeCheckException($"the structure has no field {fieldIdx}");
#endif

            uint ctorSub = _store.InternSub(ctor.LevelParams, structLevels);
            return Eval(_a.BindingDomain(fieldBinder), pEnv, ctorSub);
        }

        uint ctorType = GetConstType(ctor, structLevels);
        for (int i = 0; i < meta.NumParams; i++)
        {
            uint w = Whnf(ctorType);
            if (!IsForallKind(_store.Nodes[w].Kind))
                throw new TypeCheckException("the constructor has fewer parameters than declared");
            ctorType = InstForall(w, _store.SpinePool[spineStart + i]);
        }

        for (uint j = 0; j < fieldIdx; j++)
        {
            uint w = Whnf(ctorType);
            if (!IsForallKind(_store.Nodes[w].Kind))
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
                ctorType = InstForall(w, _store.MkProj(structName, j, targetVal));
            }
            else
            {
                ctorType = InstForall(w, ValueStore.DummyVal);
            }
        }

        uint fieldPi = Whnf(ctorType);
        if (!IsForallKind(_store.Nodes[fieldPi].Kind))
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
