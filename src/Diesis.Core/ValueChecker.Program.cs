// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V2
using System;
using System.Diagnostics;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

namespace Diesis;

internal sealed partial class ValueChecker
{
    // Link a constant application to its telescope once for a checked
    // universe context. The syntax programs below are store independent,
    // but this link includes a substitution id, so only the owning main
    // store can use it. A hit still performs the current visibility read.
    private struct CallLink
    {
        internal uint Generation, Expr, Parameters, Sub;
#if DIESIS_V5
        internal int Order, TeleIndex;

        // Bits of every universe parameter set this link was validated
        // under, intersected. The parameters its levels mention all lie
        // in each of those sets, so they lie in this mask as well.
        internal ulong Proven;
#endif
    }

    private uint _generation = 1;

#if DIESIS_V5
    // The generation of the slots while an ordinary check runs on the main store, and zero
    // while levels need not be declared or a scratch store is in use. No slot is ever
    // written with zero, and no expression has the id zero that an empty slot has.
    private uint _linkGeneration = 1;

    // The generation of the slots on the main store, and zero on a scratch store, which
    // numbers its values on its own. One comparison then asks for both.
    private uint _mainGeneration = 1;

    // The bound of a run without any limit in the same case, and below every bound otherwise.
    private long _stageLimit = TypeChecker.NoLimit;

    // Called wherever one of the three values read here changes.
    private void RefreshOrdinary()
    {
        bool ordinary = _checkDeclaredLevels && _scratchDepth == 0;
        _linkGeneration = ordinary ? _generation : 0;
        _mainGeneration = _scratchDepth == 0 ? _generation : 0;
        _stageLimit = ordinary ? TypeChecker.NoLimit : -1;
    }
#endif
#if DIESIS_V5
    private readonly CallLink[] _links;
#else
    private readonly CallLink[] _links = new CallLink[4096];
#endif

#if DIESIS_V5
    // Operand tag layout in TelescopeBinder.Operand:
    //   0 .. AppDomainBase - 1            : BVar register index, always that of an earlier binder
    //   AppDomainBase .. PatDomainBase - 1: place in _teleApps, in words (flat App(Const, BVar..))
    //   PatDomainBase .. WrapperDomainBase - 1  : root index into _telePats (compiled pattern tree)
    //   WrapperDomainBase .. AppGeneralDomain - 1   : index into _teleWrappers (unwrapped domain)
    //   AppGeneralDomain                  : uncompiled App domain (compile on reuse)
    //   AppFallbackDomain                 : uncompilable App domain (still wrapper-eligible)
    //   GeneralDomain                     : uncompiled non-App domain (compile on reuse)
    //   GeneralFallbackDomain             : uncompilable non-App domain
    //   ArrowBVarBase .. +1023            : ForallE(BVar a, BVar b), a in 0..31, b in 1..32
    //   ArrowPropBase .. +31              : ForallE(BVar a, Sort 0), a in 0..31
    //   SortDomain .. SortSuccParamDomain - 1      : Sort of the parameter with this name
    //   SortSuccParamDomain .. SortConstDomain - 1 : Sort of its successor
    //   SortConstDomain .. SortLevelDomain - 1     : Sort of this level, which has no parameter
    //   SortLevelDomain .. MonoDomain - 1          : Sort of this level
    //   MonoDomain .. uint.MaxValue       : Const(operand ^ MonoDomain, [])
    private const uint SortParamDomain = SortDomain;
    private const uint SortSuccParamDomain = SortParamDomain + (1u << 28);
    private const uint SortConstDomain = SortSuccParamDomain + (1u << 28);
    private const uint SortLevelDomain = SortConstDomain + (1u << 28);
    private const uint SortPayloadMask = (1u << 28) - 1u;
    private const uint AppDomainBase = 1u << 28;
    private const uint PatDomainBase = AppDomainBase + (1u << 26);
    private const uint WrapperDomainBase = PatDomainBase + (1u << 26);
    private const uint ArrowPropBase = SortDomain - 32;
    private const uint ArrowBVarBase = ArrowPropBase - 1024;
    private const uint GeneralFallbackDomain = ArrowBVarBase - 1;
    private const uint GeneralSeenLast = GeneralFallbackDomain - 1;
    private const uint GeneralSeenOnce = GeneralSeenLast - 2;
    private const uint GeneralDomain = GeneralSeenOnce - 1;
    private const uint AppFallbackDomain = GeneralDomain - 1;
    private const uint AppSeenLast = AppFallbackDomain - 1;
    private const uint AppSeenOnce = AppSeenLast - 62;
    private const uint AppGeneralDomain = AppSeenOnce - 1;

    // The use at which an application in a domain gets its pattern, 2 to 64. Until then the domain is written
    // out and compared by number. On Mathlib a pattern made at the 14th use was cheaper than one made at the
    // fourth. The number changes the work and no answer. Tests set a lower one to reach the patterns early.
    internal const int ShippedAppPatternUse = 14;
    internal static int FirstAppPatternUse { get; set; } = ShippedAppPatternUse;
    internal int AppPatternUse { get; set; } = FirstAppPatternUse;

    // Syntax-only compiled telescopes for constant types (up to 32 leading
    // ForallE binders matching InferAppSpecialized's stack spine frame).
    // 8 bytes per binder so a typical telescope fits in one cache line.
    // Operand is mutable so general domains can be lazily compiled in-place.
    private struct TelescopeBinder(uint operand, uint domainAndNeed)
    {
        internal uint Operand = operand;
        internal readonly uint DomainAndNeed = domainAndNeed;
        internal ExprId Domain => new(DomainAndNeed & int.MaxValue);
        internal bool NeedsValue => (int)DomainAndNeed < 0;
    }

    // Precompiled App(Const, BVar...) domain metadata, allocated only for
    // binders whose domain matches ApplicationCode.
    private readonly struct TelescopeApp
    {
        internal readonly ExprId Head;
        // bits 0..29: NameId, bit 30: HasLevelParam, bit 31: zero levels (monomorphic)
        internal readonly uint HeadNameAndFlags;
        internal readonly ulong Operands;
        internal readonly uint SrcListId;
        internal readonly byte Arity;
        internal readonly byte MaxOffset;

        internal TelescopeApp(ExprId head, uint headNameAndFlags, ulong operands, uint srcListId)
        {
            Head = head;
            HeadNameAndFlags = headNameAndFlags;
            Operands = operands;
            SrcListId = srcListId;
            Arity = (byte)(sizeof(ulong) - (BitOperations.LeadingZeroCount(operands) >> 3));
            byte maxOff = 0;
            for (ulong o = operands; o != 0; o >>= 8)
            {
                byte off = (byte)o;
                if (off > maxOff) maxOff = off;
            }
            MaxOffset = maxOff;
        }
    }

    // Compiled top-down pattern tree for general App / Arrow / Proj domains.
    // Bounded to MaxTelePatNodes per domain so matching is O(1) even on DAGs.
    private const int MaxTelePatNodes = 24;

    private enum TelePatKind : byte
    {
        BVar = 0,
        MonoConst = 1,
        PolyConst = 2,
        Sort = 3,
        Lit = 4,
        Closed = 5,
        AppConst = 6,
        AppBVar = 7,
        Arrow = 8,
        Proj = 9,
        ExprFallback = 10,
    }

    private readonly struct TelePatNode(TelePatKind kind, byte aux, ushort extra, uint a, uint b, uint c)
    {
        internal readonly TelePatKind Kind = kind;
        internal readonly byte Aux = aux;
        internal readonly ushort Extra = extra;
        internal readonly uint A = a;
        internal readonly uint B = b;
        internal readonly uint C = c;
    }

    // Precompiled wrapper domain (outParam, semiOutParam, optParam, autoParam, etc.).
    // Soundness is re-checked on every hit via _wrapperSlots + FindConstant.
    private readonly struct TeleWrapper(int nameRaw, int arity, int pick, uint innerOperand, ExprId headExpr, ExprId innerExpr)
    {
        internal readonly int NameRaw = nameRaw;
        internal readonly int Arity = arity;
        internal readonly int Pick = pick;
        internal readonly uint InnerOperand = innerOperand;
        internal readonly ExprId HeadExpr = headExpr;
        internal readonly ExprId InnerExpr = innerExpr;
    }

    private struct TelescopeHeader
    {
        internal readonly ExprId RootPi;
        internal readonly ExprId RetExpr;
        internal readonly ExprId RetAppHead;
        internal readonly ulong RetAppOperands;
        internal readonly int Start;
        // Rewritten only when the index is rebuilt.
        internal int Previous;
        // For BVar/Sort: node.A payload. For compiled fallback RetExpr:
        // 0 = unseen, uint.MaxValue - 1 = seen once, uint.MaxValue = uncompilable, > 0 = _telePlans index.
        internal uint RetPayload;
        internal readonly ushort Arity;
        internal readonly byte RetTag;
        internal readonly byte RetAppMaxOffset;

        internal TelescopeHeader(
            ExprId rootPi,
            ExprId retExpr,
            ExprId retAppHead,
            ulong retAppOperands,
            int start,
            int previous,
            uint retPayload,
            ushort arity,
            byte retTag,
            byte retAppMaxOffset = 0)
        {
            RootPi = rootPi;
            RetExpr = retExpr;
            RetAppHead = retAppHead;
            RetAppOperands = retAppOperands;
            Start = start;
            Previous = previous;
            RetPayload = retPayload;
            Arity = arity;
            RetTag = retTag;
            RetAppMaxOffset = retAppMaxOffset;
        }
    }

    private const uint RetPlanSeen1 = uint.MaxValue - 3;
    private const uint RetPlanSeen3 = uint.MaxValue - 1;
    private const uint RetPlanUncompilable = uint.MaxValue;
    private const ulong RevPlanTag = 1UL << 63;
    private const ulong RevPlanSeen1 = RevPlanTag | (uint.MaxValue - 3);
    private const ulong RevPlanSeen2 = RevPlanTag | (uint.MaxValue - 2);
    private const ulong RevPlanSeen3 = RevPlanTag | (uint.MaxValue - 1);
    private const ulong RevPlanUncompilable = RevPlanTag | uint.MaxValue;
    // Beside the number of a plan that applies several functions to one argument each. Its run
    // leaves nothing behind, and such a function can be another one of this kind. Run for a call,
    // it would multiply the work at every level, so a call is evaluated by the way that remembers.
    private const ulong RevPlanBranches = 1UL << 32;
    private const byte RetTagAppBVar1 = 128;
    private const byte RetTagAppBVar2 = 129;

    // Flattened linear DAG program for telescope expression evaluation.
    // Unified signed sbyte slot encoding relative to origin = &regs[minRegs]:
    //   0..63   (0x00..0x3F, sbyte >= 0): temp register index (origin[slot]);
    //   0x7F    (127)                   : unbound local sentinel during compile;
    //   0x80..0xFF (sbyte -128..-1)     : BVar register i = ~((int)(sbyte)slot) (origin[-1 - i]).
    private const int TeleTempBase = 128;
    private const byte UnboundLocalSlot = 0x7F;
    private const int MaxTelePlanTemps = 64;
    // A slot is one byte. Those from TeleTempBase on are registers, and
    // UnboundLocalSlot names none, so this many are left for temporaries.
    private const int MaxPlanOps = UnboundLocalSlot;
    private const byte TeleFlagMono = 0x80;
    private const byte TeleFlagHasLevelParam = 0x40;
    private const byte TeleArityMask = 0x3F;

    private enum TeleOpKind : byte
    {
        AppConst1 = 0,
        AppConst2 = 1,
        AppConst3 = 2,
        AppConst4 = 3,
        AppConst5 = 4,
        AppConstN = 5,
        AppVal1 = 6,
        AppVal2 = 7,
        AppValN = 8,
        MonoConst = 9,
        PolyConst = 10,
        Sort = 11,
        Lit = 12,
        Closed = 13,
        Proj = 14,
        ForallConst = 15,
        ForallDep = 16,
        Lam = 17,

        // Added to one of the first six: the head has levels but no parameter, or no levels at all.
        // Nothing added is a head with a level parameter, as most are.
        FixedHead = 32,
        MonoHead = 96,
        Without = 31,
    }

    private readonly struct TeleOp(TeleOpKind kind, byte dst, byte arityOrFlags, byte arg0, uint a, uint b)
    {
        internal readonly TeleOpKind Kind = kind;
        // The last operation of a plan has the sign bit too.
        internal readonly sbyte Target = (sbyte)dst;
        internal byte Dst => (byte)(Target & 0x7F);
        internal readonly byte ArityOrFlags = arityOrFlags;
        internal readonly byte Arg0 = arg0;
        internal readonly uint A = a;
        internal readonly uint B = b;

        internal TeleOp AsLast() => new(Kind, (byte)(Dst | 0x80), ArityOrFlags, Arg0, A, B);
    }

    private readonly struct TelePlan(int opStart, byte opCount, byte minRegs, byte resultSlot)
    {
        internal readonly int OpStart = opStart;
        internal readonly byte OpCount = opCount;
        // Few enough registers, and the last operation gives the result. Any other
        // result slot belongs to a let binding whose body is a variable or a shared term.
        internal readonly bool Short = minRegs + opCount <= 32 && resultSlot == opCount - 1;
        internal readonly byte MinRegs = minRegs;
        internal readonly byte ResultSlot = resultSlot;
    }

    [InlineArray(32)]
    private struct PlanRegisters
    {
        private uint _first;
    }

    [InlineArray(MaxTelePlanTemps)]
    private struct PlanTemps64
    {
        private uint _first;
    }

    [InlineArray(MaxTelePlanTemps)]
    private struct Seen64
    {
        private ulong _first;
    }

    [InlineArray(16)]
    private struct LocalSlots16
    {
        private byte _first;
    }

    // A power of two. Surviving rollbacks lets the table outgrow one
    // session, so the index doubles to keep the chains short.
    private int[] _teleIndex;

    /// <summary>How many telescopes this checker has compiled, including any it later dropped.</summary>
    internal long TelescopesCompiled { get; private set; }
    internal int TelescopeIndexSize => _teleIndex.Length;
    private TelescopeHeader[] _telescopes;

    // A telescope's number counts the words of eight bytes before its header: 0, 5, 10 and so on, as
    // those of terms and values do. So its address needs no multiplication.
    private const int HeaderStep = 5;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref TelescopeHeader HeaderAt(nint number)
    {
        Debug.Assert(number % HeaderStep == 0 && (nuint)(number / HeaderStep) < (uint)_telescopes.Length, "Not the number of a telescope.");
        return ref Table.AfterWords(ref Table.Before(in _telescopes), number);
    }

    private int _telescopeCount;
    private TelescopeBinder[] _teleBinders;
    private int _teleBinderCount;
    private TelescopeApp[] _teleApps;

    // An entry has three words of eight bytes, and an operand counts words, so its address needs no multiplication.
    private const uint AppStep = 3;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly TelescopeApp TelescopeAppAt(nuint operand)
    {
        Debug.Assert((operand - AppDomainBase) % AppStep == 0 && (operand - AppDomainBase) / AppStep < (uint)_teleAppCount, "Not the operand of an application.");
        return ref Table.AfterWords(ref Table.Before(in _teleApps), (nint)operand - (nint)AppDomainBase);
    }

    private int _teleAppCount;
    private TelePatNode[] _telePats;
    private int _telePatCount;
    private TeleWrapper[] _teleWrappers = new TeleWrapper[512];
    private int _teleWrapperCount;
    private TelePlan[] _telePlans;
    private int _telePlanCount;
    private TeleOp[] _teleOps;
    private int _teleOpCount;
    private byte[] _teleArgOps = new byte[8192];
    private int _teleArgOpCount;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalTelescopeReturn(int teleIndex, ReadOnlySpan<uint> revEnv, uint piSub, uint revEpoch)
    {
        ref readonly TelescopeHeader tele = ref HeaderAt(teleIndex);
        byte retTag = tele.RetTag;
        if (retTag == (byte)ExprKind.BVar)
        {
            CountStep();
            uint p = tele.RetPayload;
            return p >= (uint)revEnv.Length ? LooseArgument(p) : revEnv[revEnv.Length - 1 - (int)p];
        }
        if (retTag == (byte)ExprKind.Sort)
        {
            CountStep();
            uint lvl = tele.RetPayload;
            return lvl == 0
                ? PropVal()
                : MkSort(EvalLevel(new LevelId((int)lvl), piSub));
        }
        return EvalTelescopeReturnCompound(teleIndex, revEnv, piSub, revEpoch);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalTelescopeReturnGatherSlow(ExprId head, ulong retOps, ReadOnlySpan<uint> revEnv, uint piSub)
        => Gather<RegisterOperand>(new ApplicationCode(0, head, retOps), ValueStore.EmptyEnv, piSub, revEnv);

    // Over 100 bytes of IL and ends in a call: omitting NoInlining permits tail calls.
    private uint EvalTelescopeReturnBVar1(uint packed, ReadOnlySpan<uint> revEnv)
    {
        uint headReg = packed & 0xFFFFu;
        uint arg0Reg = packed >> 16;
        if (headReg >= (uint)revEnv.Length) return LooseArgument(headReg);
        if (arg0Reg >= (uint)revEnv.Length) return LooseArgument(arg0Reg);
        CountStep();
        CountStep();
        uint headVal = revEnv[revEnv.Length - 1 - (int)headReg];
        uint a0 = revEnv[revEnv.Length - 1 - (int)arg0Reg];
        if (base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            Burn();
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
            return EvalSingleBind(bodyExpr, lam.B, lam.C, a0);
        }
        return base.MkApp1(headVal, a0);
    }

    // Over 100 bytes of IL and every path ends in a call: omitting NoInlining permits tail jumps.
    private uint EvalTelescopeReturnCompound(int teleIndex, ReadOnlySpan<uint> revEnv, uint piSub, uint revEpoch)
    {
        ref TelescopeHeader tele = ref HeaderAt(teleIndex);
        ulong retOps = tele.RetAppOperands;
        if (retOps != 0)
        {
            uint headInfo = tele.RetPayload;
            if (headInfo != 0 && tele.RetAppMaxOffset <= (uint)revEnv.Length)
                return GatherRetApp(tele.RetAppHead, headInfo, retOps, revEnv, piSub);
            return EvalTelescopeReturnGatherSlow(tele.RetAppHead, retOps, revEnv, piSub);
        }
        byte retTag = tele.RetTag;
        if (retTag < RetTagAppBVar1 && retTag != (byte)ExprKind.Const)
        {
            uint planIdx = tele.RetPayload;
            if (planIdx - 1u < RetPlanSeen1 - 1u)
                return ExecTelePlan(in _telePlans[planIdx], tele.RetExpr, revEnv, piSub, revEpoch);
            return EvalTelescopeReturnSlow(teleIndex, revEnv, piSub, revEpoch);
        }
        if (retTag == RetTagAppBVar1)
            return EvalTelescopeReturnBVar1(tele.RetPayload, revEnv);
        if (retTag == (byte)ExprKind.Const)
        {
            CountStep();
            return EvalConst(tele.RetExpr, in TermAt(tele.RetExpr), piSub);
        }
        {
            uint packed = tele.RetPayload;
            uint headReg = packed & 0xFFu;
            uint arg0Reg = (packed >> 8) & 0xFFu;
            uint arg1Reg = (packed >> 16) & 0xFFu;
            uint len = (uint)revEnv.Length;
            if (headReg >= len || arg0Reg >= len || arg1Reg >= len)
                return LooseArgument(Math.Max(headReg, Math.Max(arg0Reg, arg1Reg)));
            CountStep();
            CountStep();
            CountStep();
            uint headVal = revEnv[(int)(len - 1 - headReg)];
            uint a0 = revEnv[(int)(len - 1 - arg0Reg)];
            uint a1 = revEnv[(int)(len - 1 - arg1Reg)];
            return base.ValueAt(headVal).Kind == ValKind.Lam
                ? ApplyPlanVal2(headVal, a0, a1)
                : base.MkApp2(headVal, a0, a1);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalTelescopeReturnSlow(int teleIndex, ReadOnlySpan<uint> revEnv, uint piSub, uint revEpoch)
    {
        ref TelescopeHeader tele = ref HeaderAt(teleIndex);
        ExprId retExpr = tele.RetExpr;
        uint planIdx = tele.RetPayload;
        // Compiling and running the plan costs about as much as one
        // interpreted evaluation, so the first use already compiles.
        if (planIdx != RetPlanUncompilable)
        {
            int compiled = TryCompileExprPlan(retExpr);
            uint stored = compiled > 0 ? (uint)compiled : RetPlanUncompilable;
            HeaderAt(teleIndex).RetPayload = stored;
            if (compiled > 0)
                return ExecTelePlan(in _telePlans[compiled], retExpr, revEnv, piSub, revEpoch);
        }
        if (revEpoch == 0) revEpoch = NextRevEpoch();
        return EvalRev(retExpr, revEnv, piSub, revEpoch);
    }

    // A loaded term has loaded parts only, so one test of the root lets the
    // compiler read all its nodes from the loaded array.
    private readonly struct LoadedPlan { }
    private readonly struct AnyPlan { }

    private ref struct PlanCompiler
    {
        internal ref TermUnit Loaded;
        internal ExprArena Arena;
        // The operations of this plan. Operation i writes temporary i.
        internal ref TeleOp Ops;
        // The term behind each temporary, for shared subterms.
        internal ref ulong Seen;
        // The temporary made last for each place of the filter, then for each temporary the one made
        // before it for the same place.
        internal ref byte SeenLast;
        // Operands that still have to be compiled, a stack over all levels.
        internal ref uint Waiting;
        internal ulong SeenBloom;
        internal int WaitingTop;
        internal int TempCount;
        internal int LetCount;
        internal bool Failed;
        internal LocalSlots16 LocalSlots;
    }

    // At most 32 operands wait on each of the levels 0 to 31.
    private const int PlanDepth = 32;
    private const int PlanArity = 32;
    private readonly uint[] _planWaiting = new uint[PlanDepth * PlanArity];
    private readonly ulong[] _planSeen = new ulong[TeleTempBase];
    private const int SeenPlaces = 64;
    private readonly byte[] _planSeenLast = new byte[SeenPlaces + TeleTempBase];
    private uint[] _planTempBuf = new uint[1024];
    private int _planTempTop;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowPlanTempBuf(int needed)
    {
        int next = _planTempBuf.Length * 2;
        while (next < needed) next *= 2;
        _planTempBuf = LargePages.NewArray<uint>(next);
    }

    // A plan depends only on the syntax below its root. The telescope,
    // unfolding and application slots that own a plan id are direct mapped
    // and lose it to unrelated expressions. Remember the outcome for each
    // permanent root, a refusal included, so a returning expression is not
    // compiled again. Entries hold syntax ids, are recorded like every other
    // code id and are pruned or cleared with the plans.
    private struct PlanMemo
    {
        internal uint Expr;
        internal int Plan;
    }

    private PlanMemo[] _planMemo;

    private const int PatternRefused = -1;
    private PlanMemo[] _patternMemo;

    private int TryCompileExprPlan(ExprId rootExpr)
    {
        bool permanent = rootExpr.Value < (uint)_a.ScratchStart;
        ref PlanMemo memo = ref _planMemo[rootExpr.Value & (uint)(_planMemo.Length - 1)];
        if (permanent && memo.Plan != 0 && memo.Expr == rootExpr.Value)
            return memo.Plan;
        int compiled = CompileExprPlan(rootExpr);
        if (permanent)
        {
            RecordCodeId(rootExpr);
            memo = new PlanMemo { Expr = rootExpr.Value, Plan = compiled };
        }
        return compiled;
    }

    // Closure evaluation counts its misses by expression. One that keeps
    // returning in new environments runs as a plan, which hands evaluated
    // operands straight to the interner instead of looking up a closure for
    // every nested application. Any slot may be lost to another expression.
    private struct EnvPlan
    {
        internal uint Expr;
        // Positive is a plan, negative counts the misses still to come.
        internal int State;
    }

    private const int EnvPlanMisses = 6;
    private const int EnvPlanRefused = int.MinValue;
    private const int EnvPlanWidth = 64;
    private const int NarrowEnvPlanWidth = 32;
    private readonly EnvPlan[] _envPlans;

    // Most plans fit in this one, and the frame of a call is set to zero at every entry.
    [InlineArray(NarrowEnvPlanWidth)]
    private struct NarrowEnvPlanRegisters
    {
        private uint _first;
    }

    [InlineArray(EnvPlanWidth)]
    private struct EnvPlanRegisters
    {
        private uint _first;
    }

    // Compilation is rare, so the caller keeps nothing for it, the place included.
    // The plan runs at once, as many a term does not come back. Its value is kept
    // like that of any other run, or DummyVal says that it cannot run here.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint RunNewEnvPlan(ExprId expr, in Node node, uint envId, uint sub, int closure)
    {
        FillEnvPlan(expr, in node);
        int id = _envPlans[expr.Value & _mask18].State;
        uint value = id > 0 ? TryRunEnvPlan(id, envId, sub) : ValueStore.DummyVal;
        if (value == ValueStore.DummyVal) return value;
        if (closure < 0) KeepSubstitutedApp(~closure, expr, in node, envId, sub, value);
        else base.ForceClosure(closure, value);
        return value;
    }

    private void FillEnvPlan(ExprId expr, in Node node)
    {
        ref EnvPlan plan = ref _envPlans[expr.Value & _mask18];
        // Compilation can throw at the stack limit. A count left at zero
        // would reach one on the next visit and name an unrelated plan.
        plan.State = EnvPlanRefused;
        plan.State = CompileEnvPlan(expr, in node);
    }

    private int CompileEnvPlan(ExprId expr, in Node node)
    {
        // A scratch id can name another term later.
        if (expr.Value >= (uint)_a.ScratchStart || _a.Kind(new ExprId(node.C)) != ExprKind.Const) return EnvPlanRefused;
        int id = TryCompileExprPlan(expr);
        if (id <= 0) return EnvPlanRefused;
        TelePlan plan = _telePlans[id];
        // Its root is an application, so the last operation gives the result.
        if (plan.MinRegs + plan.OpCount > EnvPlanWidth || plan.ResultSlot != plan.OpCount - 1) return EnvPlanRefused;
        return id;
    }

    // The value, or DummyVal when the plan cannot run here.
    // Copy the bindings before anything runs. A nested evaluation can move
    // both the flat view and the environment pool.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint TryRunEnvPlan(int id, uint envId, uint sub)
    {
        // A compiled operation and an ordinary traversal can charge different
        // step counts. Keep the original path for explicit traversal limits.
        if (_maxTraverseSteps != TypeChecker.NoLimit) return ValueStore.DummyVal;
        TelePlan plan = Unsafe.Add(ref Table.First(in _telePlans), (nint)id);
        nint count = plan.MinRegs;
        if (count + plan.OpCount > NarrowEnvPlanWidth) return TryRunWideEnvPlan(in plan, envId, sub);
        Unsafe.SkipInit(out NarrowEnvPlanRegisters registers);
        ref uint first = ref Unsafe.As<NarrowEnvPlanRegisters, uint>(ref registers);
        if (!base.TryReadBindings(envId, ref first, (int)count, NarrowEnvPlanWidth)) return ValueStore.DummyVal;
        _traverseSteps += plan.OpCount;
        return ExecTelePlanUnified(in plan, sub, ref Unsafe.Add(ref first, count));
    }

    // The same for a plan that needs the full width. The caller has looked at the limit.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint TryRunWideEnvPlan(in TelePlan plan, uint envId, uint sub)
    {
        int count = plan.MinRegs;
        Unsafe.SkipInit(out EnvPlanRegisters registers);
        ref uint first = ref Unsafe.As<EnvPlanRegisters, uint>(ref registers);
        if (!base.TryReadBindings(envId, ref first, count, EnvPlanWidth)) return ValueStore.DummyVal;
        _traverseSteps += plan.OpCount;
        return ExecTelePlanUnified(in plan, sub, ref Unsafe.Add(ref first, count));
    }

    private int CompileExprPlan(ExprId rootExpr)
    {
        // Every variable a plan reads needs a register.
        uint registers = TermAt(rootExpr).Loose;
        if (registers > TeleTempBase) return -1;
        CodeStore<TeleOp>? shared = SharedCodeFor(rootExpr)?.Plans;
        if (shared is not null && shared.TryFind(rootExpr.Value, out ReadOnlySpan<TeleOp> known)) return AdoptPlan(known);
        // The compiler goes at most PlanDepth levels down, in small frames.
        EnsureStack();
        if (_teleOps.Length - _teleOpCount < MaxPlanOps)
            RetireThen(ref _teleOps, _teleOps.Length * 2);
        int savedArgs = _teleArgOpCount;
        PlanCompiler c = default;
        c.Arena = _a;
        c.Ops = ref _teleOps[_teleOpCount];
        c.Seen = ref Table.First(in _planSeen);
        c.SeenLast = ref Table.First(in _planSeenLast);
        c.Waiting = ref Table.First(in _planWaiting);
        TermUnit[] loaded = LoadedTerms;
        byte resSlot;
        if (rootExpr.Value < (uint)loaded.Length)
        {
            c.Loaded = ref MemoryMarshal.GetArrayDataReference(loaded);
            resSlot = CompilePlanOperand<LoadedPlan>(ref c, rootExpr.Value, 0);
        }
        else
            resSlot = CompilePlanOperand<AnyPlan>(ref c, rootExpr.Value, 0);
        // Nothing is published before this point, so a compile that fails or
        // throws leaves no operation behind.
        if (c.Failed || c.TempCount == 0)
        {
            _teleArgOpCount = savedArgs;
            shared?.Refuse(rootExpr.Value);
            return -1;
        }
        int planId = AddPlan(c.TempCount, (byte)registers, resSlot);
        if (shared is not null) SharePlan(shared, rootExpr.Value, planId, savedArgs);
        return planId;
    }

    // The level of a node packs the number of binders above it into the low
    // byte and its depth into the rest.
    private const int PlanLevel = 1 << 8;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref readonly Node PlanNode<T>(ref TermUnit loaded, ExprArena arena, uint expr) where T : struct
        => ref typeof(T) == typeof(LoadedPlan)
            ? ref TermNodes.At(ref loaded, (nint)expr)
            : ref arena[new ExprId(expr)];

    // The same in two parts, for a walk that reads a few words of each node: a loaded node is addressed
    // anew for each word, as in SpineNode and SpinePart.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref readonly Node OtherPlanNode<T>(ExprArena arena, nuint expr) where T : struct
        => ref typeof(T) == typeof(LoadedPlan) ? ref Unsafe.NullRef<Node>() : ref arena[new ExprId((uint)expr)];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref readonly Node PlanPart<T>(ref TermUnit loaded, nuint expr, in Node node) where T : struct
        => ref typeof(T) == typeof(LoadedPlan) ? ref TermNodes.At(ref loaded, expr) : ref Unsafe.AsRef(in node);

    // The slot of a variable. A let binding in between has one of its own.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static byte PlanVariable(ref PlanCompiler c, uint index, int level)
    {
        uint reg = index - (uint)(byte)level;
        return reg < TeleTempBase ? (byte)~reg : PlanLocal(ref c, index, level);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static byte PlanLocal(ref PlanCompiler c, uint index, int level)
    {
        int shift = (byte)level;
        if (index < (uint)shift)
        {
            byte localSlot = c.LocalSlots[shift - 1 - (int)index];
            if (localSlot != UnboundLocalSlot) return localSlot;
        }
        c.Failed = true;
        return 0;
    }

    // Below a let binding one term can stand for several values, so nothing
    // there is shared.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong PlanKey(uint expr, int level) => expr | ((ulong)(byte)level << 32);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool MaybeSeen(ref PlanCompiler c, uint expr)
        => ((c.SeenBloom >> (int)SeenPlace(expr)) & 1) != 0 && c.LetCount == 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static nint SeenPlace(uint expr) => (nint)((expr * 0x9E3779B1u) >> 26);

    // The temporary that holds the term, or -1. The filter has said that this plan made one for the same
    // place. A link that this plan has not written can lead anywhere, but only to earlier temporaries,
    // so the walk ends, and only the whole key makes a match.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private static int FindSeen(ref PlanCompiler c, uint expr, int level)
    {
        ulong key = PlanKey(expr, level);
        nint at = Unsafe.Add(ref c.SeenLast, SeenPlace(expr));
        while (Unsafe.Add(ref c.Seen, at) != key)
        {
            nint before = Unsafe.Add(ref c.SeenLast, at + SeenPlaces);
            if (before >= at) return -1;
            at = before;
        }
        return (int)at;
    }

    [MethodImpl(NativeCode.Inline)]
    private byte CompilePlanOperand<T>(ref PlanCompiler c, uint expr, int level) where T : struct
    {
        if (level >= (PlanDepth + 1) * PlanLevel)
        {
            c.Failed = true;
            return 0;
        }
        ref readonly Node node = ref PlanNode<T>(ref c.Loaded, c.Arena, expr);
        if (node.Tag == ExprKind.BVar) return PlanVariable(ref c, node.A, level);
        if (MaybeSeen(ref c, expr))
        {
            int known = FindSeen(ref c, expr, level);
            if (known >= 0) return (byte)known;
        }
        return CompilePlanNode<T>(ref c, expr, level);
    }

    // Compiles a term that has no temporary yet. Almost all are
    // applications, so this frame holds the application path only.
    private byte CompilePlanNode<T>(ref PlanCompiler c, uint expr, int level) where T : struct
    {
        ref TermUnit loaded = ref c.Loaded;
        ref readonly Node node = ref PlanNode<T>(ref loaded, c.Arena, expr);
        if (node.Tag != ExprKind.App || (level >= PlanLevel && node.Loose == 0))
            return CompilePlanOther<T>(ref c, expr, level);

        // Every operand lies one level deeper than the limit allows.
        if (level >= PlanDepth * PlanLevel)
        {
            c.Failed = true;
            return 0;
        }

        // Walk from the last argument to the first. A bound variable emits
        // nothing, so take its slot at once. Its byte moves up as earlier
        // arguments arrive, which leaves argument i in byte i. Bit i of the
        // pending mask marks an argument that still has to be compiled, or a
        // local variable. The first of those arrives last, so it ends on top
        // of the stack. The loop calls nothing, so it runs in registers, and its
        // variables are its own: those that live on over the calls below would be
        // written to memory in every round.
        ulong gathered = 0;
        uint open = 0;
        int argCount = 0;
        uint below = (byte)level;
        // An application records the head of its spine, so the loop need not keep the last term.
        uint head = node.C;
        ref uint waiting = ref Unsafe.Add(ref c.Waiting, c.WaitingTop);
        nuint last = node.B, function = node.A;
        while (true)
        {
            ref readonly Node arg = ref OtherPlanNode<T>(c.Arena, last);
            gathered <<= 8;
            open <<= 1;
            argCount++;
            if (PlanPart<T>(ref loaded, last, in arg).Tag == ExprKind.BVar && PlanPart<T>(ref loaded, last, in arg).A - below < TeleTempBase)
                // The low byte is empty and the register is below 128, so this puts its complement there.
                gathered = gathered + byte.MaxValue - (PlanPart<T>(ref loaded, last, in arg).A - below);
            else
            {
                open |= 1;
                waiting = (uint)last;
                waiting = ref Unsafe.Add(ref waiting, 1);
            }
            ref readonly Node next = ref OtherPlanNode<T>(c.Arena, function);
            if (PlanPart<T>(ref loaded, function, in next).Tag != ExprKind.App)
            {
                node = ref PlanNode<T>(ref loaded, c.Arena, (uint)function);
                break;
            }
            last = PlanPart<T>(ref loaded, function, in next).B;
            function = PlanPart<T>(ref loaded, function, in next).A;
            if (argCount == sizeof(ulong)) return CompilePlanWideApp<T>(ref c, expr, level, gathered, open, (uint)last, (uint)function);
        }

        ulong slots = gathered;
        uint pending = open;
        c.WaitingTop += BitOperations.PopCount(pending);
        bool isConst = node.Tag == ExprKind.Const;
        byte headSlot = 0;
        if (!isConst)
        {
            headSlot = CompilePlanOperand<T>(ref c, head, level + PlanLevel);
            if (c.Failed) return 0;
        }
        for (; pending != 0; pending &= pending - 1)
        {
            uint argument = Unsafe.Add(ref c.Waiting, --c.WaitingTop);
            int slot = MaybeSeen(ref c, argument) ? FindSeen(ref c, argument, level) : -1;
            if (slot < 0)
            {
                slot = CompilePlanNode<T>(ref c, argument, level + PlanLevel);
                if (c.Failed) return 0;
            }
            slots |= (ulong)(uint)slot << (BitOperations.TrailingZeroCount(pending) * 8);
        }

        ref TeleOp op = ref AddPlanOp(ref c, expr, level, out byte dst);
        if (c.Failed) return 0;
        if (isConst)
        {
            byte flags = PlanHead(in PlanNode<T>(ref c.Loaded, c.Arena, head), head, out uint payload);
            // AppConst1 to AppConst5 are numbered by arity and keep the
            // first slot apart from the other four.
            op = argCount <= 5
                ? new TeleOp(PlanAppKind(argCount - 1, flags), dst, flags, (byte)slots, payload, (uint)(slots >> 8))
                : new TeleOp(PlanAppKind((int)TeleOpKind.AppConstN, flags), dst, (byte)(flags | argCount), 0, payload, AppendTeleArgOps(slots, argCount));
        }
        else
            op = argCount <= 2
                ? new TeleOp(argCount == 1 ? TeleOpKind.AppVal1 : TeleOpKind.AppVal2, dst, 0, headSlot, 0, (uint)slots)
                : new TeleOp(TeleOpKind.AppValN, dst, (byte)argCount, headSlot, 0, AppendTeleArgOps(slots, argCount));
        return dst;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static TeleOpKind PlanAppKind(int kind, byte flags)
        => (TeleOpKind)(kind | ((flags ^ TeleFlagHasLevelParam) >> 1));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static byte PlanHead(in Node head, uint expr, out uint payload)
    {
        const int scale = TeleFlagHasLevelParam / (int)ExprTraits.HasLevelParam;
        int flags = ((int)head.Flags & (int)ExprTraits.HasLevelParam) * scale;
        payload = expr;
        if (head.B == 0)
        {
            flags |= TeleFlagMono;
            payload = head.A;
        }
        return (byte)flags;
    }

    // More operands than one word holds. The caller has walked over the last eight: it passes their slots,
    // which of them still have to be compiled, the operand before them and the function of that one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private byte CompilePlanWideApp<T>(ref PlanCompiler c, uint expr, int level, ulong slots, uint pending, uint last, uint function) where T : struct
    {
        // Filled from the end, as the walk goes from the last operand to the first.
        Unsafe.SkipInit(out PlanWideSlots buffer);
        ref byte bytes = ref Unsafe.As<PlanWideSlots, byte>(ref buffer);
        nint first = PlanArity - sizeof(ulong);
        Unsafe.WriteUnaligned(ref Unsafe.Add(ref bytes, first), slots);
        uint below = (byte)level;
        ref uint waiting = ref Unsafe.Add(ref c.Waiting, c.WaitingTop + BitOperations.PopCount(pending));
        while (true)
        {
            ref readonly Node arg = ref PlanNode<T>(ref c.Loaded, c.Arena, last);
            pending <<= 1;
            first--;
            if (arg.Tag == ExprKind.BVar && arg.A - below < TeleTempBase)
                Unsafe.Add(ref bytes, first) = (byte)~(arg.A - below);
            else
            {
                pending |= 1;
                waiting = last;
                waiting = ref Unsafe.Add(ref waiting, 1);
            }
            ref readonly Node next = ref PlanNode<T>(ref c.Loaded, c.Arena, function);
            if (next.Tag != ExprKind.App) break;
            last = next.B;
            function = next.A;
            if (first == 0)
            {
                c.Failed = true;
                return 0;
            }
        }

        c.WaitingTop += BitOperations.PopCount(pending);
        bool isConst = PlanNode<T>(ref c.Loaded, c.Arena, function).Tag == ExprKind.Const;
        byte headSlot = 0;
        if (!isConst)
        {
            headSlot = CompilePlanOperand<T>(ref c, function, level + PlanLevel);
            if (c.Failed) return 0;
        }
        for (; pending != 0; pending &= pending - 1)
        {
            uint argument = Unsafe.Add(ref c.Waiting, --c.WaitingTop);
            int slot = MaybeSeen(ref c, argument) ? FindSeen(ref c, argument, level) : -1;
            if (slot < 0)
            {
                slot = CompilePlanNode<T>(ref c, argument, level + PlanLevel);
                if (c.Failed) return 0;
            }
            Unsafe.Add(ref bytes, first + BitOperations.TrailingZeroCount(pending)) = (byte)slot;
        }

        ref TeleOp op = ref AddPlanOp(ref c, expr, level, out byte dst);
        if (c.Failed) return 0;
        int argCount = PlanArity - (int)first;
        uint poolStart = (uint)AppendTeleArgOps(((ReadOnlySpan<byte>)buffer)[(int)first..]);
        if (isConst)
        {
            byte flags = PlanHead(in PlanNode<T>(ref c.Loaded, c.Arena, function), function, out uint payload);
            op = new TeleOp(PlanAppKind((int)TeleOpKind.AppConstN, flags), dst, (byte)(flags | argCount), 0, payload, poolStart);
        }
        else
            op = new TeleOp(TeleOpKind.AppValN, dst, (byte)argCount, headSlot, 0, poolStart);
        return dst;
    }

    [InlineArray(PlanArity)]
    private struct PlanWideSlots
    {
        private byte _first;
    }

    // Leaves, closed subterms and the rarer compound forms.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private byte CompilePlanOther<T>(ref PlanCompiler c, uint expr, int level) where T : struct
    {
        ref readonly Node node = ref PlanNode<T>(ref c.Loaded, c.Arena, expr);
        byte levels = (node.Flags & ExprTraits.HasLevelParam) != 0 ? (byte)1 : (byte)0;
        TeleOpKind kind;
        byte flags = 0, first = 0;
        uint a = expr, b = 0;
        switch (node.Tag)
        {
            case ExprKind.BVar:
                return PlanVariable(ref c, node.A, level);

            case ExprKind.Const:
                kind = TeleOpKind.PolyConst;
                flags = levels;
                if (node.B == 0)
                {
                    kind = TeleOpKind.MonoConst;
                    flags = 0;
                    a = node.A;
                }
                break;

            case ExprKind.Sort:
                kind = TeleOpKind.Sort;
                a = node.A;
                break;

            case ExprKind.Lit:
                kind = TeleOpKind.Lit;
                break;

            // An application gets here only when it is closed. A closed root
            // of one of the other kinds would refer to itself.
            case ExprKind.App:
            case ExprKind.Proj or ExprKind.ForallE when level >= PlanLevel && node.Loose == 0:
                kind = TeleOpKind.Closed;
                flags = levels;
                break;

            case ExprKind.Proj:
                kind = TeleOpKind.Proj;
                first = CompilePlanOperand<T>(ref c, node.C, level + PlanLevel);
                a = node.A;
                b = node.B;
                break;

            case ExprKind.ForallE:
            {
                first = CompilePlanOperand<T>(ref c, node.A, level + PlanLevel);
                if (c.Failed) return 0;
                ref readonly Node body = ref PlanNode<T>(ref c.Loaded, c.Arena, node.B);
                if ((body.Reads & (1 | Node.Far)) == 0)
                {
                    int shift = (byte)level;
                    if (shift >= 16)
                    {
                        c.Failed = true;
                        return 0;
                    }
                    kind = TeleOpKind.ForallConst;
                    c.LocalSlots[shift] = UnboundLocalSlot;
                    a = 0;
                    b = CompilePlanOperand<T>(ref c, node.B, level + PlanLevel + 1);
                    break;
                }
                if ((byte)level != 0)
                {
                    c.Failed = true;
                    return 0;
                }
                kind = TeleOpKind.ForallDep;
                flags = (byte)(((body.Flags & ExprTraits.HasLevelParam) != 0 ? 1 : 0)
                    | ((body.Flags & NamesVariable) != 0 ? 2 : 0));
                a = node.B;
                break;
            }

            case ExprKind.LetE:
            {
                int shift = (byte)level;
                if (shift >= 16)
                {
                    c.Failed = true;
                    return 0;
                }
                byte value = UnboundLocalSlot;
                if ((PlanNode<T>(ref c.Loaded, c.Arena, node.C).Reads & (1 | Node.Far)) != 0)
                {
                    value = CompilePlanOperand<T>(ref c, node.B, level + PlanLevel);
                    if (c.Failed) return 0;
                }
                c.LocalSlots[shift] = value;
                c.LetCount++;
                byte result = CompilePlanOperand<T>(ref c, node.C, level + PlanLevel + 1);
                c.LetCount--;
                return result;
            }

            case ExprKind.Lam when (byte)level == 0:
                kind = TeleOpKind.Lam;
                flags = (byte)(levels | ((node.Flags & NamesVariable) != 0 ? 2 : 0)
                    | (node.Reads is not 0 and < Node.Far && BitOperations.PopCount(node.Reads) <= RevLambdaCaptures ? ReadsFew : 0));
                break;

            default:
                c.Failed = true;
                return 0;
        }
        if (c.Failed) return 0;
        ref TeleOp op = ref AddPlanOp(ref c, expr, level, out byte dst);
        if (c.Failed) return 0;
        op = new TeleOp(kind, dst, flags, first, a, b);
        return dst;
    }

    // The next temporary and the operation that fills it.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref TeleOp AddPlanOp(ref PlanCompiler c, uint expr, int level, out byte dst)
    {
        int index = c.TempCount;
        dst = (byte)index;
        if (index >= MaxPlanOps)
        {
            c.Failed = true;
            return ref c.Ops;
        }
        c.TempCount = index + 1;
        if (c.LetCount == 0)
        {
            Unsafe.Add(ref c.Seen, index) = PlanKey(expr, level);
            nint place = SeenPlace(expr);
            c.SeenBloom |= 1UL << (int)place;
            Unsafe.Add(ref c.SeenLast, index + SeenPlaces) = Unsafe.Add(ref c.SeenLast, place);
            Unsafe.Add(ref c.SeenLast, place) = (byte)index;
        }
        else Unsafe.Add(ref c.Seen, index) = ulong.MaxValue;
        return ref Unsafe.Add(ref c.Ops, index);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AppendTeleArgOps(ReadOnlySpan<byte> args)
    {
        int start = _teleArgOpCount;
        int next = start + args.Length;
        if (next > _teleArgOps.Length)
            RetireThen(ref _teleArgOps, Math.Max(_teleArgOps.Length * 2, next));
        args.CopyTo(_teleArgOps.AsSpan(start, args.Length));
        _teleArgOpCount = next;
        return start;
    }

    private uint AppendTeleArgOps(ulong slots, int count)
    {
        int start = _teleArgOpCount;
        // The room behind the last byte is free, so all eight go in at once and the next call writes over the rest.
        if (_teleArgOps.Length - start >= sizeof(ulong))
        {
            MemoryMarshal.Write(_teleArgOps.AsSpan(start, sizeof(ulong)), in slots);
            _teleArgOpCount = start + count;
            return (uint)start;
        }
        return (uint)AppendTeleArgOps(MemoryMarshal.AsBytes(new ReadOnlySpan<ulong>(in slots))[..count]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ReadSlot(byte slot, ref uint origin)
        => Unsafe.Add(ref origin, (nint)(sbyte)slot);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ReadPlanSlot(byte slot, ReadOnlySpan<uint> revEnv, ReadOnlySpan<uint> temps)
    {
        int s = (sbyte)slot;
        return s < 0
            ? revEnv[revEnv.Length - 1 - (~s)]
            : temps[s];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ReadPlanSlotUnsafe(byte slot, ref uint revLast, ref uint tmpBase)
    {
        int s = (sbyte)slot;
        return s < 0
            ? Unsafe.Add(ref revLast, -(nint)(~s))
            : Unsafe.Add(ref tmpBase, (nint)s);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalPlanConstHead(uint payload, byte flags, uint sub)
    {
        if ((flags & TeleFlagHasLevelParam) != 0)
        {
            if (base.TryGetEvalConst(new ExprId(payload), sub, out uint cached))
                return cached;
            return EvalPlanConstSlow(new ExprId(payload), sub);
        }
        return (flags & TeleFlagMono) != 0
            ? base.MkConstMono(new NameId((int)payload))
            : EvalPlanFixedHead(new ExprId(payload));
    }

    // A constant with levels, but without a level parameter.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalPlanFixedHead(ExprId head)
        => base.TryGetEvalConst(head, ValueStore.EmptySub, out uint known)
            ? known
            : EvalPlanConstSlow(head, ValueStore.EmptySub);

    private uint ExecTelePlan(in TelePlan plan, ExprId rootExpr, ReadOnlySpan<uint> revEnv, uint sub, uint revEpoch)
    {
        nint minRegs = plan.MinRegs;
        nint bound = revEnv.Length;
        if (bound < minRegs)
        {
            if (revEpoch == 0) revEpoch = NextRevEpoch();
            return EvalRev(rootExpr, revEnv, sub, revEpoch);
        }

        int opCount = plan.OpCount;
        CountSteps(opCount);

        if (plan.Short)
        {
            Unsafe.SkipInit(out PlanRegisters regs);
            ref uint origin = ref Unsafe.Add(ref Unsafe.As<PlanRegisters, uint>(ref regs), minRegs);
            ref uint end = ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), bound);
            if (minRegs >= Vector128<uint>.Count)
            {
                // Whole blocks from the first one used on. The one that ends the
                // copy may overlap the block before it.
                nint k = -minRegs;
                do
                {
                    Vector128.LoadUnsafe(ref Unsafe.Add(ref end, k)).StoreUnsafe(ref Unsafe.Add(ref origin, k));
                    k += Vector128<uint>.Count;
                }
                while (k < -Vector128<uint>.Count);
                Vector128.LoadUnsafe(ref Unsafe.Add(ref end, -Vector128<uint>.Count)).StoreUnsafe(ref Unsafe.Add(ref origin, -Vector128<uint>.Count));
            }
            else if (minRegs != 0)
            {
                Unsafe.Subtract(ref origin, 1) = Unsafe.Subtract(ref end, 1);
                if (minRegs != 1)
                    Unsafe.WriteUnaligned(
                        ref Unsafe.As<uint, byte>(ref Unsafe.Add(ref origin, -minRegs)),
                        Unsafe.ReadUnaligned<ulong>(ref Unsafe.As<uint, byte>(ref Unsafe.Add(ref end, -minRegs))));
            }
            return ExecTelePlanUnified(in plan, sub, ref origin);
        }
        return ExecTelePlanHeap(plan, revEnv, sub, (int)minRegs, opCount);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void CountPlan(in TelePlan plan)
    {
        CountSteps(plan.OpCount);
    }

    // For registers that lie in place already.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint RunPlan(in TelePlan plan, uint sub, ref uint origin) => ExecTelePlanUnified(in plan, sub, ref origin);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecTelePlanHeap(TelePlan plan, ReadOnlySpan<uint> revEnv, uint sub, int minRegs, int opCount)
    {
        int tempBase = _planTempTop;
        int need = minRegs + opCount;
        if (tempBase + need > _planTempBuf.Length) GrowPlanTempBuf(tempBase + need);
        _planTempTop = tempBase + need;
        try
        {
            uint[] buf = _planTempBuf;
            ref uint regsBase = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(buf), tempBase);
            if (minRegs != 0)
            {
                revEnv.Slice(revEnv.Length - minRegs, minRegs).CopyWords(buf.AsSpan(tempBase, minRegs));
            }
            ref uint origin = ref Unsafe.Add(ref regsBase, minRegs);
            uint last = RunPlan(in plan, sub, ref origin);
            return plan.ResultSlot == plan.OpCount - 1 ? last : ReadSlot(plan.ResultSlot, ref origin);
        }
        finally
        {
            _planTempTop = tempBase;
        }
    }

    // Inlined so that a plan sets up one frame for its registers and its loop.
    // The bindings lie below the first temporary, variable i at -1 - i, and
    // closures read them there. The loop needs this checker, the operation,
    // the registers and the substitution, which all stay in machine registers.
    // Returns the value of the last operation, which is not stored.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ExecTelePlanUnified(in TelePlan plan, uint sub, ref uint origin)
    {
        // Compared with each head under it at once, and its lower half is the substitution.
        // The session cannot end while a plan runs: its registers hold values of it.
        ulong stamped = base.Stamped(sub);
        // Compiled operations never change, and a table that grows leaves the
        // old one as it was. So this reference survives nested compilation.
        // Values are numbers of one store. A closed reduction on the way uses another one and
        // puts this one back before it returns, so it is the same during the whole plan.
        ref TeleOp op = ref Table.AtField(in _teleOps, plan.OpStart);
        while (true)
        {
            Debug.Assert(stamped == base.Stamped(sub));
            uint val;
            uint fn;
            TeleOpKind kind = op.Kind;
            if (kind <= TeleOpKind.AppConstN)
            {
                Debug.Assert((op.ArityOrFlags & TeleFlagHasLevelParam) != 0);
                fn = base.TryGetEvalConst(new ExprId(op.A), stamped, out uint known)
                    ? known
                    : EvalPlanConstSlow(new ExprId(op.A), (uint)stamped);
            }
            else if (kind >= TeleOpKind.FixedHead)
            {
                fn = kind >= TeleOpKind.MonoHead
                    ? base.MkConstMono(new NameId((int)op.A))
                    : EvalPlanFixedHead(new ExprId(op.A));
                kind &= TeleOpKind.Without;
            }
            else if (kind == TeleOpKind.AppVal1)
            {
                // The most frequent of the others, asked before the table of the switch is.
                uint headVal = ReadSlot(op.Arg0, ref origin);
                uint a0 = ReadSlot((byte)op.B, ref origin);
                val = ExecPlanAppVal1(headVal, a0);
                goto Computed;
            }
            else if (kind == TeleOpKind.Lam)
            {
                val = ExecPlanLam(new ExprId(op.A), op.ArityOrFlags, ref origin, (uint)stamped);
                goto Computed;
            }
            else
            {
                switch (kind)
                {
                    case TeleOpKind.MonoConst:
                        val = base.MkConstMono(new NameId((int)op.A));
                        break;
                    case TeleOpKind.Sort:
                        val = op.A == 0
                            ? PropVal()
                            : MkSort(EvalLevel(new LevelId((int)op.A), (uint)stamped));
                        break;
                    case TeleOpKind.Closed:
                    {
                        uint effSub = op.ArityOrFlags != 0 ? (uint)stamped : ValueStore.EmptySub;
                        // The lookup takes the address of its answer, which
                        // must not pin the result of every operation to memory.
                        uint c1 = base.KnownClosed(new ExprId(op.A), effSub);
                        val = c1 != 0 ? c1 : Eval(new ExprId(op.A), ValueStore.EmptyEnv, effSub);
                        break;
                    }
                    case TeleOpKind.Lit:
                        val = EvalLiteral(new ExprId(op.A));
                        break;
                    case TeleOpKind.AppVal2:
                    {
                        uint headVal = ReadSlot(op.Arg0, ref origin);
                        uint b = op.B;
                        uint a0 = ReadSlot((byte)b, ref origin);
                        uint a1 = ReadSlot((byte)(b >> 8), ref origin);
                        val = ExecPlanAppVal2(headVal, a0, a1);
                        break;
                    }
                    case TeleOpKind.ForallConst:
                        val = base.MkForallConst(
                            ReadSlot(op.Arg0, ref origin),
                            ReadSlot((byte)op.B, ref origin));
                        break;
                    case TeleOpKind.ForallDep:
                        val = ExecPlanForallDep(
                            ReadSlot(op.Arg0, ref origin),
                            new ExprId(op.A), op.ArityOrFlags, ref origin, (uint)stamped);
                        break;
                    case TeleOpKind.Proj:
                        val = base.MkProj(new NameId((int)op.A), op.B, ReadSlot(op.Arg0, ref origin));
                        break;
                    case TeleOpKind.PolyConst:
                    {
                        uint effSub = op.ArityOrFlags != 0 ? (uint)stamped : ValueStore.EmptySub;
                        val = base.TryGetEvalConst(new ExprId(op.A), effSub, out uint alone)
                            ? alone
                            : EvalPlanConstSlow(new ExprId(op.A), effSub);
                        break;
                    }
                    default: // AppValN
                    {
                        uint headVal = ReadSlot(op.Arg0, ref origin);
                        val = ExecPlanAppValNUnified(headVal, (int)op.B, op.ArityOrFlags, ref origin);
                        break;
                    }
                }
                goto Computed;
            }
            if (kind == TeleOpKind.AppConst2)
            {
                uint a0 = ReadSlot(op.Arg0, ref origin);
                uint a1 = ReadSlot((byte)op.B, ref origin);
                val = base.InternApp2(fn, a0, a1, headClosed: true);
            }
            else if (kind == TeleOpKind.AppConst3)
            {
                uint a0 = ReadSlot(op.Arg0, ref origin);
                uint b = op.B;
                uint a1 = ReadSlot((byte)b, ref origin);
                uint a2 = ReadSlot((byte)(b >> 8), ref origin);
                val = base.InternApp3(fn, a0, a1, a2, headClosed: true);
            }
            else if (kind == TeleOpKind.AppConstN)
            {
                val = ExecPlanAppConstNUnified(fn, (int)op.B, op.ArityOrFlags & TeleArityMask, ref origin);
            }
            else if (kind == TeleOpKind.AppConst4)
            {
                uint a0 = ReadSlot(op.Arg0, ref origin);
                uint b = op.B;
                uint a1 = ReadSlot((byte)b, ref origin);
                uint a2 = ReadSlot((byte)(b >> 8), ref origin);
                uint a3 = ReadSlot((byte)(b >> 16), ref origin);
                val = base.InternApp4(fn, a0, a1, a2, a3, headClosed: true);
            }
            else if (kind == TeleOpKind.AppConst5)
            {
                uint a0 = ReadSlot(op.Arg0, ref origin);
                uint b = op.B;
                uint a1 = ReadSlot((byte)b, ref origin);
                uint a2 = ReadSlot((byte)(b >> 8), ref origin);
                uint a3 = ReadSlot((byte)(b >> 16), ref origin);
                uint a4 = ReadSlot((byte)(b >> 24), ref origin);
                val = base.InternApp5(fn, a0, a1, a2, a3, a4, headClosed: true);
            }
            else // AppConst1
            {
                uint a0 = ReadSlot(op.Arg0, ref origin);
                val = base.InternApp1(fn, a0, headClosed: true);
            }
        Computed:
            nint target = op.Target;
            if (target < 0) return val;
            Unsafe.Add(ref origin, target) = val;
            op = ref Unsafe.Add(ref op, 1);
        }
    }

    // Most heads are new under their substitution, while the level list is known from another
    // head and the constant from another term. That way needs no saved register, and the others
    // leave by a jump, which NoInlining would forbid. A head without levels never gets here.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalPlanConstSlow(ExprId ce, uint effSub)
    {
        TermUnit[] loaded = LoadedTerms;
        if (ce.Value >= (uint)loaded.Length) return EvalPlanConstNewList(ce, effSub);
        ref readonly Node cn = ref TermNodes.At(loaded, ce.Value);
        uint name = cn.A, list = cn.B;
        if (!base.TryGetLevelListSubst(effSub, list, out uint levels) || effSub == ValueStore.EmptySub)
            return EvalPlanConstNewList(ce, effSub);
        uint first = base.ConstPolyAt(name, levels);
        if (first == 0) return base.PutNewEvalConst(ce, effSub, name, levels);
        return base.PutEvalConst(ce, effSub, first);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalPlanConstNewList(ExprId ce, uint effSub)
    {
        TermUnit[] loaded = LoadedTerms;
        ref readonly Node cn = ref ce.Value < (uint)loaded.Length
            ? ref TermNodes.At(loaded, ce.Value)
            : ref TermAt(ce);
        uint levels = EvalNonZeroList(cn.B, effSub);
        return base.PutEvalConst(ce, effSub, base.MkConst(new NameId((int)cn.A), levels));
    }

    // Not marked NoInlining: the runtime never leaves such a method by a jump, and
    // here every way out is one. So it needs no frame.
    private uint ExecPlanAppVal1(uint headVal, uint a0)
    {
        ValKind kind = base.ValueAt(headVal).Kind;
        if (kind == ValKind.Lam) return ApplyPlanVal1(headVal, a0);
#if DIESIS_V5
        return kind == ValKind.NeuApp ? base.ExtendApp1(headVal, a0) : base.InternApp1(headVal, a0);
#else
        return base.MkApp1(headVal, a0);
#endif
    }

    private uint ApplyPlanVal1(uint headVal, uint a0)
    {
        if (NextStepPassesLimit()) return ApplyPlanVal1AtLimit(headVal, a0);
        _stepsLeft--;
        return EnterLambda(headVal, a0);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ApplyPlanVal1AtLimit(uint headVal, uint a0)
    {
        BurnAtLimit();
        return EnterLambda(headVal, a0);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EnterLambda(uint headVal, uint a0)
    {
        ref readonly ValNode lam = ref base.ValueAt(headVal);
        return EvalSingleBind(_a.BindingBody(new ExprId(lam.A)), lam.B, lam.C, a0);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanAppVal2(uint headVal, uint a0, uint a1)
    {
        return base.ValueAt(headVal).Kind == ValKind.Lam
            ? ApplyPlanVal2(headVal, a0, a1)
            : base.MkApp2(headVal, a0, a1);
    }

    // The innermost bindings of a running plan. Its compiler gave every
    // variable a closure reads a register, so the count never passes them.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ReadOnlySpan<uint> PlanBindings(ref uint origin, int count)
        => MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref origin, -(nint)count), count);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanForallDep(uint domVal, ExprId bodyExpr, byte flags, ref uint origin, uint sub)
    {
        ref readonly Node bn = ref TermAt(bodyExpr);
        uint bodyEnv = MaterializeRevEnvForBinderBody(PlanBindings(ref origin, (int)bn.Loose - 1), bodyExpr, in bn);
        uint bodySub = (flags & 1) != 0 ? sub : ValueStore.EmptySub;
        return base.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (flags & 2) != 0);
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint ExecPlanLam(ExprId lamExpr, byte flags, ref uint origin, uint sub)
    {
        uint effSub = (flags & 1) != 0 ? sub : ValueStore.EmptySub;
        uint number = ShapeNumber(lamExpr.Value);
        // A term with a number is a loaded one. As the function names no variable by itself
        // and has all of its registers, nothing else is left to ask.
        if ((flags & (ReadsFew | 2)) != ReadsFew || (number & ShapeNumbers.Named) != 0 || _scratchDepth != 0)
            return ExecPlanOtherLam(lamExpr, flags, ref origin, effSub);
        ref readonly Node node = ref TermNodes.At(ref Table.First(in _shapeLoaded), (nint)lamExpr.Value);
        return KeptRevLambda(lamExpr, number & ShapeNumbers.Name, node.Reads, PlanBindings(ref origin, (int)node.Loose), effSub);
    }

    // Set for a function in a plan that reads one to four variables.
    private const byte ReadsFew = 4;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanOtherLam(ExprId lamExpr, byte flags, ref uint origin, uint effSub)
        => EvalRevLambda(lamExpr, PlanBindings(ref origin, (int)TermAt(lamExpr).Loose), effSub, (flags & 2) != 0);

    [InlineArray(32)]
    private struct Spine32Val
    {
        private uint _first;
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint ExecPlanAppConstNUnified(uint fn, int argStart, int arity, ref uint origin)
    {
        ref byte argBase = ref Table.AtField(in _teleArgOps, (nint)(uint)argStart);
        if (arity == 6)
        {
            uint a0 = ReadSlot(argBase, ref origin);
            uint a1 = ReadSlot(Unsafe.Add(ref argBase, 1), ref origin);
            uint a2 = ReadSlot(Unsafe.Add(ref argBase, 2), ref origin);
            uint a3 = ReadSlot(Unsafe.Add(ref argBase, 3), ref origin);
            uint a4 = ReadSlot(Unsafe.Add(ref argBase, 4), ref origin);
            uint a5 = ReadSlot(Unsafe.Add(ref argBase, 5), ref origin);
            return base.InternApp6(fn, a0, a1, a2, a3, a4, a5, headClosed: true);
        }
        if (arity == 7)
        {
            uint a0 = ReadSlot(argBase, ref origin);
            uint a1 = ReadSlot(Unsafe.Add(ref argBase, 1), ref origin);
            uint a2 = ReadSlot(Unsafe.Add(ref argBase, 2), ref origin);
            uint a3 = ReadSlot(Unsafe.Add(ref argBase, 3), ref origin);
            uint a4 = ReadSlot(Unsafe.Add(ref argBase, 4), ref origin);
            uint a5 = ReadSlot(Unsafe.Add(ref argBase, 5), ref origin);
            uint a6 = ReadSlot(Unsafe.Add(ref argBase, 6), ref origin);
            return base.InternApp7(fn, a0, a1, a2, a3, a4, a5, a6, headClosed: true);
        }
        if (arity == 8)
        {
            uint a0 = ReadSlot(argBase, ref origin);
            uint a1 = ReadSlot(Unsafe.Add(ref argBase, 1), ref origin);
            uint a2 = ReadSlot(Unsafe.Add(ref argBase, 2), ref origin);
            uint a3 = ReadSlot(Unsafe.Add(ref argBase, 3), ref origin);
            uint a4 = ReadSlot(Unsafe.Add(ref argBase, 4), ref origin);
            uint a5 = ReadSlot(Unsafe.Add(ref argBase, 5), ref origin);
            uint a6 = ReadSlot(Unsafe.Add(ref argBase, 6), ref origin);
            uint a7 = ReadSlot(Unsafe.Add(ref argBase, 7), ref origin);
            return base.InternApp8(fn, a0, a1, a2, a3, a4, a5, a6, a7, headClosed: true);
        }
        return ExecPlanAppConstWide(fn, ref argBase, arity, ref origin);
    }

    // Kept apart so that the usual lengths do not clear this buffer.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ExecPlanAppConstWide(uint fn, ref byte argBase, int arity, ref uint origin)
    {
        Span<uint> vals = _leafScratch.AsSpan(0, arity);
        var key = new ValueStore.SpineHash(fn, arity);
        ref uint dstBase = ref MemoryMarshal.GetReference(vals);
        // Two at a time, counted from the end of the pairs up to zero: the addition is the test as well.
        nint k = -(nint)(uint)(arity & ~1);
        argBase = ref Unsafe.Subtract(ref argBase, k);
        dstBase = ref Unsafe.Subtract(ref dstBase, k);
        do
        {
            ulong pair = ReadSlot(Unsafe.Add(ref argBase, k), ref origin)
                | ((ulong)ReadSlot(Unsafe.Add(ref argBase, k + 1), ref origin) << 32);
            Unsafe.As<uint, ulong>(ref Unsafe.Add(ref dstBase, k)) = pair;
            key.AddPair(pair);
            k += 2;
        } while (k < 0);
        if ((arity & 1) != 0) key.Add(dstBase = ReadSlot(argBase, ref origin));
        return base.InternSpine(fn, vals, key, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanAppValNUnified(uint headVal, int argStart, int arity, ref uint origin)
    {
        Unsafe.SkipInit(out Spine32Val valBuf);
        Span<uint> vals = valBuf;
        ref byte argBase = ref Table.AtField(in _teleArgOps, (nint)(uint)argStart);
        ref uint dstBase = ref MemoryMarshal.GetReference(vals);
        for (int k = 0; k < arity; k++)
            Unsafe.Add(ref dstBase, k) = ReadSlot(Unsafe.Add(ref argBase, k), ref origin);
        return base.ValueAt(headVal).Kind == ValKind.Lam
            ? ApplyPlanVal(headVal, vals[..arity])
            : base.MkApp(headVal, vals[..arity]);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanAppConstN(uint fn, int argStart, int arity, ref uint revLast, ref uint tmpBase)
    {
        Span<uint> vals = _leafScratch.AsSpan(0, arity);
        var key = new ValueStore.SpineHash(fn, arity);
        ref byte argBase = ref Table.AtField(in _teleArgOps, (nint)(uint)argStart);
        ref uint dstBase = ref MemoryMarshal.GetReference(vals);
        for (int k = 0; k < arity; k++)
        {
            uint v = ReadPlanSlotUnsafe(Unsafe.Add(ref argBase, k), ref revLast, ref tmpBase);
            Unsafe.Add(ref dstBase, k) = v;
            key.Add(v);
        }
        return base.InternSpine(fn, vals[..arity], key, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ReadPlanSlotDenseUnsafe(byte slot, ref uint envBase, ref uint tmpBase)
    {
        int s = (sbyte)slot;
        return s < 0
            ? Unsafe.Add(ref envBase, (nint)(~s))
            : Unsafe.Add(ref tmpBase, (nint)s);
    }

    private bool TryExecTelePlanFrame(TelePlan plan, uint envId, uint sub, out uint result)
    {
        if (envId != base.FlatEnvId)
        {
            ref readonly EnvNode en = ref base.EnvAt(envId);
            if (en.IsFrame)
            {
                if (!en.IsSparse && (uint)plan.MinRegs <= en.B)
                {
                    result = ExecTelePlanDense(plan, envId, (int)en.A, sub);
                    return true;
                }
                result = 0;
                return false;
            }
            base.SyncFlatEnv(envId);
        }
        int pushLen = base.FlatPushLen;
        if (plan.MinRegs <= (uint)pushLen && pushLen > 0)
        {
            result = ExecTelePlanFlat(plan, envId, sub);
            return true;
        }
        if (plan.MinRegs <= (uint)(pushLen + base.FlatBaseLen) && plan.MinRegs <= 32)
        {
            result = ExecTelePlanPushFrame(plan, envId, pushLen, base.FlatBaseStart, sub);
            return true;
        }
        result = 0;
        return false;
    }

    private uint ExecTelePlanPushFrame(TelePlan plan, uint envId, int pushLen, int baseStart, uint sub)
    {
        CountSteps(plan.OpCount);
        int tempBase = _planTempTop;
        int envLen = plan.MinRegs;
        int need = envLen + plan.OpCount;
        if (tempBase + need > _planTempBuf.Length) GrowPlanTempBuf(tempBase + need);
        _planTempTop = tempBase + need;
        try
        {
            Span<uint> slice = _planTempBuf.AsSpan(tempBase, need);
            ref uint dst = ref MemoryMarshal.GetReference(slice);
            ref uint flatLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
            for (int k = 0; k < pushLen; k++)
                Unsafe.Add(ref dst, k) = Unsafe.Add(ref flatLast, -(nint)k);
            int baseNeed = envLen - pushLen;
            ref uint poolSrc = ref Unsafe.Add(ref Table.First(in base.EnvPool), baseStart);
            for (int k = 0; k < baseNeed; k++)
                Unsafe.Add(ref dst, pushLen + k) = Unsafe.Add(ref poolSrc, k);
            return ExecTelePlanDenseCore(plan, envId, ref dst, sub, slice[envLen..]);
        }
        finally
        {
            _planTempTop = tempBase;
        }
    }

    private uint ExecTelePlanFlat(TelePlan plan, uint envId, uint sub)
    {
        CountSteps(plan.OpCount);
        int tempBase = _planTempTop;
        int need = plan.OpCount;
        if (tempBase + need > _planTempBuf.Length) GrowPlanTempBuf(tempBase + need);
        _planTempTop = tempBase + need;
        try
        {
            return ExecTelePlanFlatCore(plan, envId, sub, _planTempBuf.AsSpan(tempBase, need));
        }
        finally
        {
            _planTempTop = tempBase;
        }
    }

    private uint ExecTelePlanFlatCore(TelePlan plan, uint envId, uint sub, Span<uint> temps)
    {
        int end = plan.OpStart + plan.OpCount;
        ref uint revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
        ref uint tmpBase = ref MemoryMarshal.GetReference(temps);
        ref TeleOp opBase = ref Table.First(in _teleOps);
        for (int pc = plan.OpStart; pc < end; pc++)
        {
            ref readonly TeleOp op = ref Unsafe.Add(ref opBase, pc);
            switch (op.Kind & TeleOpKind.Without)
            {
                case TeleOpKind.AppConst1:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp1(fn, a0, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst2:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    uint a1 = ReadPlanSlotUnsafe((byte)op.B, ref revLast, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp2(fn, a0, a1, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst3:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    uint b = op.B;
                    uint a1 = ReadPlanSlotUnsafe((byte)b, ref revLast, ref tmpBase);
                    uint a2 = ReadPlanSlotUnsafe((byte)(b >> 8), ref revLast, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp3(fn, a0, a1, a2, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst4:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    uint b = op.B;
                    uint a1 = ReadPlanSlotUnsafe((byte)b, ref revLast, ref tmpBase);
                    uint a2 = ReadPlanSlotUnsafe((byte)(b >> 8), ref revLast, ref tmpBase);
                    uint a3 = ReadPlanSlotUnsafe((byte)(b >> 16), ref revLast, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp4(fn, a0, a1, a2, a3, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst5:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    uint b = op.B;
                    uint a1 = ReadPlanSlotUnsafe((byte)b, ref revLast, ref tmpBase);
                    uint a2 = ReadPlanSlotUnsafe((byte)(b >> 8), ref revLast, ref tmpBase);
                    uint a3 = ReadPlanSlotUnsafe((byte)(b >> 16), ref revLast, ref tmpBase);
                    uint a4 = ReadPlanSlotUnsafe((byte)(b >> 24), ref revLast, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp5(fn, a0, a1, a2, a3, a4, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConstN:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    int arity = op.ArityOrFlags & TeleArityMask;
                    Unsafe.Add(ref tmpBase, op.Dst) = ExecPlanAppConstN(fn, (int)op.B, arity, ref revLast, ref tmpBase);
                    break;
                }
                case TeleOpKind.AppVal1:
                {
                    uint headVal = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    uint a0 = ReadPlanSlotUnsafe((byte)op.B, ref revLast, ref tmpBase);
                    if (base.ValueAt(headVal).Kind == ValKind.Lam)
                    {
                        Burn();
                        ref readonly ValNode lam = ref base.ValueAt(headVal);
                        ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
                        uint lamEnv = lam.B;
                        uint lamSub = lam.C;
                        Unsafe.Add(ref tmpBase, op.Dst) = EvalSingleBind(bodyExpr, lamEnv, lamSub, a0);
                        if (base.FlatEnvId != envId) base.SyncFlatEnv(envId);
                        revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
                        opBase = ref Table.First(in _teleOps);
                    }
                    else
                    {
                        Unsafe.Add(ref tmpBase, op.Dst) = base.MkApp1(headVal, a0);
                    }
                    break;
                }
                case TeleOpKind.AppVal2:
                {
                    uint headVal = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    uint b = op.B;
                    uint a0 = ReadPlanSlotUnsafe((byte)b, ref revLast, ref tmpBase);
                    uint a1 = ReadPlanSlotUnsafe((byte)(b >> 8), ref revLast, ref tmpBase);
                    if (base.ValueAt(headVal).Kind == ValKind.Lam)
                    {
                        Unsafe.Add(ref tmpBase, op.Dst) = ApplyPlanVal2(headVal, a0, a1);
                        if (base.FlatEnvId != envId) base.SyncFlatEnv(envId);
                        revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
                        opBase = ref Table.First(in _teleOps);
                    }
                    else
                    {
                        Unsafe.Add(ref tmpBase, op.Dst) = base.MkApp2(headVal, a0, a1);
                    }
                    break;
                }
                case TeleOpKind.AppValN:
                {
                    uint headVal = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = ExecPlanAppValN(headVal, (int)op.B, op.ArityOrFlags,
                        base.FlatPushSpan, temps);
                    if (base.FlatEnvId != envId) base.SyncFlatEnv(envId);
                    revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
                    opBase = ref Table.First(in _teleOps);
                    break;
                }
                case TeleOpKind.MonoConst:
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkConstMono(new NameId((int)op.A));
                    break;
                case TeleOpKind.PolyConst:
                {
                    uint effSub = op.ArityOrFlags != 0 ? sub : ValueStore.EmptySub;
                    if (!base.TryGetEvalConst(new ExprId(op.A), effSub, out uint val))
                    {
                        ExprId ce = new(op.A);
                        ref readonly Node cn = ref TermAt(ce);
                        val = EvalConstSlow(ce, new NameId((int)cn.A), effSub, cn.B);
                    }
                    Unsafe.Add(ref tmpBase, op.Dst) = val;
                    break;
                }
                case TeleOpKind.Sort:
                    Unsafe.Add(ref tmpBase, op.Dst) = op.A == 0
                        ? PropVal()
                        : MkSort(EvalLevel(new LevelId((int)op.A), sub));
                    break;
                case TeleOpKind.Lit:
                    Unsafe.Add(ref tmpBase, op.Dst) = EvalLiteral(new ExprId(op.A));
                    break;
                case TeleOpKind.Closed:
                {
                    uint effSub = op.ArityOrFlags != 0 ? sub : ValueStore.EmptySub;
                    if (!base.TryGetEvalClosed(new ExprId(op.A), effSub, out uint val))
                    {
                        val = Eval(new ExprId(op.A), ValueStore.EmptyEnv, effSub);
                        if (base.FlatEnvId != envId) base.SyncFlatEnv(envId);
                        revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
                        opBase = ref Table.First(in _teleOps);
                    }
                    Unsafe.Add(ref tmpBase, op.Dst) = val;
                    break;
                }
                case TeleOpKind.Proj:
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkProj(new NameId((int)op.A), op.B, ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase));
                    break;
                case TeleOpKind.ForallConst:
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkForallConst(
                        ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase),
                        ReadPlanSlotUnsafe((byte)op.B, ref revLast, ref tmpBase));
                    break;
                case TeleOpKind.ForallDep:
                {
                    uint domVal = ReadPlanSlotUnsafe(op.Arg0, ref revLast, ref tmpBase);
                    ExprId bodyExpr = new(op.A);
                    uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
                    uint bodySub = (op.ArityOrFlags & 1) != 0 ? sub : ValueStore.EmptySub;
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (op.ArityOrFlags & 2) != 0);
                    if (base.FlatEnvId != envId) base.SyncFlatEnv(envId);
                    revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
                    break;
                }
                case TeleOpKind.Lam:
                {
                    ExprId lamExpr = new(op.A);
                    uint frame = TrimEnv(envId, lamExpr);
                    uint effSub = (op.ArityOrFlags & 1) != 0 ? sub : ValueStore.EmptySub;
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkLam(lamExpr, frame, effSub, (op.ArityOrFlags & 2) != 0);
                    if (base.FlatEnvId != envId) base.SyncFlatEnv(envId);
                    revLast = ref Table.AtField(in base.FlatPool, base.FlatTop);
                    break;
                }
            }
        }
        return ReadPlanSlotUnsafe(plan.ResultSlot, ref revLast, ref tmpBase);
    }

    private uint ExecTelePlanDense(TelePlan plan, uint envId, int envStart, uint sub)
    {
        CountSteps(plan.OpCount);
        int tempBase = _planTempTop;
        int need = plan.OpCount;
        if (tempBase + need > _planTempBuf.Length) GrowPlanTempBuf(tempBase + need);
        _planTempTop = tempBase + need;
        try
        {
            ref uint envBase = ref Unsafe.Add(ref Table.First(in base.EnvPool), envStart);
            return ExecTelePlanDenseCore(plan, envId, ref envBase, sub, _planTempBuf.AsSpan(tempBase, need));
        }
        finally
        {
            _planTempTop = tempBase;
        }
    }

    private uint ExecTelePlanDenseCore(TelePlan plan, uint envId, ref uint envBase, uint sub, Span<uint> temps)
    {
        int end = plan.OpStart + plan.OpCount;
        ref uint tmpBase = ref MemoryMarshal.GetReference(temps);
        ref TeleOp opBase = ref Table.First(in _teleOps);
        for (int pc = plan.OpStart; pc < end; pc++)
        {
            ref readonly TeleOp op = ref Unsafe.Add(ref opBase, pc);
            switch (op.Kind & TeleOpKind.Without)
            {
                case TeleOpKind.AppConst1:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp1(fn, a0, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst2:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    uint a1 = ReadPlanSlotDenseUnsafe((byte)op.B, ref envBase, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp2(fn, a0, a1, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst3:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    uint b = op.B;
                    uint a1 = ReadPlanSlotDenseUnsafe((byte)b, ref envBase, ref tmpBase);
                    uint a2 = ReadPlanSlotDenseUnsafe((byte)(b >> 8), ref envBase, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp3(fn, a0, a1, a2, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst4:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    uint b = op.B;
                    uint a1 = ReadPlanSlotDenseUnsafe((byte)b, ref envBase, ref tmpBase);
                    uint a2 = ReadPlanSlotDenseUnsafe((byte)(b >> 8), ref envBase, ref tmpBase);
                    uint a3 = ReadPlanSlotDenseUnsafe((byte)(b >> 16), ref envBase, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp4(fn, a0, a1, a2, a3, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConst5:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    uint a0 = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    uint b = op.B;
                    uint a1 = ReadPlanSlotDenseUnsafe((byte)b, ref envBase, ref tmpBase);
                    uint a2 = ReadPlanSlotDenseUnsafe((byte)(b >> 8), ref envBase, ref tmpBase);
                    uint a3 = ReadPlanSlotDenseUnsafe((byte)(b >> 16), ref envBase, ref tmpBase);
                    uint a4 = ReadPlanSlotDenseUnsafe((byte)(b >> 24), ref envBase, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = base.InternApp5(fn, a0, a1, a2, a3, a4, headClosed: true);
                    break;
                }
                case TeleOpKind.AppConstN:
                {
                    uint fn = EvalPlanConstHead(op.A, op.ArityOrFlags, sub);
                    int arity = op.ArityOrFlags & TeleArityMask;
                    Unsafe.Add(ref tmpBase, op.Dst) = ExecPlanAppConstNDense(fn, (int)op.B, arity, ref envBase, temps);
                    break;
                }
                case TeleOpKind.AppVal1:
                {
                    uint headVal = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    uint a0 = ReadPlanSlotDenseUnsafe((byte)op.B, ref envBase, ref tmpBase);
                    if (base.ValueAt(headVal).Kind == ValKind.Lam)
                    {
                        Burn();
                        ref readonly ValNode lam = ref base.ValueAt(headVal);
                        ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
                        uint lamEnv = lam.B;
                        uint lamSub = lam.C;
                        Unsafe.Add(ref tmpBase, op.Dst) = EvalSingleBind(bodyExpr, lamEnv, lamSub, a0);
                        opBase = ref Table.First(in _teleOps);
                    }
                    else
                    {
                        Unsafe.Add(ref tmpBase, op.Dst) = base.MkApp1(headVal, a0);
                    }
                    break;
                }
                case TeleOpKind.AppVal2:
                {
                    uint headVal = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    uint b = op.B;
                    uint a0 = ReadPlanSlotDenseUnsafe((byte)b, ref envBase, ref tmpBase);
                    uint a1 = ReadPlanSlotDenseUnsafe((byte)(b >> 8), ref envBase, ref tmpBase);
                    if (base.ValueAt(headVal).Kind == ValKind.Lam)
                    {
                        Unsafe.Add(ref tmpBase, op.Dst) = ApplyPlanVal2(headVal, a0, a1);
                        opBase = ref Table.First(in _teleOps);
                    }
                    else
                    {
                        Unsafe.Add(ref tmpBase, op.Dst) = base.MkApp2(headVal, a0, a1);
                    }
                    break;
                }
                case TeleOpKind.AppValN:
                {
                    uint headVal = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    Unsafe.Add(ref tmpBase, op.Dst) = ExecPlanAppValNDense(headVal, (int)op.B, op.ArityOrFlags, ref envBase, temps);
                    opBase = ref Table.First(in _teleOps);
                    break;
                }
                case TeleOpKind.MonoConst:
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkConstMono(new NameId((int)op.A));
                    break;
                case TeleOpKind.PolyConst:
                {
                    uint effSub = op.ArityOrFlags != 0 ? sub : ValueStore.EmptySub;
                    if (!base.TryGetEvalConst(new ExprId(op.A), effSub, out uint val))
                    {
                        ExprId ce = new(op.A);
                        ref readonly Node cn = ref TermAt(ce);
                        val = EvalConstSlow(ce, new NameId((int)cn.A), effSub, cn.B);
                    }
                    Unsafe.Add(ref tmpBase, op.Dst) = val;
                    break;
                }
                case TeleOpKind.Sort:
                    Unsafe.Add(ref tmpBase, op.Dst) = op.A == 0
                        ? PropVal()
                        : MkSort(EvalLevel(new LevelId((int)op.A), sub));
                    break;
                case TeleOpKind.Lit:
                    Unsafe.Add(ref tmpBase, op.Dst) = EvalLiteral(new ExprId(op.A));
                    break;
                case TeleOpKind.Closed:
                {
                    uint effSub = op.ArityOrFlags != 0 ? sub : ValueStore.EmptySub;
                    if (!base.TryGetEvalClosed(new ExprId(op.A), effSub, out uint val))
                    {
                        val = Eval(new ExprId(op.A), ValueStore.EmptyEnv, effSub);
                        opBase = ref Table.First(in _teleOps);
                    }
                    Unsafe.Add(ref tmpBase, op.Dst) = val;
                    break;
                }
                case TeleOpKind.Proj:
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkProj(new NameId((int)op.A), op.B, ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase));
                    break;
                case TeleOpKind.ForallConst:
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkForallConst(
                        ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase),
                        ReadPlanSlotDenseUnsafe((byte)op.B, ref envBase, ref tmpBase));
                    break;
                case TeleOpKind.ForallDep:
                {
                    uint domVal = ReadPlanSlotDenseUnsafe(op.Arg0, ref envBase, ref tmpBase);
                    ExprId bodyExpr = new(op.A);
                    uint bodyEnv = TrimEnvForBinderBody(envId, bodyExpr);
                    uint bodySub = (op.ArityOrFlags & 1) != 0 ? sub : ValueStore.EmptySub;
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (op.ArityOrFlags & 2) != 0);
                    break;
                }
                case TeleOpKind.Lam:
                {
                    ExprId lamExpr = new(op.A);
                    uint frame = TrimEnv(envId, lamExpr);
                    uint effSub = (op.ArityOrFlags & 1) != 0 ? sub : ValueStore.EmptySub;
                    Unsafe.Add(ref tmpBase, op.Dst) = base.MkLam(lamExpr, frame, effSub, (op.ArityOrFlags & 2) != 0);
                    break;
                }
            }
        }
        return ReadPlanSlotDenseUnsafe(plan.ResultSlot, ref envBase, ref tmpBase);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanAppConstNDense(uint fn, int argStart, int arity, ref uint envBase, ReadOnlySpan<uint> temps)
    {
        Span<uint> vals = _leafScratch.AsSpan(0, arity);
        var key = new ValueStore.SpineHash(fn, arity);
        ref byte argBase = ref Table.AtField(in _teleArgOps, (nint)(uint)argStart);
        ref uint tmpBase = ref MemoryMarshal.GetReference(temps);
        ref uint dstBase = ref MemoryMarshal.GetReference(vals);
        for (int k = 0; k < arity; k++)
        {
            uint v = ReadPlanSlotDenseUnsafe(Unsafe.Add(ref argBase, k), ref envBase, ref tmpBase);
            Unsafe.Add(ref dstBase, k) = v;
            key.Add(v);
        }
        return base.InternSpine(fn, vals[..arity], key, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanAppValNDense(uint headVal, int argStart, int arity, ref uint envBase, ReadOnlySpan<uint> temps)
    {
        Unsafe.SkipInit(out Spine32Val valBuf);
        Span<uint> vals = valBuf;
        ref byte argBase = ref Table.AtField(in _teleArgOps, (nint)(uint)argStart);
        ref uint tmpBase = ref MemoryMarshal.GetReference(temps);
        ref uint dstBase = ref MemoryMarshal.GetReference(vals);
        for (int k = 0; k < arity; k++)
            Unsafe.Add(ref dstBase, k) = ReadPlanSlotDenseUnsafe(Unsafe.Add(ref argBase, k), ref envBase, ref tmpBase);
        return base.ValueAt(headVal).Kind == ValKind.Lam
            ? ApplyPlanVal(headVal, vals[..arity])
            : base.MkApp(headVal, vals[..arity]);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ApplyPlanVal2(uint headVal, uint a0, uint a1)
    {
        Span<uint> args = stackalloc uint[2];
        args[0] = a0;
        args[1] = a1;
        return ApplyPlanVal(headVal, args);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExecPlanAppValN(uint headVal, int argStart, int arity, ReadOnlySpan<uint> revEnv, ReadOnlySpan<uint> temps)
    {
        Unsafe.SkipInit(out Spine32Val valBuf);
        Span<uint> vals = valBuf;
        byte[] argOps = _teleArgOps;
        for (int k = 0; k < arity; k++)
            vals[k] = ReadPlanSlot(argOps[argStart + k], revEnv, temps);
        return base.ValueAt(headVal).Kind == ValKind.Lam
            ? ApplyPlanVal(headVal, vals[..arity])
            : base.MkApp(headVal, vals[..arity]);
    }

    private uint ApplyPlanVal(uint headVal, ReadOnlySpan<uint> args)
    {
        int pos = 0;
        int argCount = args.Length;
        while (pos < argCount && base.ValueAt(headVal).Kind == ValKind.Lam)
        {
            ref readonly ValNode lam = ref base.ValueAt(headVal);
            ExprId lamExpr = new(lam.A);
            uint curEnv = lam.B;
            uint lamSub = lam.C;
            while (pos < argCount)
            {
                ref readonly Node ln = ref TermAt(lamExpr);
                if (ln.Tag != ExprKind.Lam) break;
                Burn();
                ExprId bodyExpr = new(ln.B);
                uint argVal = _a.UsesBVar0(bodyExpr) ? args[pos] : ValueStore.DummyVal;
                pos++;
                curEnv = base.EnvPush(curEnv, argVal);
                lamExpr = bodyExpr;
            }
            headVal = Eval(lamExpr, curEnv, lamSub);
        }
        if (pos == argCount) return headVal;
        int rem = argCount - pos;
        if (rem == 1) return base.MkApp1(headVal, args[pos]);
        if (rem == 2) return base.MkApp2(headVal, args[pos], args[pos + 1]);
        return base.MkApp(headVal, args[pos..]);
    }

    [MethodImpl(NativeCode.Inline)]
    private int GetOrCompileTelescope(ExprId rootPi)
    {
        int[] index = _teleIndex;
        // The index is a power of two long and is never empty.
        for (nint id = (nint)(uint)Table.At(index, (nint)(rootPi.Value & (uint)(index.Length - 1))); id != 0; id = (nint)(uint)HeaderAt(id).Previous)
        {
            if (HeaderAt(id).RootPi == rootPi) return (int)id;
        }
        return CompileTelescope(rootPi);
    }

    // Links every header whose syntax lies below the limit, oldest first,
    // so each chain keeps its order. A header at or above the limit names
    // syntax a rollback discarded. It loses its root and is never linked
    // again. Returns one past the highest root kept.
    private uint LinkTelescopes(int[] index, uint limit)
    {
        uint top = 0;
        uint mask = (uint)(index.Length - 1);
        for (int i = 1; i <= _telescopeCount; i++)
        {
            ref TelescopeHeader header = ref _telescopes[i];
            uint root = header.RootPi.Value;
            if (root >= limit)
            {
                header = new TelescopeHeader(new ExprId(uint.MaxValue), default, default, 0, 0, 0, 0, 0, 0);
                continue;
            }
            ref int bucket = ref index[root & mask];
            header.Previous = bucket;
            bucket = i * HeaderStep;
            if (root >= top) top = root + 1;
        }
        return top;
    }

    private const int MaxTelescopeArity = 32;

    // Compiles the binders of a telescope and moves cur to its result. They
    // are counted only at the end, so a read that throws leaves none behind.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int CompileBinders<T>(ref ExprId cur, ref TermUnit loaded) where T : struct
    {
        ExprArena arena = _a;
        ref readonly Node node = ref PlanNode<T>(ref loaded, arena, cur.Value);
        if (node.Tag != ExprKind.ForallE) return 0;
        if (_teleBinders.Length - _teleBinderCount < MaxTelescopeArity)
            RetireThen(ref _teleBinders, _teleBinders.Length * 2);
        ref TelescopeBinder binder = ref _teleBinders[_teleBinderCount];
        int arity = 0;
        uint body;
        do
        {
            uint domain = node.A;
            body = node.B;
            ref readonly Node d = ref PlanNode<T>(ref loaded, arena, domain);
            uint operand;
            if (d.Tag == ExprKind.App)
            {
                ApplicationCode code = Program(new ExprId(domain), in d);
                operand = AppGeneralDomain;
                if ((long)code.Operands > 0)
                {
                    ref readonly Node hn = ref PlanNode<T>(ref loaded, arena, code.Head.Value);
                    if (hn.A < (1u << 30) && (uint)_teleAppCount < (PatDomainBase - AppDomainBase) / AppStep)
                    {
                        uint nameAndFlags = hn.A
                            | (hn.B == 0 ? (1u << 31) : 0u)
                            | ((hn.Flags & ExprTraits.HasLevelParam) != 0 ? (1u << 30) : 0u);
                        if (_teleAppCount == _teleApps.Length)
                            RetireThen(ref _teleApps, _teleApps.Length * 2);
                        int appIdx = _teleAppCount++;
                        _teleApps[appIdx] = new TelescopeApp(code.Head, nameAndFlags, code.Operands, hn.B);
                        operand = AppDomainBase + (uint)appIdx * AppStep;
                    }
                }
            }
            else if (d.Tag == ExprKind.BVar)
                // An earlier register. There is no other variable in the type of a constant that was checked. But a
                // constant can come into an Env unchecked, and a number beyond the registers would be read as a place
                // in another table. Written out it is refused, as a loose variable.
                operand = d.A < (uint)arity ? d.A : GeneralFallbackDomain;
            else if (d.Tag == ExprKind.Const && d.B == 0 && d.A < MonoDomain)
                operand = MonoDomain | d.A;
            else
                operand = CompileOtherDomain(in d);
            ref readonly Node next = ref PlanNode<T>(ref loaded, arena, body);
            binder = new TelescopeBinder(operand,
                domain | ((next.Reads & (1 | Node.Far)) != 0 ? (1u << 31) : 0u));
            binder = ref Unsafe.Add(ref binder, 1);
            node = ref next;
            arity++;
        } while (node.Tag == ExprKind.ForallE && arity < MaxTelescopeArity);
        _teleBinderCount += arity;
        cur = new ExprId(body);
        return arity;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CompileOtherDomain(in Node d)
    {
        if (d.Tag == ExprKind.Sort)
        {
            LevelId lvl = new((int)d.A);
            if (!_lv.HasParam(lvl) && d.A < (1u << 28))
                return SortConstDomain | d.A;
            if (_lv.TryGetParamOrSuccParam(lvl, out int pName, out bool isSucc) && (uint)pName < (1u << 28))
                return (isSucc ? SortSuccParamDomain : SortParamDomain) | (uint)pName;
            return d.A < (1u << 28) ? SortLevelDomain | d.A : GeneralDomain;
        }
        if (d.Tag == ExprKind.ForallE)
        {
            TermUnit[] loaded = LoadedTerms;
            if (d.A < (uint)loaded.Length && d.B < (uint)loaded.Length)
            {
                ref readonly Node domN = ref TermNodes.At(loaded, d.A);
                if (domN.Tag == ExprKind.BVar && domN.A < 32)
                {
                    ref readonly Node codN = ref TermNodes.At(loaded, d.B);
                    if (codN.Tag == ExprKind.BVar && codN.A >= 1 && codN.A <= 32)
                        return ArrowBVarBase + ((domN.A << 5) | (codN.A - 1));
                    if (codN.Tag == ExprKind.Sort && codN.A == 0)
                        return ArrowPropBase + domN.A;
                }
                return GeneralDomain;
            }
            return CompileOtherForallScratch(d.A, d.B);
        }
        return GeneralDomain;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CompileOtherForallScratch(uint a, uint b)
    {
        ref readonly Node domN = ref TermAt(new ExprId(a));
        if (domN.Tag == ExprKind.BVar && domN.A < 32)
        {
            ref readonly Node codN = ref TermAt(new ExprId(b));
            if (codN.Tag == ExprKind.BVar && codN.A >= 1 && codN.A <= 32)
                return ArrowBVarBase + ((domN.A << 5) | (codN.A - 1));
            if (codN.Tag == ExprKind.Sort && codN.A == 0)
                return ArrowPropBase + domN.A;
        }
        return GeneralDomain;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int CompileTelescope(ExprId rootPi)
    {
        int start = _teleBinderCount;
        ExprId cur = rootPi;
        TermUnit[] loaded = LoadedTerms;
        int arity = rootPi.Value < (uint)loaded.Length
            ? CompileBinders<LoadedPlan>(ref cur, ref MemoryMarshal.GetArrayDataReference(loaded))
            : CompileBinders<AnyPlan>(ref cur, ref MemoryMarshal.GetArrayDataReference(loaded));

        ref readonly Node retNode = ref TermAt(cur);
        ExprId retAppHead = default;
        ulong retAppOps = 0;
        byte retTag = (byte)retNode.Tag;
        byte retAppMaxOffset = 0;
        uint retPayload = retNode.Tag is ExprKind.BVar or ExprKind.Sort ? retNode.A : 0u;
        if (retNode.Tag == ExprKind.App)
        {
            ApplicationCode retCode = Program(cur, in retNode);
            if ((long)retCode.Operands > 0)
            {
                retAppHead = retCode.Head;
                retAppOps = retCode.Operands;
                ref readonly Node hn = ref TermAt(retAppHead);
                if (hn.A < (1u << 30))
                {
                    retPayload = hn.A
                        | (hn.B == 0 ? (1u << 31) : 0u)
                        | ((hn.Flags & ExprTraits.HasLevelParam) != 0 ? (1u << 30) : 0u);
                    byte maxOff = 0;
                    for (ulong o = retAppOps; o != 0; o >>= 8)
                    {
                        byte off = (byte)o;
                        if (off > maxOff) maxOff = off;
                    }
                    retAppMaxOffset = maxOff;
                }
            }
            else
            {
                ref readonly Node fnN = ref TermAt(new ExprId(retNode.A));
                ref readonly Node a1N = ref TermAt(new ExprId(retNode.B));
                if (fnN.Tag == ExprKind.BVar && a1N.Tag == ExprKind.BVar && fnN.A <= 0xFFFFu && a1N.A <= 0xFFFFu)
                {
                    retTag = RetTagAppBVar1;
                    retPayload = fnN.A | (a1N.A << 16);
                }
                else if (fnN.Tag == ExprKind.App && a1N.Tag == ExprKind.BVar && a1N.A <= 0xFFu)
                {
                    ref readonly Node fn2N = ref TermAt(new ExprId(fnN.A));
                    ref readonly Node a0N = ref TermAt(new ExprId(fnN.B));
                    if (fn2N.Tag == ExprKind.BVar && a0N.Tag == ExprKind.BVar && fn2N.A <= 0xFFu && a0N.A <= 0xFFu)
                    {
                        retTag = RetTagAppBVar2;
                        retPayload = fn2N.A | (a0N.A << 8) | (a1N.A << 16);
                    }
                }
            }
        }

        if (_telescopeCount + 1 == _telescopes.Length)
            RetireThen(ref _telescopes, _telescopes.Length * 2);
        if (_telescopeCount >= _teleIndex.Length && _teleIndex.Length < 1 << 30)
        {
            int[] wider = LargePages.NewArray<int>(_teleIndex.Length * 2);
            LinkTelescopes(wider, uint.MaxValue);
            _retired.Add(_teleIndex);
            _teleIndex = wider;
        }
        int place = ++_telescopeCount, id = checked(place * HeaderStep);
        TelescopesCompiled++;
        RecordCodeId(rootPi);
        ref int bucket = ref _teleIndex[rootPi.Value & (uint)(_teleIndex.Length - 1)];
        _telescopes[place] = new TelescopeHeader(
            rootPi, cur, retAppHead, retAppOps, start, bucket, retPayload, (ushort)arity, retTag, retAppMaxOffset);
        bucket = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool IsSuccessor(uint actual, LevelId level)
        => _lv.IsSuccOf(new LevelId((int)actual), level) || SortLevelIsNormal(actual, _lv.Succ(level));

    // Domains that are a sort or a constant without levels. Few of them read the binder, so its place is
    // worked out there.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private bool MatchesLeafDomain(uint operand, ref TelescopeBinder binders, nint i, uint actual, uint sub)
    {
        // Three in four are a sort at a parameter, or at its successor.
        if (operand < SortConstDomain)
        {
            if (base.ValueAt(actual).Kind != ValKind.Sort) return false;
            if (sub == ValueStore.EmptySub)
                return base.ValueAt(actual).A == TermAt(Unsafe.Add(ref binders, i).Domain).A;
            int pName = (int)(operand & SortPayloadMask);
            ref readonly LevelSubNode s = ref base.SubAt(sub);
            LevelId ev;
            if (s.Param0 == pName) ev = s.Val0;
            else if (s.Param1 == pName) ev = s.Val1;
            else if (s.Param2 == pName) ev = s.Val2;
            else return MatchesSortLevelSlow(base.ValueAt(actual).A, Unsafe.Add(ref binders, i).Domain, sub);
            return operand >= SortSuccParamDomain
                ? _lv.IsEarlySuccOf(new LevelId((int)base.ValueAt(actual).A), ev) || IsSuccessor(base.ValueAt(actual).A, ev)
                : base.ValueAt(actual).A == (uint)ev.Value;
        }
        if (operand >= MonoDomain)
            return base.ValueAt(actual).Kind == ValKind.NeuConst && base.ValueAt(actual).A == (operand ^ MonoDomain)
                && base.ValueAt(actual).B == ValueStore.EmptyLevelList;
        if (base.ValueAt(actual).Kind != ValKind.Sort) return false;
        if (operand < SortLevelDomain)
            return base.ValueAt(actual).A == (operand ^ SortConstDomain);
        return MatchesSortLevel(base.ValueAt(actual).A, new LevelId((int)(operand ^ SortLevelDomain)), sub);
    }

    // Any domain that is not an earlier register, and conversion when the type
    // found does not match it.
    private void MatchArgument(int binderIdx, TelescopeBinder binder, uint actual, ExprId arg, ReadOnlySpan<uint> prior, uint piSub, uint revEpoch)
    {
        uint operand = binder.Operand;
        bool matched = operand >= SortDomain
            ? MatchesLeafDomain(operand, ref binder, 0, actual, piSub)
            : operand < PatDomainBase
                ? MatchBinderApp(binderIdx, operand, actual, arg, prior, piSub)
                : MatchBinderGeneral(binderIdx, binder, actual, arg, prior, piSub);
        if (!matched) ConvertBinderMiss(_teleBinders[binderIdx], actual, arg, prior, piSub, revEpoch, prior.Length);
    }

    private bool MatchBinderGeneral(int binderIdx, TelescopeBinder b, uint actual, ExprId argExpr, ReadOnlySpan<uint> registers, uint sub)
    {
        uint operand = b.Operand;
        if (operand < WrapperDomainBase)
            return MatchPatRoot((int)(operand - PatDomainBase), actual, registers, sub, argExpr);
        if (operand < AppGeneralDomain)
            return MatchBinderWrapper((int)(operand - WrapperDomainBase), actual, argExpr, registers, sub);
        return MatchBinderOther(binderIdx, b, actual, argExpr, registers, sub);
    }

    // A domain that has no pattern yet answers no: the caller then writes it out and
    // compares. Matching it in place would read the same text and cost more.
    // Most binders dispatch to a compiled pattern or wrapper above. Keep the
    // remaining forms in a frame of their own: the dispatch then saves no
    // registers before its tail call.
    private bool MatchBinderOther(int binderIdx, TelescopeBinder b, uint actual, ExprId argExpr, ReadOnlySpan<uint> registers, uint sub)
    {
        uint operand = b.Operand;
        if (operand >= ArrowBVarBase)
        {
            ref readonly ValNode value = ref base.ValueAt(actual);
            if (value.Kind != ValKind.ForallConst) return false;
            if (operand >= ArrowPropBase)
            {
                uint a = operand - ArrowPropBase;
                if (a >= (uint)registers.Length) return false;
                ref readonly ValNode cod = ref base.ValueAt(value.B);
                if (cod.Kind != ValKind.Sort || cod.A != 0) return false;
                uint expA = registers[registers.Length - 1 - (int)a];
                return value.A == expA || base.HasDefEqPos(value.A, expA) || ConvertArrowPart(value.A, expA, argExpr);
            }
            uint code = operand - ArrowBVarBase;
            uint domReg = code >> 5;
            uint codReg = (code & 31u) + 1u;
            if (domReg >= (uint)registers.Length || codReg > (uint)registers.Length) return false;
            uint expDom = registers[registers.Length - 1 - (int)domReg];
            uint expCod = registers[registers.Length - (int)codReg];
            uint actDom = value.A;
            uint actCod = value.B;
            return (actDom == expDom || base.HasDefEqPos(actDom, expDom) || ConvertArrowPart(actDom, expDom, argExpr))
                && (actCod == expCod || base.HasDefEqPos(actCod, expCod) || ConvertArrowPart(actCod, expCod, argExpr));
        }
        if (operand is AppGeneralDomain or GeneralDomain)
        {
            if (_teleBinders[binderIdx].Operand == operand)
            {
                uint known = KnownPatternOperand(b.Domain);
                _teleBinders[binderIdx].Operand = known != 0 ? known
                    : operand == AppGeneralDomain ? AppSeenLast - (uint)(AppPatternUse - 2) : GeneralSeenOnce;
                if (known != 0) return MatchPatRoot((int)(known - PatDomainBase), actual, registers, sub, argExpr);
            }
            return false;
        }
        if ((operand >= AppSeenOnce && operand < AppSeenLast)
            || (operand >= GeneralSeenOnce && operand < GeneralSeenLast))
        {
            if (_teleBinders[binderIdx].Operand == operand)
                _teleBinders[binderIdx].Operand = operand + 1;
            return false;
        }
        if (operand == AppSeenLast || operand == GeneralSeenLast)
        {
            uint curOp = _teleBinders[binderIdx].Operand;
            if (curOp != operand)
            {
                if (curOp - PatDomainBase < WrapperDomainBase - PatDomainBase)
                    return MatchPatRoot((int)(curOp - PatDomainBase), actual, registers, sub, argExpr);
                if (curOp - WrapperDomainBase < AppGeneralDomain - WrapperDomainBase)
                    return MatchBinderWrapper((int)(curOp - WrapperDomainBase), actual, argExpr, registers, sub);
                return false;
            }
            uint compiled = TryCompileDomainOperand(b.Domain, isApp: operand == AppSeenLast);
            _teleBinders[binderIdx].Operand = compiled;
            if (compiled - PatDomainBase < WrapperDomainBase - PatDomainBase)
                return MatchPatRoot((int)(compiled - PatDomainBase), actual, registers, sub, argExpr);
            if (compiled - WrapperDomainBase < AppGeneralDomain - WrapperDomainBase)
                return MatchBinderWrapper((int)(compiled - WrapperDomainBase), actual, argExpr, registers, sub);
        }
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ConvertArrowPart(uint actual, uint expected, ExprId argExpr)
    {
        bool setEager = !_eagerReduce && IsEagerReduceApp(argExpr);
        if (setEager)
        {
            _eagerReduce = true;
            try { return IsDefEq(actual, expected); }
            finally { _eagerReduce = false; }
        }
        return IsDefEq(actual, expected);
    }

    private uint TryCompileDomainOperand(ExprId domain, bool isApp)
    {
        if (isApp)
        {
            uint wrapped = TryCompileWrapperOperand(domain);
            if (wrapped != 0) return wrapped;
        }
        int patRoot = PatternOf(domain);
        if (patRoot >= 0 && (uint)patRoot < WrapperDomainBase - PatDomainBase)
            return PatDomainBase + (uint)patRoot;
        return isApp ? AppFallbackDomain : GeneralFallbackDomain;
    }

    private uint TryCompileWrapperOperand(ExprId domain)
    {
        if ((uint)_teleWrapperCount >= AppGeneralDomain - WrapperDomainBase) return 0;
        ref readonly Node dn = ref TermAt(domain);
        if (dn.Tag != ExprKind.App) return 0;
        ExprId head = new(dn.C);
        ref readonly Node hn = ref TermAt(head);
        if (hn.Tag != ExprKind.Const) return 0;
        int raw = (int)hn.A;
        ref WrapperSlot slot = ref _wrapperSlots[(uint)raw & WrapperCacheMask];
        if (slot.Epoch != _envCacheEpoch || slot.NameRaw != raw)
        {
            ConstantInfo? found = _env.Find(new NameId(raw));
            slot.Epoch = _envCacheEpoch;
            slot.NameRaw = raw;
            slot.Definition = found;
            slot.Arity = found is null ? 0 : WrapperShape(found, out slot.Pick);
        }
        int arity = slot.Arity;
        if (arity == 0) return 0;

        int supplied = 0;
        for (ExprId walk = domain; supplied <= arity && _a.Kind(walk) == ExprKind.App; walk = new(TermAt(walk).A))
            supplied++;
        if (supplied != arity) return 0;

        int pick = slot.Pick;
        ExprId argApp = domain;
        for (int skip = arity - 1 - pick; skip > 0; skip--)
            argApp = new(TermAt(argApp).A);
        ExprId innerExpr = new(TermAt(argApp).B);
        uint innerOp = CompileInnerOperand(innerExpr);

        if (_teleWrapperCount == _teleWrappers.Length)
            RetireThen(ref _teleWrappers, _teleWrappers.Length * 2);
        int wIdx = _teleWrapperCount++;
        _teleWrappers[wIdx] = new TeleWrapper(raw, arity, pick, innerOp, head, innerExpr);
        return WrapperDomainBase + (uint)wIdx;
    }

    private uint CompileInnerOperand(ExprId expr)
    {
        ref readonly Node d = ref TermAt(expr);
        switch (d.Tag)
        {
            case ExprKind.BVar when d.A < AppDomainBase:
                return d.A;
            case ExprKind.Const when d.B == 0 && d.A < MonoDomain:
                return MonoDomain | d.A;
            case ExprKind.Sort when d.A < (1u << 28):
                return SortLevelDomain | d.A;
            case ExprKind.App:
            {
                ApplicationCode code = Program(expr, in d);
                if ((long)code.Operands > 0 && (uint)_teleAppCount < (PatDomainBase - AppDomainBase) / AppStep)
                {
                    ref readonly Node hn = ref TermAt(code.Head);
                    if (hn.A < (1u << 30))
                    {
                        uint nameAndFlags = hn.A
                            | (hn.B == 0 ? (1u << 31) : 0u)
                            | ((hn.Flags & ExprTraits.HasLevelParam) != 0 ? (1u << 30) : 0u);
                        if (_teleAppCount == _teleApps.Length)
                            RetireThen(ref _teleApps, _teleApps.Length * 2);
                        int appIdx = _teleAppCount++;
                        _teleApps[appIdx] = new TelescopeApp(code.Head, nameAndFlags, code.Operands, hn.B);
                        return AppDomainBase + (uint)appIdx * AppStep;
                    }
                }
                int patRoot = PatternOf(expr);
                if (patRoot >= 0 && (uint)patRoot < WrapperDomainBase - PatDomainBase)
                    return PatDomainBase + (uint)patRoot;
                return AppFallbackDomain;
            }
            case ExprKind.ForallE:
            {
                int patRoot = PatternOf(expr);
                if (patRoot >= 0 && (uint)patRoot < WrapperDomainBase - PatDomainBase)
                    return PatDomainBase + (uint)patRoot;
                return GeneralFallbackDomain;
            }
            default:
                return GeneralFallbackDomain;
        }
    }

    private bool MatchBinderWrapper(int wrapperIdx, uint actual, ExprId argExpr, ReadOnlySpan<uint> registers, uint sub)
    {
        TeleWrapper w = _teleWrappers[wrapperIdx];
        ref WrapperSlot slot = ref _wrapperSlots[(uint)w.NameRaw & WrapperCacheMask];
        if (slot.Epoch != _envCacheEpoch || slot.NameRaw != w.NameRaw)
        {
            ConstantInfo? found = _env.Find(new NameId(w.NameRaw));
            slot.Epoch = _envCacheEpoch;
            slot.NameRaw = w.NameRaw;
            slot.Definition = found;
            slot.Arity = found is null ? 0 : WrapperShape(found, out slot.Pick);
        }
        if (slot.Arity != w.Arity || slot.Pick != w.Pick) return false;
        ConstantInfo? info = FindConstant(new NameId(w.NameRaw));
        if (info is null || !ReferenceEquals(slot.Definition, info)
            || _a.LevelList((int)TermAt(w.HeadExpr).B).Length != info.LevelParams.Length)
            return false;

        uint inner = w.InnerOperand;
        if (inner < AppDomainBase)
        {
            if (inner >= (uint)registers.Length) return false;
            uint expected = registers[registers.Length - 1 - (int)inner];
            return actual == expected || base.HasDefEqPos(actual, expected);
        }
        if (inner >= SortDomain)
        {
            ref readonly ValNode value = ref base.ValueAt(actual);
            if (inner >= MonoDomain)
                return value.Kind == ValKind.NeuConst && value.A == (inner ^ MonoDomain)
                    && value.B == ValueStore.EmptyLevelList;
            return value.Kind == ValKind.Sort
                && MatchesSortLevel(value.A, new LevelId((int)(inner ^ SortLevelDomain)), sub);
        }
        if (inner >= AppDomainBase && inner < PatDomainBase)
            return MatchBinderApp(-1, inner, actual, argExpr, registers, sub);
        if (inner >= PatDomainBase && inner < WrapperDomainBase)
            return MatchPatRoot((int)(inner - PatDomainBase), actual, registers, sub, argExpr);
        return false;
    }

    // The pattern of a term, or -1. Like a plan it depends on the syntax below its root alone,
    // and many telescopes have the same domain. Kept and dropped by the rules of the plans.
    private int PatternOf(ExprId root)
    {
        bool permanent = root.Value < (uint)_a.ScratchStart;
        ref PlanMemo memo = ref _patternMemo[root.Value & (uint)(_patternMemo.Length - 1)];
        // The first pattern has the number zero, so the memo holds one more.
        if (permanent && memo.Plan != 0 && memo.Expr == root.Value)
            return memo.Plan == PatternRefused ? -1 : memo.Plan - 1;
        int compiled = TryCompilePatTree(root);
        if (permanent)
        {
            RecordCodeId(root);
            memo = new PlanMemo { Expr = root.Value, Plan = compiled < 0 ? PatternRefused : compiled + 1 };
        }
        return compiled;
    }

    // The operand of a domain that another telescope has a pattern for, or 0.
    private uint KnownPatternOperand(ExprId domain)
    {
        ref readonly PlanMemo memo = ref _patternMemo[domain.Value & (uint)(_patternMemo.Length - 1)];
        if (memo.Expr != domain.Value || memo.Plan <= 0 || domain.Value >= (uint)_a.ScratchStart) return 0;
        uint pattern = (uint)memo.Plan - 1;
        return pattern < WrapperDomainBase - PatDomainBase ? PatDomainBase + pattern : 0;
    }

    private int TryCompilePatTree(ExprId root)
    {
        CodeStore<TelePatNode>? shared = SharedCodeFor(root)?.Patterns;
        if (shared is not null && shared.TryFind(root.Value, out ReadOnlySpan<TelePatNode> known)) return AdoptPattern(known);
        int savedCount = _telePatCount;
        int rootIdx = AllocPatSlots(1);
        int budget = MaxTelePatNodes;
        if (!CompilePatInto(rootIdx, root, shift: 0, ref budget))
        {
            _telePatCount = savedCount;
            shared?.Refuse(root.Value);
            return -1;
        }
        if (shared is not null) SharePattern(shared, root.Value, rootIdx);
        return rootIdx;
    }

    private int AllocPatSlots(int count)
    {
        int start = _telePatCount;
        int next = start + count;
        if (next > _telePats.Length)
            RetireThen(ref _telePats, Math.Max(_telePats.Length * 2, next));
        _telePatCount = next;
        return start;
    }

    private bool CompilePatInto(int dstIdx, ExprId expr, int shift, ref int budget)
    {
        if (--budget < 0) return false;
        ref readonly Node node = ref TermAt(expr);
        switch (node.Tag)
        {
            case ExprKind.BVar:
                if (node.A < (uint)shift) return false;
                _telePats[dstIdx] = new TelePatNode(TelePatKind.BVar, 0, 0, node.A - (uint)shift, 0, 0);
                return true;

            case ExprKind.Const:
                if (node.B == 0)
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.MonoConst, TeleFlagMono, 0, node.A, 0, node.A);
                else
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.PolyConst,
                        (node.Flags & ExprTraits.HasLevelParam) != 0 ? TeleFlagHasLevelParam : (byte)0,
                        0, expr.Value, node.B, node.A);
                return true;

            case ExprKind.Sort:
                _telePats[dstIdx] = new TelePatNode(TelePatKind.Sort, 0, 0, node.A, 0, 0);
                return true;

            case ExprKind.Lit:
                _telePats[dstIdx] = new TelePatNode(TelePatKind.Lit, 0, 0, expr.Value, 0, 0);
                return true;

            case ExprKind.App:
            {
                if (node.Loose == 0)
                {
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.Closed,
                        (node.Flags & ExprTraits.HasLevelParam) != 0 ? (byte)1 : (byte)0,
                        0, expr.Value, 0, 0);
                    return true;
                }
                Unsafe.SkipInit(out Spine32 argBuf);
                Span<ExprId> argExprs = argBuf;
                int start = 32;
                ExprId walk = expr;
                while (true)
                {
                    ref readonly Node wn = ref TermAt(walk);
                    if (wn.Tag != ExprKind.App) break;
                    if (--start < 0) return false;
                    argExprs[start] = new ExprId(wn.B);
                    walk = new ExprId(wn.A);
                }
                int arity = 32 - start;
                if (arity > TeleArityMask) return false;
                ref readonly Node hn = ref TermAt(walk);
                if (hn.Tag == ExprKind.Const)
                {
                    int childStart = AllocPatSlots(arity);
                    bool mono = hn.B == 0;
                    byte aux = (byte)(arity | (mono ? TeleFlagMono : 0)
                        | ((hn.Flags & ExprTraits.HasLevelParam) != 0 ? TeleFlagHasLevelParam : 0));
                    ushort srcListShort = !mono && hn.B <= ushort.MaxValue ? (ushort)hn.B : (ushort)0;
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.AppConst, aux, srcListShort,
                        mono ? hn.A : walk.Value, (uint)childStart, hn.A);
                    for (int k = 0; k < arity; k++)
                    {
                        if (!CompilePatInto(childStart + k, argExprs[start + k], shift, ref budget))
                            return false;
                    }
                    return true;
                }
                if (hn.Tag == ExprKind.BVar && hn.A >= (uint)shift)
                {
                    int childStart = AllocPatSlots(arity);
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.AppBVar, (byte)arity, 0,
                        hn.A - (uint)shift, (uint)childStart, 0);
                    for (int k = 0; k < arity; k++)
                    {
                        if (!CompilePatInto(childStart + k, argExprs[start + k], shift, ref budget))
                            return false;
                    }
                    return true;
                }
                if (shift == 0)
                {
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.ExprFallback, 0, 0, expr.Value, 0, 0);
                    return true;
                }
                return false;
            }

            case ExprKind.ForallE:
            {
                if (node.Loose == 0)
                {
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.Closed,
                        (node.Flags & ExprTraits.HasLevelParam) != 0 ? (byte)1 : (byte)0,
                        0, expr.Value, 0, 0);
                    return true;
                }
                ExprId bodyExpr = new(node.B);
                if (_a.UsesBVar0(bodyExpr))
                {
                    // Never compile a root-level dependent ForallE as ExprFallback (pointless);
                    // allow it as a child of an AppConst so outer inductive matching still fires.
                    if (shift == 0 && budget < MaxTelePatNodes - 1)
                    {
                        _telePats[dstIdx] = new TelePatNode(TelePatKind.ExprFallback, 0, 0, expr.Value, 0, 0);
                        return true;
                    }
                    return false;
                }
                int pair = AllocPatSlots(2);
                _telePats[dstIdx] = new TelePatNode(TelePatKind.Arrow, 0, 0, (uint)pair, (uint)(pair + 1), 0);
                return CompilePatInto(pair, new ExprId(node.A), shift, ref budget)
                    && CompilePatInto(pair + 1, bodyExpr, shift + 1, ref budget);
            }

            case ExprKind.Proj:
            {
                if (node.Loose == 0)
                {
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.Closed,
                        (node.Flags & ExprTraits.HasLevelParam) != 0 ? (byte)1 : (byte)0,
                        0, expr.Value, 0, 0);
                    return true;
                }
                int child = AllocPatSlots(1);
                _telePats[dstIdx] = new TelePatNode(TelePatKind.Proj, 0, 0, node.A, node.B, (uint)child);
                return CompilePatInto(child, new ExprId(node.C), shift, ref budget);
            }

            case ExprKind.Lam:
            case ExprKind.LetE:
                if (shift == 0 && budget < MaxTelePatNodes - 1)
                {
                    _telePats[dstIdx] = new TelePatNode(TelePatKind.ExprFallback, 0, 0, expr.Value, 0, 0);
                    return true;
                }
                return false;

            default:
                return false;
        }
    }

    private bool MatchPat(int patIdx, uint actualVal, ReadOnlySpan<uint> revEnv, uint sub, bool allowIndConv, ExprId argExpr)
    {
        ref readonly TelePatNode p = ref Unsafe.Add(ref Table.First(in _telePats), patIdx);
        switch (p.Kind)
        {
            case TelePatKind.BVar:
            {
                if (p.A >= (uint)revEnv.Length) return false;
                uint expected = revEnv[revEnv.Length - 1 - (int)p.A];
                return actualVal == expected || base.HasDefEqPos(actualVal, expected);
            }
            case TelePatKind.MonoConst:
            {
                ref readonly ValNode vn = ref base.ValueAt(actualVal);
                return vn.Kind == ValKind.NeuConst && vn.A == p.A && vn.B == ValueStore.EmptyLevelList;
            }
            case TelePatKind.PolyConst:
            {
                ref readonly ValNode vn = ref base.ValueAt(actualVal);
                if (vn.Kind != ValKind.NeuConst || vn.A != p.C) return false;
                uint effSub = p.Aux != 0 ? sub : ValueStore.EmptySub;
                return EvalNonZeroList(p.B, effSub) == vn.B;
            }
            case TelePatKind.Sort:
            {
                ref readonly ValNode vn = ref base.ValueAt(actualVal);
                return vn.Kind == ValKind.Sort && MatchesSortLevel(vn.A, new LevelId((int)p.A), sub);
            }
            case TelePatKind.Lit:
                return actualVal == EvalLiteral(new ExprId(p.A));
            case TelePatKind.Closed:
            {
                uint effSub = p.Aux != 0 ? sub : ValueStore.EmptySub;
                uint c1 = base.KnownClosed(new ExprId(p.A), effSub);
                uint expected = c1 != 0 ? c1 : Eval(new ExprId(p.A), ValueStore.EmptyEnv, effSub);
                return actualVal == expected;
            }
            case TelePatKind.Arrow:
            {
                ref readonly ValNode vn = ref base.ValueAt(actualVal);
                if (vn.Kind != ValKind.ForallConst) return false;
                ref TelePatNode pats = ref Table.First(in _telePats);
                ref readonly TelePatNode pa = ref Unsafe.Add(ref pats, (int)p.A);
                bool okA;
                if (pa.Kind == TelePatKind.BVar)
                {
                    if (pa.A >= (uint)revEnv.Length) return false;
                    uint exp = revEnv[revEnv.Length - 1 - (int)pa.A];
                    okA = vn.A == exp || base.HasDefEqPos(vn.A, exp);
                }
                else if (pa.Kind == TelePatKind.MonoConst)
                {
                    ref readonly ValNode cv = ref base.ValueAt(vn.A);
                    okA = cv.Kind == ValKind.NeuConst && cv.A == pa.A && cv.B == ValueStore.EmptyLevelList;
                }
                else if (pa.Kind == TelePatKind.Sort)
                {
                    ref readonly ValNode cv = ref base.ValueAt(vn.A);
                    okA = cv.Kind == ValKind.Sort && MatchesSortLevel(cv.A, new LevelId((int)pa.A), sub);
                }
                else
                {
                    okA = MatchPat((int)p.A, vn.A, revEnv, sub, allowIndConv: false, default);
                }
                if (!okA) return false;
                ref readonly TelePatNode pb = ref Table.AtField(in _telePats, (int)p.B);
                if (pb.Kind == TelePatKind.BVar)
                {
                    if (pb.A >= (uint)revEnv.Length) return false;
                    uint exp = revEnv[revEnv.Length - 1 - (int)pb.A];
                    return vn.B == exp || base.HasDefEqPos(vn.B, exp);
                }
                if (pb.Kind == TelePatKind.MonoConst)
                {
                    ref readonly ValNode cv = ref base.ValueAt(vn.B);
                    return cv.Kind == ValKind.NeuConst && cv.A == pb.A && cv.B == ValueStore.EmptyLevelList;
                }
                if (pb.Kind == TelePatKind.Sort)
                {
                    ref readonly ValNode cv = ref base.ValueAt(vn.B);
                    return cv.Kind == ValKind.Sort && MatchesSortLevel(cv.A, new LevelId((int)pb.A), sub);
                }
                return MatchPat((int)p.B, vn.B, revEnv, sub, allowIndConv: false, default);
            }
            case TelePatKind.Proj:
            {
                ref readonly ValNode vn = ref base.ValueAt(actualVal);
                return vn.Kind == ValKind.NeuProj && vn.A == p.A && vn.B == p.B
                    && MatchPat((int)p.C, vn.C, revEnv, sub, allowIndConv: false, default);
            }
            case TelePatKind.AppConst:
                return allowIndConv
                    ? MatchPatRoot(patIdx, actualVal, revEnv, sub, argExpr)
                    : MatchPatExactly(patIdx, actualVal, ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), revEnv.Length), (uint)revEnv.Length, sub);
            case TelePatKind.AppBVar:
            {
                if (p.A >= (uint)revEnv.Length) return false;
                uint headVal = revEnv[revEnv.Length - 1 - (int)p.A];
                ref readonly ValNode vn = ref base.ValueAt(actualVal);
                if (vn.Kind != ValKind.NeuApp) return false;
                ref readonly ValNode hn = ref base.ValueAt(headVal);
                int arity = p.Aux;
                uint at;
                if (hn.Kind == ValKind.NeuApp)
                {
                    if (vn.A != hn.A || vn.C != hn.C + (uint)arity) return false;
                    uint[] pool = base.SpinePool;
                    for (int k = 0; k < (int)hn.C; k++)
                    {
                        uint l = pool[vn.B + k];
                        uint r = pool[hn.B + k];
                        if (l != r && !base.HasDefEqPos(l, r)) return false;
                    }
                    at = vn.B + hn.C;
                }
                else if (hn.Kind != ValKind.Lam)
                {
                    if (vn.A != headVal || vn.C != (uint)arity) return false;
                    at = vn.B;
                }
                else return false;

                int childStart = (int)p.B;
                ref uint poolPtr = ref Unsafe.Add(ref Table.First(in base.SpinePool), (nint)at);
                ref TelePatNode patBase = ref Unsafe.Add(ref Table.First(in _telePats), childStart);
                uint revLen = (uint)revEnv.Length;
                ref uint revLast = ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)revLen - 1);
                for (int k = 0; k < arity; k++)
                {
                    uint left = Unsafe.Add(ref poolPtr, k);
                    ref readonly TelePatNode ch = ref Unsafe.Add(ref patBase, k);
                    if (ch.Kind == TelePatKind.BVar)
                    {
                        if (ch.A >= revLen) return false;
                        uint expected = Unsafe.Add(ref revLast, -(nint)ch.A);
                        if (left != expected && !base.HasDefEqPos(left, expected)) return false;
                    }
                    else
                    {
                        if (!MatchPat(childStart + k, left, revEnv, sub, allowIndConv: false, default))
                            return false;
                        poolPtr = ref Unsafe.Add(ref Table.First(in base.SpinePool), (nint)at);
                        patBase = ref Unsafe.Add(ref Table.First(in _telePats), childStart);
                    }
                }
                return true;
            }
            default:
                return false;
        }
    }

    // The application at the root of a pattern. The first argument that does
    // not match is where conversion takes over.
    private bool MatchPatRoot(int patIdx, uint actualVal, ReadOnlySpan<uint> revEnv, uint sub, ExprId argExpr)
    {
        ref TelePatNode pats = ref Table.First(in _telePats);
        ref readonly TelePatNode p = ref Unsafe.Add(ref pats, (nuint)(uint)patIdx);
        if (p.Kind != TelePatKind.AppConst) return MatchPat(patIdx, actualVal, revEnv, sub, allowIndConv: true, argExpr);
        ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode value = ref ValNodes.After(ref nodes, (nint)actualVal);
        nint arity = p.Aux & TeleArityMask;
        if (value.Kind != ValKind.NeuApp || value.C != (uint)arity) return false;
        ref readonly ValNode head = ref ValNodes.After(ref nodes, (nint)value.A);
        if (head.Kind != ValKind.NeuConst || head.A != p.C) return false;
        uint levels = head.B;
        // Most heads have a level list, and one without levels never names a list.
        if (p.Extra != 0)
        {
            if (EvalNonZeroList(p.Extra, (p.Aux & TeleFlagHasLevelParam) != 0 ? sub : ValueStore.EmptySub) != levels) return false;
        }
        else if ((p.Aux & TeleFlagMono) != 0)
        {
            if (levels != ValueStore.EmptyLevelList) return false;
        }
        else if (EvalPlanConstHead(p.A, p.Aux, sub) != value.A) return false;

        uint count = (uint)revEnv.Length;
        ref uint regEnd = ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)count);
        ref uint spine = ref Table.AtField(in base.SpinePool, (nint)value.B);
        ref TelePatNode child = ref Unsafe.Add(ref pats, (nint)p.B);
        nint k = 0;
        // Mostly the first arguments, and often all, are variables with the very value that is
        // wanted. This loop calls nothing, so all it needs stays in registers.
        while (child.Kind == TelePatKind.BVar && child.A < count
            && Unsafe.Add(ref spine, k) == Unsafe.Add(ref regEnd, ~(nint)child.A))
        {
            child = ref Unsafe.Add(ref child, 1);
            if (++k == arity) return true;
        }
        do
        {
            uint left = Unsafe.Add(ref spine, k);
            if (child.Kind == TelePatKind.BVar)
            {
                if (child.A >= count) break;
                uint expected = Unsafe.Add(ref regEnd, ~(nint)child.A);
                if (left != expected && !base.HasDefEqPos(left, expected)) break;
            }
            else if (child.Kind == TelePatKind.AppConst)
            {
                if (!MatchPatExactly((int)p.B + (int)k, left, ref regEnd, count, sub)) break;
            }
            else if (child.Kind == TelePatKind.MonoConst)
            {
                ref readonly ValNode constant = ref ValNodes.At(ref Table.First(in base.NodeUnits), (nint)left);
                if (constant.Kind != ValKind.NeuConst || constant.A != child.A || constant.B != ValueStore.EmptyLevelList) break;
            }
            else if (!MatchPat((int)p.B + (int)k, left, revEnv, sub, allowIndConv: false, default)) break;
            child = ref Unsafe.Add(ref child, 1);
        } while (++k < arity);
        return k == arity
            || ConvertMatchedPatInductive(p.C, levels, (int)arity, (int)k, value.B + (uint)k, (int)p.B, argExpr, revEnv, sub);
    }

    // The parts of a pattern that MatchPatExactly has not looked at yet. Between two calls
    // nothing in here means anything.
    private readonly ulong[] _waitingPatterns = new ulong[MaxTelePatNodes];

    [InlineArray(MaxTelePatNodes)]
    private struct WaitingPatterns
    {
        private ulong _first;
    }

    // Whether a value below the root of a pattern matches its part exactly,
    // up to pairs already known equal. A mismatch there ends the match, so
    // nothing is said about where it was. Every node of a pattern waits at
    // most once, and the compiler makes at most MaxTelePatNodes of them.
    // Nodes, spines and patterns are only appended to, and a table that grows
    // leaves the old one as it was, so a reference taken before a level list
    // is substituted still reads the same words afterwards.
    // This method calls nothing except as its last step, so it keeps all it needs in
    // registers. What it has no answer for goes to MatchPatRest, which begins again with
    // the node reached here: a match only reads, so a node can be looked at twice.
    // Not marked against inlining: the last call of a method so marked is never a jump.
    private bool MatchPatExactly(int patIdx, uint actualVal, ref uint regEnd, uint count, uint sub)
    {
        nint waiting = 0;
        while (true)
        {
            ref TelePatNode pats = ref Table.First(in _telePats);
            ref readonly TelePatNode p = ref Unsafe.Add(ref pats, (nint)patIdx);
            if (p.Kind != TelePatKind.AppConst) goto Rest;
            ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
            ref readonly ValNode value = ref ValNodes.After(ref nodes, (nint)actualVal);
            nint arity = p.Aux & TeleArityMask;
            if (value.Kind != ValKind.NeuApp || value.C != (uint)arity) return false;
            ref readonly ValNode head = ref ValNodes.After(ref nodes, (nint)value.A);
            if (head.Kind != ValKind.NeuConst || head.A != p.C) return false;
            uint known;
            if (p.Extra != 0)
            {
                uint levelSub = (p.Aux & TeleFlagHasLevelParam) != 0 ? sub : ValueStore.EmptySub;
                if (levelSub == ValueStore.EmptySub)
                {
                    if (!base.TryGetIdentLevelList(p.Extra, out known)) goto Rest;
                }
                else if (!base.TryGetLevelListSubst(levelSub, p.Extra, out known)) goto Rest;
                if (known != head.B) return false;
            }
            else if ((p.Aux & TeleFlagMono) != 0)
            {
                if (head.B != ValueStore.EmptyLevelList) return false;
            }
            else
            {
                if (!base.TryGetEvalConst(new ExprId(p.A), (p.Aux & TeleFlagHasLevelParam) != 0 ? sub : ValueStore.EmptySub, out known)) goto Rest;
                if (known != value.A) return false;
            }
            ref uint spine = ref Table.AtField(in base.SpinePool, (nint)value.B);
            nint childStart = (nint)p.B;
            ref TelePatNode child = ref Unsafe.Add(ref pats, childStart);
            nint k = 0;
            do
            {
                uint left = Unsafe.Add(ref spine, k);
                if (child.Kind == TelePatKind.BVar)
                {
                    if (child.A >= count) return false;
                    uint expected = Unsafe.Add(ref regEnd, ~(nint)child.A);
                    if (left != expected && !base.HasDefEqPos(left, expected)) return false;
                }
                else if (child.Kind == TelePatKind.MonoConst)
                {
                    ref readonly ValNode constant = ref ValNodes.At(ref Table.First(in base.NodeUnits), (nint)left);
                    if (constant.Kind != ValKind.NeuConst || constant.A != child.A || constant.B != ValueStore.EmptyLevelList) return false;
                }
                else
                {
                    Unsafe.Add(ref Table.First(in _waitingPatterns), waiting) = ((ulong)left << 32) | (uint)(childStart + k);
                    waiting++;
                }
                child = ref Unsafe.Add(ref child, 1);
            } while (++k < arity);
            if (--waiting < 0) return true;
            ulong next = Unsafe.Add(ref Table.First(in _waitingPatterns), waiting);
            patIdx = (int)(uint)next;
            actualVal = (uint)(next >> 32);
        }

    Rest:
        return MatchPatRest(patIdx, actualVal, ref regEnd, count, sub, (int)waiting);
    }

    // The same with every case, from a node on, with the first so many of the parts that wait.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool MatchPatRest(int patIdx, uint actualVal, ref uint regEnd, uint count, uint sub, int parts)
    {
        Unsafe.SkipInit(out WaitingPatterns waiting);
        // Taken over before anything is called: a match further down has parts of its own.
        _waitingPatterns.AsSpan(0, parts).CopyTo(waiting);
        ref ulong bottom = ref Unsafe.As<WaitingPatterns, ulong>(ref waiting);
        ref ulong top = ref Unsafe.Add(ref bottom, parts);
        while (true)
        {
            ref TelePatNode pats = ref Table.First(in _telePats);
            ref readonly TelePatNode p = ref Unsafe.Add(ref pats, (nint)patIdx);
            if (p.Kind != TelePatKind.AppConst)
            {
                if (!MatchPat(patIdx, actualVal, MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref regEnd, -(nint)count), (int)count),
                    sub, allowIndConv: false, default)) return false;
            }
            else
            {
                ref NodeUnit nodes = ref Table.Before(in base.NodeUnits);
                ref readonly ValNode value = ref ValNodes.After(ref nodes, (nint)actualVal);
                int arity = p.Aux & TeleArityMask;
                if (value.Kind != ValKind.NeuApp || value.C != (uint)arity) return false;
                ref readonly ValNode head = ref ValNodes.After(ref nodes, (nint)value.A);
                if (head.Kind != ValKind.NeuConst || head.A != p.C) return false;
                uint levels = head.B;
                if (p.Extra != 0)
                {
                    if (EvalNonZeroList(p.Extra, (p.Aux & TeleFlagHasLevelParam) != 0 ? sub : ValueStore.EmptySub) != levels) return false;
                }
                else if ((p.Aux & TeleFlagMono) != 0)
                {
                    if (levels != ValueStore.EmptyLevelList) return false;
                }
                else if (EvalPlanConstHead(p.A, p.Aux, sub) != value.A) return false;
                ref uint spine = ref Table.AtField(in base.SpinePool, (nint)value.B);
                int childStart = (int)p.B;
                ref TelePatNode child = ref Unsafe.Add(ref pats, (nint)childStart);
                int k = 0;
                do
                {
                    uint left = Unsafe.Add(ref spine, k);
                    if (child.Kind == TelePatKind.BVar)
                    {
                        if (child.A >= count) return false;
                        uint expected = Unsafe.Add(ref regEnd, ~(nint)child.A);
                        if (left != expected && !base.HasDefEqPos(left, expected)) return false;
                    }
                    else if (child.Kind == TelePatKind.MonoConst)
                    {
                        ref readonly ValNode constant = ref ValNodes.After(ref nodes, (nint)left);
                        if (constant.Kind != ValKind.NeuConst || constant.A != child.A || constant.B != ValueStore.EmptyLevelList) return false;
                    }
                    else
                    {
                        top = ((ulong)left << 32) | (uint)(childStart + k);
                        top = ref Unsafe.Add(ref top, 1);
                    }
                    child = ref Unsafe.Add(ref child, 1);
                } while (++k < arity);
            }
            if (Unsafe.AreSame(ref top, ref bottom)) return true;
            top = ref Unsafe.Subtract(ref top, 1);
            patIdx = (int)(uint)top;
            actualVal = (uint)(top >> 32);
        }
    }

    private bool ConvertMatchedPatInductive(
        uint headName,
        uint headLevels,
        int arity,
        int pos,
        uint at,
        int childStart,
        ExprId argExpr,
        ReadOnlySpan<uint> revEnv,
        uint sub)
    {
        NameId name = new((int)headName);
        if (!IsPlain(name, out ConstantInfo? info) && (info = FindTaking(name, headLevels)) is null)
            return false;

        bool isInductive = info.Kind == ConstantKind.Inductive && VisibleNotProof(info, arity);
        if (!isInductive)
        {
            if (!ComparedByArguments(info.Kind))
                return false;
            return ConvertMatchedPatByCongruence(info.Kind == ConstantKind.Definition, arity, pos, at, childStart, argExpr, revEnv, sub);
        }

        ulong proofMask = _proofArgumentsMasked ? VisibleProofMask(info) : 0;
        bool setEager = !_eagerReduce && IsEagerReduceApp(argExpr);
        if (setEager)
        {
            _eagerReduce = true;
            try { return ConvertMatchedPatInductiveArgs(arity, pos, at, childStart, revEnv, sub, proofMask); }
            finally { _eagerReduce = false; }
        }
        return ConvertMatchedPatInductiveArgs(arity, pos, at, childStart, revEnv, sub, proofMask);
    }

    // Quot.lift computes like a recursor, so where proofs are kept apart it has to do that first (_restsOnProofs).
    private static bool ComparedByArguments(ConstantKind kind)
        => kind is ConstantKind.Definition or ConstantKind.Axiom or ConstantKind.Opaque || (kind == ConstantKind.Quot && LeanProfile.ProofMajorsAsWritten);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ConvertMatchedPatByCongruence(
        bool isDefinition,
        int arity,
        int pos,
        uint at,
        int childStart,
        ExprId argExpr,
        ReadOnlySpan<uint> revEnv,
        uint sub)
    {
        bool setEager = !_eagerReduce && IsEagerReduceApp(argExpr);
        if (setEager) _eagerReduce = true;
        if (!isDefinition || _earlyDeadline != long.MaxValue)
        {
            try { return ConvertMatchedPatInductiveArgs(arity, pos, at, childStart, revEnv, sub, 0); }
            finally { if (setEager) _eagerReduce = false; }
        }

        long left = _owner.EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0)
        {
            if (setEager) _eagerReduce = false;
            return false;
        }
        long startFuel = _fuelBurned;
        _earlyDeadline = startFuel > long.MaxValue - left ? long.MaxValue - 1 : startFuel + left;
        int latestRead = _subtreeMaxOrder;
        try
        {
            return ConvertMatchedPatInductiveArgs(arity, pos, at, childStart, revEnv, sub, 0);
        }
        catch (EarlyAbandoned)
        {
            ResumeAfterException(latestRead);
            return false;
        }
        finally
        {
            _earlyDeadline = long.MaxValue;
            _earlyStepsSpent += Math.Max(0L, _fuelBurned - startFuel);
            if (setEager) _eagerReduce = false;
        }
    }

    [MethodImpl(NativeCode.Inline)]
    private bool ConvertMatchedPatInductiveArgs(
        int arity,
        int pos,
        uint at,
        int childStart,
        ReadOnlySpan<uint> revEnv,
        uint sub,
        ulong proofMask)
    {
        for (int k = pos; k < arity; k++)
        {
            uint left = base.SpinePool[at++];
            if (k < 64 && ((proofMask >> k) & 1) != 0)
            {
                SkipProofArgument();
                continue;
            }
            if (k > pos && MatchPat(childStart + k, left, revEnv, sub, allowIndConv: false, default))
                continue;
            uint right = EvalPat(childStart + k, revEnv, sub);
            if (left != right && !IsDefEq(left, right))
                return false;
        }
        return true;
    }

    // Most parts of a pattern are variables, which need no call.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint EvalPatPart(int patIdx, ReadOnlySpan<uint> revEnv, uint sub)
    {
        ref readonly TelePatNode p = ref Unsafe.Add(ref Table.First(in _telePats), (nint)patIdx);
        if (p.Kind != TelePatKind.BVar || p.A >= (uint)revEnv.Length) return EvalPat(patIdx, revEnv, sub);
        CountStep();
        return Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), (nint)((uint)revEnv.Length - 1 - p.A));
    }

    private uint EvalPat(int patIdx, ReadOnlySpan<uint> revEnv, uint sub)
    {
        CountStep();
        Debug.Assert((uint)patIdx < (uint)_telePatCount, "Not the number of a pattern.");
        ref readonly TelePatNode p = ref Table.AtField(in _telePats, patIdx);
        switch (p.Kind)
        {
            case TelePatKind.BVar:
                return p.A >= (uint)revEnv.Length ? LooseArgument(p.A) : revEnv[revEnv.Length - 1 - (int)p.A];
            case TelePatKind.MonoConst:
                return base.MkConstMono(new NameId((int)p.A));
            case TelePatKind.PolyConst:
                return EvalPlanConstHead(p.A, p.Aux, sub);
            case TelePatKind.Sort:
                return p.A == 0 ? PropVal() : MkSort(EvalLevel(new LevelId((int)p.A), sub));
            case TelePatKind.Lit:
                return EvalLiteral(new ExprId(p.A));
            case TelePatKind.Closed:
            {
                uint effSub = p.Aux != 0 ? sub : ValueStore.EmptySub;
                uint c1 = base.KnownClosed(new ExprId(p.A), effSub);
                return c1 != 0 ? c1 : Eval(new ExprId(p.A), ValueStore.EmptyEnv, effSub);
            }
            case TelePatKind.Arrow:
                return base.MkForallConst(EvalPatPart((int)p.A, revEnv, sub), EvalPatPart((int)p.B, revEnv, sub));
            case TelePatKind.Proj:
                return base.MkProj(new NameId((int)p.A), p.B, EvalPatPart((int)p.C, revEnv, sub));
            case TelePatKind.AppConst:
            {
                uint fn = EvalPlanConstHead(p.A, p.Aux, sub);
                int arity = p.Aux & TeleArityMask;
                int childStart = (int)p.B;
                if (arity == 1) return base.InternApp1(fn, EvalPatPart(childStart, revEnv, sub));
                if (arity == 2) return base.InternApp2(fn, EvalPatPart(childStart, revEnv, sub), EvalPatPart(childStart + 1, revEnv, sub));
                if (arity == 3) return base.InternApp3(fn, EvalPatPart(childStart, revEnv, sub), EvalPatPart(childStart + 1, revEnv, sub), EvalPatPart(childStart + 2, revEnv, sub));
                if (arity == 4) return base.InternApp4(fn, EvalPatPart(childStart, revEnv, sub), EvalPatPart(childStart + 1, revEnv, sub), EvalPatPart(childStart + 2, revEnv, sub), EvalPatPart(childStart + 3, revEnv, sub));
                return EvalPatAppConstN(fn, childStart, arity, revEnv, sub);
            }
            case TelePatKind.AppBVar:
            {
                uint headVal = p.A >= (uint)revEnv.Length ? LooseArgument(p.A) : revEnv[revEnv.Length - 1 - (int)p.A];
                int arity = p.Aux;
                int childStart = (int)p.B;
                if (arity == 1)
                {
                    uint a0 = EvalPatPart(childStart, revEnv, sub);
                    if (base.ValueAt(headVal).Kind == ValKind.Lam)
                    {
                        Burn();
                        ref readonly ValNode lam = ref base.ValueAt(headVal);
                        ExprId bodyExpr = _a.BindingBody(new ExprId(lam.A));
                        return EvalSingleBind(bodyExpr, lam.B, lam.C, a0);
                    }
                    return base.MkApp1(headVal, a0);
                }
                return EvalPatAppBVarN(headVal, childStart, arity, revEnv, sub);
            }
            default:
                return EvalRev(new ExprId(p.A), revEnv, sub, NextRevEpoch());
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalPatAppConstN(uint fn, int childStart, int arity, ReadOnlySpan<uint> revEnv, uint sub)
    {
        Unsafe.SkipInit(out Spine32Val valBuf);
        Span<uint> vals = valBuf;
        var key = new ValueStore.SpineHash(fn, arity);
        for (int k = 0; k < arity; k++)
        {
            uint v = EvalPatPart(childStart + k, revEnv, sub);
            vals[k] = v;
            key.Add(v);
        }
        return base.InternSpine(fn, vals[..arity], key, headClosed: true);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalPatAppBVarN(uint headVal, int childStart, int arity, ReadOnlySpan<uint> revEnv, uint sub)
    {
        Unsafe.SkipInit(out Spine32Val valBuf);
        Span<uint> vals = valBuf;
        for (int k = 0; k < arity; k++)
            vals[k] = EvalPatPart(childStart + k, revEnv, sub);
        return base.ValueAt(headVal).Kind == ValKind.Lam
            ? ApplyPlanVal(headVal, vals[..arity])
            : base.MkApp(headVal, vals[..arity]);
    }

    // Evaluate a telescope binder's domain using its compiled operand/pattern
    // when available, avoiding EvalRev for compiled domains.
    private uint EvalBinderDomain(TelescopeBinder binder, ReadOnlySpan<uint> registers, uint piSub, ref uint revEpoch)
    {
        uint operand = binder.Operand;
        if (operand >= SortDomain)
        {
            CountStep();
            if (operand >= MonoDomain)
                return base.MkConstMono(new NameId((int)(operand ^ MonoDomain)));
            uint lvl = TermAt(binder.Domain).A;
            return lvl == 0 ? PropVal() : MkSort(EvalLevel(new LevelId((int)lvl), piSub));
        }
        if (operand - PatDomainBase < WrapperDomainBase - PatDomainBase)
            return EvalPat((int)(operand - PatDomainBase), registers, piSub);
        if (revEpoch == 0) revEpoch = NextRevEpoch();
        return EvalRev(binder.Domain, registers, piSub, revEpoch);
    }

    // Check an open lambda argument directly against a syntactic ForallE
    // binder domain in the telescope's register slice, avoiding EnvFrame
    // materialization, MkForall/MkForallConst interning, and InstForall.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckOpenLamAgainstForall(
        int binderIdx,
        ExprId term,
        uint envId,
        uint subId,
        TelescopeBinder binder,
        ReadOnlySpan<uint> revEnv,
        uint piSub,
        int argIndex)
    {
        // The parts of the function keep what their checks found. The function has no
        // entry of its own: too few are asked about again to pay for writing one.
        uint operand = binder.Operand;
        if (operand == GeneralDomain)
        {
            uint known = KnownPatternOperand(binder.Domain);
            _teleBinders[binderIdx].Operand = known != 0 ? known : GeneralSeenOnce;
            if (known != 0) operand = known;
        }
        else if (operand >= GeneralSeenOnce && operand < GeneralSeenLast)
        {
            _teleBinders[binderIdx].Operand = operand + 1;
        }
        else if (operand == GeneralSeenLast)
        {
            operand = TryCompileDomainOperand(binder.Domain, isApp: false);
            _teleBinders[binderIdx].Operand = operand;
        }

        ref readonly Node node = ref TermAt(term);
        ExprId lamBody = new(node.B);
        ExprKind bodyTag = _a.Kind(lamBody);
        if (bodyTag is not (ExprKind.Lam or ExprKind.LetE))
        {
            if (operand >= ArrowBVarBase && operand < SortDomain)
            {
                if (TryCheckOpenLamSingleArrowReg(term, in node, lamBody, bodyTag, operand, envId, subId, revEnv, argIndex))
                    return;
            }
            else if (operand - PatDomainBase < WrapperDomainBase - PatDomainBase)
            {
                int patIdx = (int)(operand - PatDomainBase);
                if (_telePats[patIdx].Kind == TelePatKind.Arrow)
                {
                    CheckOpenLamSingleArrowPat(term, in node, lamBody, bodyTag, patIdx, envId, subId, revEnv, piSub, argIndex);
                    return;
                }
            }
        }

        CheckOpenLamMulti(term, envId, subId, binder.Domain, revEnv, piSub, argIndex);
    }

    [MethodImpl(NativeCode.Inline)]
    private bool TryCheckOpenLamSingleArrowReg(
        ExprId term,
        in Node tn,
        ExprId bodyExpr,
        ExprKind bodyTag,
        uint operand,
        uint envId,
        uint subId,
        ReadOnlySpan<uint> revEnv,
        int argIndex)
    {
        uint expDom, expCod;
        if (operand >= ArrowPropBase)
        {
            uint a = operand - ArrowPropBase;
            if (a >= (uint)revEnv.Length) return false;
            expDom = revEnv[revEnv.Length - 1 - (int)a];
            expCod = PropVal();
        }
        else
        {
            uint code = operand - ArrowBVarBase;
            uint domReg = code >> 5;
            uint codReg = (code & 31u) + 1u;
            if (domReg >= (uint)revEnv.Length || codReg > (uint)revEnv.Length) return false;
            expDom = revEnv[revEnv.Length - 1 - (int)domReg];
            expCod = revEnv[revEnv.Length - (int)codReg];
        }

        Burn();
        // TryLookupCachedInfer knows no function that is open or under a level substitution.
        if (tn.Loose == 0 && subId == ValueStore.EmptySub
            && TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
        {
            ref readonly ValNode cv = ref base.ValueAt(cachedLamType);
            if (cv.Kind == ValKind.ForallConst && cv.A == expDom && cv.B == expCod)
                return true;
            uint expPi = base.MkForallConst(expDom, expCod);
            if (cachedLamType != expPi && !IsDefEq(cachedLamType, expPi))
                ThrowArgumentType(argIndex);
            return true;
        }

        uint domVal = EvaluateDomain(new ExprId(tn.A), envId, subId, check: true);
        if (domVal != expDom && !IsDefEq(domVal, expDom))
            ThrowArgumentType(argIndex);

        uint savedDepth = _depth;
        try
        {
            uint loc = OpenNamedLocal(domVal, bodyExpr);
            uint bodyEnv = base.EnvPush(envId, loc);
            uint actualVal = bodyTag == ExprKind.BVar
                ? TypeOf(base.EnvLookup(bodyEnv, TermAt(bodyExpr).A))
                : CheckBody(bodyExpr, in TermAt(bodyExpr), bodyEnv, subId);
            if (actualVal != expCod && !IsDefEq(actualVal, expCod))
                ThrowArgumentType(argIndex);
            return true;
        }
        finally
        {
            _depth = savedDepth;
        }
    }

    private void CheckOpenLamSingleArrowPat(
        ExprId term,
        in Node tn,
        ExprId bodyExpr,
        ExprKind bodyTag,
        int arrowPatIdx,
        uint envId,
        uint subId,
        ReadOnlySpan<uint> revEnv,
        uint piSub,
        int argIndex)
    {
        TelePatNode arrow = _telePats[arrowPatIdx];
        int domPat = (int)arrow.A;
        int codPat = (int)arrow.B;

        Burn();
        if (tn.Loose == 0 && subId == ValueStore.EmptySub
            && TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
        {
            if (!MatchPat(arrowPatIdx, cachedLamType, revEnv, piSub, allowIndConv: false, default))
            {
                uint expPi = EvalPat(arrowPatIdx, revEnv, piSub);
                if (cachedLamType != expPi && !IsDefEq(cachedLamType, expPi))
                    ThrowArgumentType(argIndex);
            }
            return;
        }

        ExprId domExpr = new(tn.A);
        uint domVal = EvaluateDomain(domExpr, envId, subId, check: true);
        uint expDom = EvalPat(domPat, revEnv, piSub);
        if (domVal != expDom && !IsDefEq(domVal, expDom))
            ThrowArgumentType(argIndex);

        uint savedDepth = _depth;
        try
        {
            uint loc = OpenNamedLocal(domVal, bodyExpr);
            uint bodyEnv = base.EnvPush(envId, loc);
            uint actualVal = bodyTag == ExprKind.BVar
                ? TypeOf(base.EnvLookup(bodyEnv, TermAt(bodyExpr).A))
                : CheckBody(bodyExpr, in TermAt(bodyExpr), bodyEnv, subId);
            uint expCod = EvalPat(codPat, revEnv, piSub);
            if (actualVal != expCod && !IsDefEq(actualVal, expCod))
                ThrowArgumentType(argIndex);
        }
        finally
        {
            _depth = savedDepth;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckOpenLamMulti(
        ExprId term,
        uint envId,
        uint subId,
        ExprId piExpr,
        ReadOnlySpan<uint> revEnv,
        uint piSub,
        int argIndex)
    {
        int n = revEnv.Length;
        if (n >= MaxTelePlanTemps)
        {
            uint exp = EvalRev(piExpr, revEnv, piSub, NextRevEpoch());
            CheckTerm(term, envId, subId, exp, null, argIndex: argIndex);
            return;
        }
        int tempBase = _planTempTop;
        if (tempBase + MaxTelePlanTemps > _planTempBuf.Length) GrowPlanTempBuf(tempBase + MaxTelePlanTemps);
        _planTempTop = tempBase + MaxTelePlanTemps;
        Span<uint> ext = _planTempBuf.AsSpan(tempBase, MaxTelePlanTemps);
        revEnv.CopyWords(ext);
        uint savedDepth = _depth;
        uint revEpoch = 0;
        try
        {
            while (n < ext.Length)
            {
                ref readonly Node tn = ref TermAt(term);
                if (tn.Tag != ExprKind.Lam) break;
                ref readonly Node pn = ref TermAt(piExpr);
                if (pn.Tag != ExprKind.ForallE) break;

                Burn();
                if (tn.Loose == 0 && subId == ValueStore.EmptySub
                    && TryLookupCachedInfer(term, envId, subId, checkMode: true, out uint cachedLamType))
                {
                    if (revEpoch == 0) revEpoch = NextRevEpoch();
                    uint expPi = EvalRev(piExpr, ext[..n], piSub, revEpoch);
                    if (cachedLamType != expPi && !IsDefEq(cachedLamType, expPi))
                        ThrowArgumentType(argIndex);
                    return;
                }

                ExprId domExpr = new(tn.A);
                uint domVal = EvaluateDomain(domExpr, envId, subId, check: true);
                ExprId expDomExpr = new(pn.A);
                // Written out and compared by number: a match in place reads the same text and saves less than it costs.
                if (revEpoch == 0) revEpoch = NextRevEpoch();
                uint expDom = EvalRev(expDomExpr, ext[..n], piSub, revEpoch);
                if (domVal != expDom && !IsDefEq(domVal, expDom))
                    ThrowArgumentType(argIndex);

                ExprId piBody = new(pn.B);
                term = new(tn.B);
                uint loc = OpenNamedLocal(domVal, term, piBody);
                ext[n++] = _a.UsesBVar0(piBody) ? loc : ValueStore.DummyVal;
                envId = base.EnvPush(envId, loc);
                piExpr = piBody;
            }

            ref readonly Node remTn = ref TermAt(term);
            if (remTn.Tag is ExprKind.Lam or ExprKind.LetE)
            {
                if (revEpoch == 0) revEpoch = NextRevEpoch();
                uint expRem = EvalRev(piExpr, ext[..n], piSub, revEpoch);
                CheckTermCore(term, envId, subId, expRem, null, allowEagerReduce: false, argIndex: argIndex);
                return;
            }

            uint actualVal = remTn.Tag == ExprKind.BVar
                ? TypeOf(base.EnvLookup(envId, remTn.A))
                : CheckBody(term, in remTn, envId, subId);
            ref readonly Node last = ref TermAt(piExpr);
            if (last.Tag == ExprKind.App && TermAt(new ExprId(last.C)) is { Tag: ExprKind.BVar } fn && fn.A < (uint)n
                && base.ValueAt(ext[n - 1 - (int)fn.A]).Kind == ValKind.Lam)
            {
                // A motive with its arguments. Nothing matches it before it is reduced.
                if (revEpoch == 0) revEpoch = NextRevEpoch();
                CountStep();
                uint expApp = last.A == last.C
                    ? EvalRevApp1(new ExprId(last.A), new ExprId(last.B), ext[..n], piSub, revEpoch)
                    : _a.Kind(new ExprId(TermAt(new ExprId(last.A)).A)) != ExprKind.App
                        ? EvalRevApp2(piExpr, new ExprId(last.A), ext[..n], piSub, revEpoch)
                        : EvalRevAppMulti(piExpr, new ExprId(last.A), ext[..n], piSub, revEpoch);
                if (actualVal != expApp && !IsDefEq(actualVal, expApp))
                    ThrowArgumentType(argIndex);
            }
            else
            {
                if (revEpoch == 0) revEpoch = NextRevEpoch();
                uint expRem = EvalRev(piExpr, ext[..n], piSub, revEpoch);
                if (actualVal != expRem && !IsDefEq(actualVal, expRem))
                    ThrowArgumentType(argIndex);
            }
        }
        finally
        {
            _depth = savedDepth;
            _planTempTop = tempBase;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ConvertBinderMiss(
        TelescopeBinder binder,
        uint actualVal,
        ExprId argExpr,
        ReadOnlySpan<uint> registers,
        uint piSub,
        uint revEpoch,
        int index)
    {
        ExprId domExpr = binder.Domain;
        uint operand = binder.Operand;
        uint domVal;
        if (operand >= SortDomain)
        {
            if (operand >= MonoDomain)
            {
                CountStep();
                domVal = EvalConst(domExpr, in TermAt(domExpr), piSub);
            }
            else
            {
                CountStep();
                uint lvl = TermAt(domExpr).A;
                domVal = lvl == 0 ? PropVal() : MkSort(EvalLevel(new LevelId((int)lvl), piSub));
            }
        }
        else if (operand - AppDomainBase < PatDomainBase - AppDomainBase)
        {
            ref readonly TelescopeApp app = ref TelescopeAppAt(operand);
            domVal = app.MaxOffset <= (uint)registers.Length
                ? GatherRetApp(app.Head, app.HeadNameAndFlags, app.Operands, registers, piSub)
                : Gather<RegisterOperand>(new ApplicationCode(0, app.Head, app.Operands), ValueStore.EmptyEnv, piSub, registers);
        }
        else if (operand - PatDomainBase < WrapperDomainBase - PatDomainBase)
        {
            domVal = EvalPat((int)(operand - PatDomainBase), registers, piSub);
        }
        else if (operand >= ArrowBVarBase)
        {
            if (operand >= ArrowPropBase)
            {
                uint a = operand - ArrowPropBase;
                domVal = a < (uint)registers.Length
                    ? base.MkForallConst(registers[registers.Length - 1 - (int)a], PropVal())
                    : EvalRev(domExpr, registers, piSub, revEpoch == 0 ? NextRevEpoch() : revEpoch);
            }
            else
            {
                uint code = operand - ArrowBVarBase;
                uint domReg = code >> 5;
                uint codReg = (code & 31u) + 1u;
                domVal = domReg < (uint)registers.Length && codReg <= (uint)registers.Length
                    ? base.MkForallConst(registers[registers.Length - 1 - (int)domReg], registers[registers.Length - (int)codReg])
                    : EvalRev(domExpr, registers, piSub, revEpoch == 0 ? NextRevEpoch() : revEpoch);
            }
        }
        else
        {
            if (revEpoch == 0) revEpoch = NextRevEpoch();
            if (operand - WrapperDomainBase < AppGeneralDomain - WrapperDomainBase)
                domExpr = WrappedDomain((int)(operand - WrapperDomainBase), actualVal, domExpr);
            domVal = EvalRev(domExpr, registers, piSub, revEpoch);
        }
        ConvertArgument(actualVal, domVal, argExpr, index);
    }

    // Unwrap a wrapper domain (autoParam, optParam, outParam) before conversion only when
    // Lean's own comparison would unfold the wrapper first: the wrapper is an Abbrev that
    // returns one of its arguments, and the actual type is already in whnf_core and not an Abbrev.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ExprId WrappedDomain(int wrapperIdx, uint actualVal, ExprId domExpr)
    {
        TeleWrapper w = _teleWrappers[wrapperIdx];
        ref readonly ValNode actual = ref base.ValueAt(actualVal);
        ValKind kind = actual.Kind;
        if (kind == ValKind.NeuApp)
        {
            ref readonly ValNode head = ref base.ValueAt(actual.A);
            if (head.Kind == ValKind.NeuConst)
            {
                if (head.A == (uint)w.NameRaw) return domExpr;
                ConstantInfo? actInfo = FindConstant(new NameId((int)head.A));
                if (actInfo is null) return domExpr;
                ConstantKind ak = actInfo.Kind;
                if (ak == ConstantKind.Definition)
                {
                    if (actInfo.Reducibility == ReducibilityKind.Abbrev
                        || (_nat is not null && IsAcceleratedNatOp(actInfo.Name)))
                        return domExpr;
                }
                else if (ak is not (ConstantKind.Inductive or ConstantKind.Constructor or ConstantKind.Axiom or ConstantKind.Theorem))
                {
                    return domExpr;
                }
            }
            else if (head.Kind != ValKind.NeuLocal)
            {
                return domExpr;
            }
        }
        else if (kind == ValKind.NeuConst)
        {
            if (actual.A == (uint)w.NameRaw) return domExpr;
            ConstantInfo? actInfo = FindConstant(new NameId((int)actual.A));
            if (actInfo is null) return domExpr;
            ConstantKind ak = actInfo.Kind;
            if (ak == ConstantKind.Definition)
            {
                if (actInfo.Reducibility == ReducibilityKind.Abbrev) return domExpr;
            }
            else if (ak is not (ConstantKind.Inductive or ConstantKind.Constructor or ConstantKind.Axiom or ConstantKind.Theorem))
            {
                return domExpr;
            }
        }
        else if (kind is ValKind.NeuProj or ValKind.NeuMVar)
        {
            return domExpr;
        }
        return IsAbbrevWrapper(in w) ? w.InnerExpr : domExpr;
    }

    private bool IsAbbrevWrapper(in TeleWrapper w)
    {
        ref WrapperSlot slot = ref _wrapperSlots[(uint)w.NameRaw & WrapperCacheMask];
        if (slot.Epoch != _envCacheEpoch || slot.NameRaw != w.NameRaw)
        {
            ConstantInfo? found = _env.Find(new NameId(w.NameRaw));
            slot.Epoch = _envCacheEpoch;
            slot.NameRaw = w.NameRaw;
            slot.Definition = found;
            slot.Arity = found is null ? 0 : WrapperShape(found, out slot.Pick);
        }
        return slot.Arity == w.Arity && slot.Pick == w.Pick
            && FindConstant(new NameId(w.NameRaw)) is { Reducibility: ReducibilityKind.Abbrev } info
            && ReferenceEquals(slot.Definition, info)
            && _a.LevelList((int)TermAt(w.HeadExpr).B).Length == info.LevelParams.Length;
    }

    // Accept a flat application domain when the type already has the same
    // head, levels and operand ids. This only reads, so any other outcome
    // can start again in MatchBinderApp, which also handles wrappers, lists
    // not yet substituted and conversion. Without calls it needs no saved
    // registers. regEnd is the address one past the last of count registers.
    //
    // As in MatchBinderApp, actualVal, its head and its spine belong to live
    // values of the current store and the operand comes from a compiled binder.
    // MaxOffset <= count keeps every operand read inside the registers.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private bool MatchesAppExactly(nuint operand, nuint actualVal, ref uint regEnd, int count, uint sub)
    {
        ref readonly ValNode actual = ref base.ValueAt(actualVal);
        ref readonly TelescopeApp app = ref TelescopeAppAt(operand);
        if (actual.Kind != ValKind.NeuApp || actual.C != app.Arity) return false;
        if (app.MaxOffset > (uint)count) return false;
        uint info = app.HeadNameAndFlags;
        if ((int)info < 0)
        {
            ref readonly ValNode head = ref base.ValueAt(actual.A);
            if (head.Kind != ValKind.NeuConst || head.A != (info & 0x3FFF_FFFFu) || head.B != ValueStore.EmptyLevelList)
                return false;
        }
        // One name with one list of levels is one value.
        else if (!base.TryGetEvalConst(app.Head, (info & (1u << 30)) != 0 ? sub : ValueStore.EmptySub, out uint expected)
            || expected != actual.A) return false;

        ref uint spine = ref Table.AtField(in base.SpinePool, (nint)actual.B);
        ulong ops = app.Operands;
        do
        {
            if (spine != Unsafe.Add(ref regEnd, -(nint)(byte)ops)) return false;
            spine = ref Unsafe.Add(ref spine, 1);
        } while ((ops >>= 8) != 0);
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MatchBinderApp(int binderIdx, nuint operand, uint actualVal, ExprId argExpr, ReadOnlySpan<uint> registers, uint sub)
    {
        ref NodeUnit nodesBase = ref Table.Before(in base.NodeUnits);
        ref readonly ValNode actual = ref ValNodes.After(ref nodesBase, (nint)actualVal);
        ref readonly TelescopeApp app = ref TelescopeAppAt(operand);
        uint nameAndFlags = app.HeadNameAndFlags;
        uint headName = nameAndFlags & 0x3FFF_FFFFu;
        if (actual.Kind != ValKind.NeuApp || actual.C != app.Arity)
            return TryUpgradeAppWrapper(binderIdx, headName, actualVal, argExpr, registers, sub);

        ref readonly ValNode headVal = ref ValNodes.After(ref nodesBase, (nint)actual.A);
        if (headVal.Kind != ValKind.NeuConst || headVal.A != headName)
            return TryUpgradeAppWrapper(binderIdx, headName, actualVal, argExpr, registers, sub);
        if ((nameAndFlags >> 31) != 0)
        {
            if (headVal.B != ValueStore.EmptyLevelList) return false;
        }
        else
        {
            uint effSub = ((nameAndFlags >> 30) & 1u) != 0 ? sub : ValueStore.EmptySub;
            if (EvalNonZeroList(app.SrcListId, effSub) != headVal.B) return false;
            // The next match finds its head at once.
            base.PutEvalConst(app.Head, effSub, actual.A);
        }

        // Level lookup cannot change the syntax program. Load the
        // register operands only after the head and its levels match.
        if (app.MaxOffset > (uint)registers.Length) return false;
        ulong ops = app.Operands;
        uint at = actual.B;
        ref uint poolPtr = ref Table.AtField(in base.SpinePool, (nint)at);
        ref uint regEnd = ref Unsafe.Add(ref MemoryMarshal.GetReference(registers), registers.Length);
        int pos = 0;
        do
        {
            uint left = Unsafe.Add(ref poolPtr, pos);
            uint right = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
            if (left != right)
                return MatchBinderAppMismatch(headVal.A, headVal.B, app.Arity, pos, at, ops, base.SpinePool, argExpr, registers);
            pos++;
        } while ((ops >>= 8) != 0);
        return true;
    }

    private bool MatchBinderAppMismatch(
        uint headName,
        uint headLevels,
        int arity,
        int pos,
        uint at,
        ulong ops,
        uint[] pool,
        ExprId argExpr,
        ReadOnlySpan<uint> registers)
    {
        ref uint poolPtr = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(pool), (nint)at);
        ref uint regEnd = ref Unsafe.Add(ref MemoryMarshal.GetReference(registers), registers.Length);
        do
        {
            uint left = Unsafe.Add(ref poolPtr, pos);
            uint right = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
            if (left != right && !base.HasDefEqPos(left, right))
                return ConvertMatchedInductiveApp(headName, headLevels, arity, pos, at + (uint)pos, ops, pool, argExpr, registers);
            pos++;
        } while ((ops >>= 8) != 0);
        return true;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryUpgradeAppWrapper(int binderIdx, uint headName, uint actualVal, ExprId argExpr, ReadOnlySpan<uint> registers, uint sub)
    {
        // Most heads are known to be no wrapper.
        if (binderIdx < 0) return false;
        ref readonly WrapperSlot slot = ref _wrapperSlots[headName & WrapperCacheMask];
        if (slot.Epoch == _envCacheEpoch && slot.NameRaw == (int)headName && slot.Arity == 0) return false;
        return TryUpgradeKnownWrapper(binderIdx, headName, actualVal, argExpr, registers, sub);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryUpgradeKnownWrapper(int binderIdx, uint headName, uint actualVal, ExprId argExpr, ReadOnlySpan<uint> registers, uint sub)
    {
        int raw = (int)headName;
        ref WrapperSlot slot = ref _wrapperSlots[(uint)raw & WrapperCacheMask];
        if (slot.Epoch != _envCacheEpoch || slot.NameRaw != raw)
        {
            ConstantInfo? found = _env.Find(new NameId(raw));
            slot.Epoch = _envCacheEpoch;
            slot.NameRaw = raw;
            slot.Definition = found;
            slot.Arity = found is null ? 0 : WrapperShape(found, out slot.Pick);
        }
        if (slot.Arity == 0) return false;
        uint wrapped = TryCompileWrapperOperand(_teleBinders[binderIdx].Domain);
        if (wrapped == 0) return false;
        _teleBinders[binderIdx].Operand = wrapped;
        return MatchBinderWrapper((int)(wrapped - WrapperDomainBase), actualVal, argExpr, registers, sub);
    }

    // When a binder's App(Const, BVar...) domain shares the exact head and
    // universe instance of a visible non-proof inductive family with the
    // argument's inferred type, convert the remaining arguments directly
    // without materializing the expected NeuApp in ValueStore.
    private bool ConvertMatchedInductiveApp(
        uint headName,
        uint headLevels,
        int arity,
        int pos,
        uint at,
        ulong ops,
        uint[] pool,
        ExprId argExpr,
        ReadOnlySpan<uint> registers)
    {
        NameId name = new((int)headName);
        if (!IsPlain(name, out ConstantInfo? info) && (info = FindTaking(name, headLevels)) is null)
            return false;

        bool isInductive = info.Kind == ConstantKind.Inductive && VisibleNotProof(info, arity);
        if (!isInductive)
        {
            if (!ComparedByArguments(info.Kind))
                return false;
            return ConvertMatchedAppByCongruence(info.Kind == ConstantKind.Definition, arity, pos, at, ops, pool, argExpr, registers);
        }

        ulong proofMask = _proofArgumentsMasked ? VisibleProofMask(info) : 0;
        bool setEager = !_eagerReduce && IsEagerReduceApp(argExpr);
        if (setEager)
        {
            _eagerReduce = true;
            try { return ConvertMatchedInductiveArgs(arity, pos, at, ops, pool, registers, proofMask); }
            finally { _eagerReduce = false; }
        }
        return ConvertMatchedInductiveArgs(arity, pos, at, ops, pool, registers, proofMask);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool ConvertMatchedAppByCongruence(
        bool isDefinition,
        int arity,
        int pos,
        uint at,
        ulong ops,
        uint[] pool,
        ExprId argExpr,
        ReadOnlySpan<uint> registers)
    {
        bool setEager = !_eagerReduce && IsEagerReduceApp(argExpr);
        if (setEager) _eagerReduce = true;
        if (!isDefinition || _earlyDeadline != long.MaxValue)
        {
            try { return ConvertMatchedInductiveArgs(arity, pos, at, ops, pool, registers, 0); }
            finally { if (setEager) _eagerReduce = false; }
        }

        long left = _owner.EarlyArgumentSteps - _earlyStepsSpent;
        if (left <= 0)
        {
            if (setEager) _eagerReduce = false;
            return false;
        }
        long startFuel = _fuelBurned;
        _earlyDeadline = startFuel > long.MaxValue - left ? long.MaxValue - 1 : startFuel + left;
        int latestRead = _subtreeMaxOrder;
        try
        {
            return ConvertMatchedInductiveArgs(arity, pos, at, ops, pool, registers, 0);
        }
        catch (EarlyAbandoned)
        {
            ResumeAfterException(latestRead);
            return false;
        }
        finally
        {
            _earlyDeadline = long.MaxValue;
            _earlyStepsSpent += Math.Max(0L, _fuelBurned - startFuel);
            if (setEager) _eagerReduce = false;
        }
    }

    [MethodImpl(NativeCode.Inline)]
    private bool ConvertMatchedInductiveArgs(
        int arity,
        int pos,
        uint at,
        ulong ops,
        uint[] pool,
        ReadOnlySpan<uint> registers,
        ulong proofMask)
    {
        while (pos < arity)
        {
            int offset = (byte)ops;
            if (offset > registers.Length) return false;
            uint left = pool[at++];
            uint right = registers[registers.Length - offset];
            if (left != right)
            {
                if (pos < 64 && ((proofMask >> pos) & 1) != 0)
                    SkipProofArgument();
                else if (!IsDefEq(left, right))
                    return false;
            }
            pos++;
            ops >>= 8;
        }
        return true;
    }

    // A validated closed application prefix (c p_0 .. p_{k-1}) supplies its
    // remaining syntactic telescope and pre-evaluated prefix registers for any
    // open application that extends it within the same session.
    private struct ClosedPrefixSlot
    {
        internal uint Generation;
        internal uint Expr;
        internal int TeleIndex;
        internal uint PiSub;
        internal int MaxOrder;
        internal uint Parameters;
        internal uint PoolAndMeta; // bits 0..23: PoolStart, bits 24..30: Arity, bit 31: AllMaterialized
    }

    private readonly ClosedPrefixSlot[] _closedPrefixes;
    private uint[] _prefixPool = new uint[4096];
    private int _prefixPoolCount;

    private void ClearClosedPrefixes()
    {
        // Generation-stamped slots expire automatically when ResetPrograms advances _generation.
        _prefixPoolCount = 0;
        if (_prefixPool.Length > 65536) _prefixPool = new uint[4096];
    }

    private readonly struct ResolvedPrefix(int teleOrPrefix, uint piSub, int arity)
    {
        // When Arity > 0: TeleIndex = teleOrPrefix; when Arity == 0: PrefixType = (uint)teleOrPrefix.
        internal readonly int TeleIndex = teleOrPrefix;
        internal readonly uint PiSub = piSub;
        internal readonly int Arity = arity;
        internal uint PrefixType => (uint)TeleIndex;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryReuseClosedPrefixSlot(
        ExprId prefixExpr,
        int suffixCount,
        int demand,
        Span<ExprId> suffix,
        out int arity,
        out int teleIndex,
        out uint piSub)
    {
        ref readonly ClosedPrefixSlot slot = ref Table.AtField(in _closedPrefixes, (nint)(prefixExpr.Value & ClosedPrefixMask));
        if (slot.Generation == _generation
            && slot.Expr == prefixExpr.Value
            && Sees(slot.MaxOrder)
            && UParamSetIsSubset(slot.Parameters, _currentUParamSetId))
        {
            uint meta = slot.PoolAndMeta;
            int k = (int)((meta >> 24) & 0x7Fu);
            if ((demand == 0 || (meta >> 31) != 0) && k + suffixCount <= suffix.Length)
            {
                NoteRead(slot.MaxOrder);
                int poolStart = (int)(meta & 0x00FF_FFFFu);
                Span<uint> dst = System.Runtime.InteropServices.MemoryMarshal.Cast<ExprId, uint>(
                    suffix.Slice(suffix.Length - suffixCount - k, k));
                _prefixPool.AsSpan(poolStart, k).CopyWords(dst);
                arity = k;
                teleIndex = slot.TeleIndex;
                piSub = slot.PiSub;
                return true;
            }
        }
        arity = 0;
        teleIndex = 0;
        piSub = 0;
        return false;
    }

    // Evaluate a partial telescope application missing only its final non-dependent
    // binder using the already-compiled return plan, avoiding RootPi traversal and EvalRev.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalPartialLastBinder(int teleIndex, TelescopeBinder lastBinder, ReadOnlySpan<uint> revEnv, uint piSub, ref uint revEpoch)
    {
        uint domVal = EvalBinderDomain(lastBinder, revEnv, piSub, ref revEpoch);
        if (!lastBinder.NeedsValue)
        {
            Span<uint> ext = stackalloc uint[revEnv.Length + 1];
            revEnv.CopyWords(ext);
            ext[revEnv.Length] = ValueStore.DummyVal;
            uint codVal = EvalTelescopeReturn(teleIndex, ext, piSub, revEpoch);
            return base.MkForallConst(domVal, codVal);
        }
        ExprId bodyExpr = HeaderAt(teleIndex).RetExpr;
        ref readonly Node bn = ref TermAt(bodyExpr);
        uint bodyEnv = MaterializeRevEnvForBinderBody(revEnv, bodyExpr, in bn);
        uint bodySub = (bn.Flags & ExprTraits.HasLevelParam) != 0 ? piSub : ValueStore.EmptySub;
        return base.MkForall(domVal, bodyExpr, bodyEnv, bodySub, (bn.Flags & NamesVariable) != 0);
    }

    // Resolve a closed application prefix into (teleIndex, piSub, arity) with its
    // evaluated registers placed at revEnv[..arity]. Arity > 0 continues the
    // Const-head telescope loop at index `arity`; Arity == 0 leaves _outType.
    // A prefix resolved under the same parameters, or under none, needs no frame. Every other
    // one goes on by a jump. So this is not marked NoInlining, which would forbid the jump.
    // The arguments collected so far stand in the frame from its word `first` on.
    private int ResolveClosedPrefix(ExprId prefixExpr, in Node prefixNode, nint first, int demand, ref uint frame)
    {
        ref readonly ClosedPrefixSlot slot = ref Table.AtField(in _closedPrefixes, (nint)(prefixExpr.Value & ClosedPrefixMask));
        if (slot.Expr != prefixExpr.Value || slot.Generation != _mainGeneration
            || !Sees(slot.MaxOrder)
            || (slot.Parameters != _currentUParamSetId && slot.Parameters != 0))
            return ResolveOtherPrefix(prefixExpr, in prefixNode, first, demand, ref frame);
        uint meta = slot.PoolAndMeta;
        if (demand != 0 && (int)meta >= 0)
            return ResolveOtherPrefix(prefixExpr, in prefixNode, first, demand, ref frame);
        nint k = (nint)((meta >> 24) & 0x7Fu);
        nint from = (nint)(meta & 0x00FF_FFFFu);
        uint[] pool = _prefixPool;
        if (k > first || from + k > pool.Length)
            return ResolveOtherPrefix(prefixExpr, in prefixNode, first, demand, ref frame);
        NoteRead(slot.MaxOrder);
        _outTele = slot.TeleIndex;
        _outSub = slot.PiSub;
        ref uint to = ref Unsafe.Add(ref frame, first - k);
        ref uint kept = ref Table.At(pool, from);
        // A few words, from the last to the first.
        for (nint i = k - 1; i >= 0; i--) Unsafe.Add(ref to, i) = Unsafe.Add(ref kept, i);
        return (int)k;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ResolveOtherPrefix(ExprId prefixExpr, in Node prefixNode, nint first, int demand, ref uint frame)
    {
        Span<ExprId> suffix = MemoryMarshal.CreateSpan(ref Unsafe.As<uint, ExprId>(ref frame), 32);
        int suffixCount = 32 - (int)first;
        if (_scratchDepth == 0)
        {
            ref readonly ClosedPrefixSlot slot = ref Table.AtField(in _closedPrefixes, (nint)(prefixExpr.Value & ClosedPrefixMask));
            if (slot.Generation == _generation
                && slot.Expr == prefixExpr.Value
                && Sees(slot.MaxOrder)
                && UParamSetIsSubset(slot.Parameters, _currentUParamSetId))
            {
                uint meta = slot.PoolAndMeta;
                int k = (int)((meta >> 24) & 0x7Fu);
                if ((demand == 0 || (meta >> 31) != 0) && k + suffixCount <= suffix.Length)
                {
                    NoteRead(slot.MaxOrder);
                    int poolStart = (int)(meta & 0x00FF_FFFFu);
                    Span<uint> dst = System.Runtime.InteropServices.MemoryMarshal.Cast<ExprId, uint>(
                        suffix.Slice(suffix.Length - suffixCount - k, k));
                    // A few words: a call to copy them costs more than they do.
                    ReadOnlySpan<uint> kept = _prefixPool.AsSpan(poolStart, k);
                    for (int i = 0; i < kept.Length && i < dst.Length; i++) dst[i] = kept[i];
                    _outTele = slot.TeleIndex;
                    _outSub = slot.PiSub;
                    return k;
                }
            }
        }
        ResolvedPrefix resolved = ResolveClosedPrefixSlow(prefixExpr, in prefixNode, suffixCount, demand, suffix);
        _outTele = resolved.TeleIndex;
        _outSub = resolved.PiSub;
        _outType = resolved.PrefixType;
        return resolved.Arity;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ResolvedPrefix ResolveClosedPrefixSlow(
        ExprId prefixExpr,
        in Node prefixNode,
        int suffixCount,
        int demand,
        Span<ExprId> suffix)
    {
        ExprId headExpr = new ExprId(prefixNode.C);
        if (suffixCount < suffix.Length && _a.Kind(headExpr) == ExprKind.Const)
        {
            ExprId walk = prefixExpr;
            int total = suffixCount;
            while (walk != headExpr && total < suffix.Length)
            {
                ref readonly Node app = ref TermAt(walk);
                total++;
                suffix[^total] = new ExprId(app.B);
                walk = new ExprId(app.A);
            }
            if (walk == headExpr)
            {
                Burn();
                uint inferred = CheckClosed<PrefixMode>(prefixExpr, in prefixNode);
                int k = total - suffixCount;
                ref readonly Node headNode = ref TermAt(headExpr);
                if (TryLinkTelescope(headExpr, in headNode, ValueStore.EmptySub, check: true, out int teleIndex, out uint piSub, out _))
                {
                    ref readonly TelescopeHeader tele = ref HeaderAt(teleIndex);
                    if (k <= tele.Arity)
                    {
                        int teleStart = tele.Start;
                        Span<ExprId> prefixArgs = suffix.Slice(suffix.Length - total, k);
                        Span<uint> dst = System.Runtime.InteropServices.MemoryMarshal.Cast<ExprId, uint>(prefixArgs);
                        bool allMat = true;
                        for (int j = 0; j < k; j++)
                        {
                            bool needsValue = _teleBinders[teleStart + j].NeedsValue | (demand != 0);
                            if (!needsValue)
                            {
                                dst[j] = ValueStore.DummyVal;
                                allMat = false;
                            }
                            else
                            {
                                dst[j] = Eval(prefixArgs[j], ValueStore.EmptyEnv, ValueStore.EmptySub);
                            }
                        }

                        if (!_absentRead && _scratchDepth == 0 && _checkDeclaredLevels && k <= 127
                            && base.TryGetCheckedPrefix(prefixExpr, out ValueStore.CheckedExprSlot cs)
                            && Sees(cs.MaxConstOrder)
                            && UParamSetIsSubset(cs.UParamSetId, _currentUParamSetId))
                        {
                            ref ClosedPrefixSlot slot = ref _closedPrefixes[prefixExpr.Value & ClosedPrefixMask];
                            base.MarkCheckedClosed(prefixExpr);
                            int poolStart;
                            if (slot.Generation == _generation
                                && slot.Expr == prefixExpr.Value
                                && (int)((slot.PoolAndMeta >> 24) & 0x7Fu) == k)
                            {
                                poolStart = (int)(slot.PoolAndMeta & 0x00FF_FFFFu);
                            }
                            else
                            {
                                poolStart = _prefixPoolCount;
                                if (poolStart + k <= 0x00FF_FFFF)
                                {
                                    int nextCount = poolStart + k;
                                    if (nextCount > _prefixPool.Length)
                                        RetireThen(ref _prefixPool, Math.Max(_prefixPool.Length * 2, nextCount));
                                    _prefixPoolCount = nextCount;
                                }
                                else
                                {
                                    poolStart = -1;
                                }
                            }
                            if (poolStart >= 0)
                            {
                                dst.CopyWords(_prefixPool.AsSpan(poolStart, k));
                                slot = new ClosedPrefixSlot
                                {
                                    Generation = _generation,
                                    Expr = prefixExpr.Value,
                                    TeleIndex = teleIndex,
                                    PiSub = piSub,
                                    MaxOrder = cs.MaxConstOrder,
                                    Parameters = cs.UParamSetId,
                                    PoolAndMeta = (uint)poolStart | ((uint)k << 24) | (allMat ? (1u << 31) : 0u),
                                };
                            }
                        }
                        return new ResolvedPrefix(teleIndex, piSub, k);
                    }
                }
                if (inferred == ValueStore.DummyVal) inferred = Infer(prefixExpr, ValueStore.EmptyEnv, ValueStore.EmptySub, checkMode: true);
                return new ResolvedPrefix((int)inferred, 0, 0);
            }
        }
        return new ResolvedPrefix((int)Infer(prefixExpr, ValueStore.EmptyEnv, ValueStore.EmptySub, checkMode: true), 0, 0);
    }
#endif

#if DIESIS_V5
    // The binder, application, call and projection codes hold syntax ids
    // only. Track one past the highest id stored so rollbacks that discard
    // only newer scratch terms preserve all compiled telescopes and plans.
    private ExprArena? _codeArena;
    private int _codeEpoch = -1;
    private uint _codeTop;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void RecordCodeId(ExprId id)
    {
        uint next = id.Value + 1;
        if (next > _codeTop) _codeTop = next;
    }
#endif

#if DIESIS_V5
    internal int CompiledTelescopeCountForTesting => _telescopeCount;
    internal int CompiledPlanCountForTesting => _telePlanCount;
#endif

#if DIESIS_V5
    // The compiled code this checker has outgrown, given back between declarations.
    private readonly RetiredArrays _retired = new();

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void RetireThen<T>(ref T[] array, int length) where T : unmanaged
    {
        _retired.Add(array);
        int used = array.Length;
        T[] next = LargePages.NewArray<T>(length);
        Array.Copy(array, next, used);
        array = next;
        // Zero either way, and unused until the code grows into it.
        LargePages.DiscardRange(array, used, length - used);
    }

    /// <summary>Gives back the compiled code of a checker that is not used again.</summary>
    private void AbandonPrograms()
    {
        _retired.Release();
        LargePages.Discard(_links);
        LargePages.Discard(_revMemo);
        LargePages.Discard(_closedPrefixes);
        LargePages.Discard(_headResults);
        LargePages.Discard(_substitutedApps);
        LargePages.Discard(_prefixPool);
        LargePages.Discard(_teleIndex);
        LargePages.Discard(_telescopes);
        LargePages.Discard(_teleBinders);
        LargePages.Discard(_teleApps);
        LargePages.Discard(_telePats);
        LargePages.Discard(_telePlans);
        LargePages.Discard(_teleOps);
        LargePages.Discard(_teleArgOps);
        _sharedCode = null;
        LargePages.Discard(_shapeMemo);
        LargePages.Discard(_shapeTable);
        LargePages.Discard(_shapeWords);
        LargePages.Discard(_facts);
        LargePages.Discard(_programs);
        LargePages.Discard(_envPlans);
        LargePages.Discard(_planMemo);
        LargePages.Discard(_patternMemo);
        LargePages.Discard(_checkedLists);
        LargePages.Discard(_calls);
        LargePages.Discard(_checkOnly);
        LargePages.Discard(_revLambdas);
        LargePages.Discard(_fieldReads);
        LargePages.Discard(_chainEnds);
        LargePages.Discard(_revApps);
        LargePages.Discard(_wideRevApps);
        LargePages.Discard(_wide1Slots);
        LargePages.Discard(_prefix);
        LargePages.Discard(_shifted);
        LargePages.Discard(_shapeChecks);
        LargePages.Discard(_familySlots);
    }
#endif

    private void ResetPrograms()
    {
        if (++_generation == 0)
        {
            Array.Clear(_links);
#if DIESIS_V5
            Array.Clear(_closedPrefixes);
            Array.Clear(_headResults);
            Array.Clear(_checkedLists);
            Array.Clear(_checkOnly);
            Array.Clear(_substitutedApps);
            Array.Clear(_revLambdas);
            Array.Clear(_revApps);
            Array.Clear(_wideRevApps);
            Array.Clear(_fieldReads);
            Array.Clear(_chainEnds);
#endif
            _generation = 1;
        }
#if DIESIS_V5
        RefreshOrdinary();
        if (ReferenceEquals(_codeArena, _a))
        {
            if (_codeEpoch == _a.Epoch) return;
            if (_codeTop == 0 || _a.IsLive(new ExprId(_codeTop - 1), _codeEpoch))
            {
                _codeEpoch = _a.Epoch;
                return;
            }

            // Some rollback reached into the compiled syntax. Every id below
            // the lowest cut still names the term it named when compiled, and
            // each code refers only to its root and to terms made before it.
            PruneCode((uint)_a.LiveBelow(_codeEpoch));
            _codeEpoch = _a.Epoch;
            return;
        }
        // A worker has a new fork each round. No code is entered for a term of the fork's own,
        // so what it compiled in an earlier round stands for every term the forks share.
        if (_codeArena is { } earlier && _a.SharedWithEarlierFork(earlier) is var shared and > 0)
        {
            if (_codeTop > (uint)shared) PruneCode((uint)shared);
            _codeArena = _a;
            _codeEpoch = _a.Epoch;
            return;
        }
        _codeArena = _a;
        _codeEpoch = _a.Epoch;
        _codeTop = 0;
        if (_telescopeCount != 0)
        {
            // Every linked bucket has a header among the entries being
            // discarded. Repeated writes to a shared bucket are harmless.
            if (_telescopeCount < _teleIndex.Length / 8)
            {
                for (int i = 1; i <= _telescopeCount; i++)
                    _teleIndex[_telescopes[i].RootPi.Value & (uint)(_teleIndex.Length - 1)] = 0;
            }
            else
                Array.Clear(_teleIndex);
            _telescopeCount = 0;
            _teleBinderCount = 0;
            _teleAppCount = 0;
            _telePatCount = 0;
            _teleWrapperCount = 0;
        }
        _telePlanCount = 0;
        _teleOpCount = 0;
        _teleArgOpCount = 0;
        Array.Clear(_planMemo);
        Array.Clear(_patternMemo);
        Array.Clear(_envPlans);
#endif
#if DIESIS_V3 && !DIESIS_V5
        Array.Clear(_projections);
#endif
#if !DIESIS_V5
        Array.Clear(_binders);
#endif
#if DIESIS_V5
        if (++_programStamp > _mask18)
        {
            Array.Clear(_programs);
            _programStamp = 1;
        }
#else
        Array.Clear(_programs);
#endif
#if DIESIS_V4
        Array.Clear(_calls);
#endif
    }

#if DIESIS_V5
    // Drops exactly the codes whose root a rollback discarded. The plan,
    // binder and pattern pools are append-only. What a dropped code owned
    // there stays unreachable until the next complete reset.
    private void PruneCode(uint limit)
    {
        Array.Clear(_teleIndex);
        uint top = LinkTelescopes(_teleIndex, limit);

        foreach (PlanMemo[] plans in (ReadOnlySpan<PlanMemo[]>)[_planMemo, _patternMemo])
        {
            for (int i = 0; i < plans.Length; i++)
            {
                if (plans[i].Plan == 0) continue;
                uint expr = plans[i].Expr;
                if (expr >= limit) plans[i] = default;
                else if (expr >= top) top = expr + 1;
            }
        }

        // These slots can outlive the memo entry that recorded the plan.
        EnvPlan[] environments = _envPlans;
        for (int i = 0; i < environments.Length; i++)
        {
            uint expr = environments[i].Expr;
            if (expr >= limit) environments[i] = default;
            else if (environments[i].State > 0 && expr >= top) top = expr + 1;
        }

        ApplicationCode[] programs = _programs;
        for (int i = 0; i < programs.Length; i++)
        {
            uint key = programs[i].Key;
            if ((key & _mask18) != _programStamp) continue;
            uint expr = (key & ~_mask18) | (uint)i;
            if (expr >= limit) programs[i] = default;
            else if (expr >= top) top = expr + 1;
        }

        CallCode[] calls = _calls;
        for (int i = 0; i < calls.Length; i++)
        {
            uint source = calls[i].Source;
            if (source >= limit) calls[i] = default;
            else if (calls[i].Count != 0 && source >= top) top = source + 1;
        }

        _codeTop = top;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckReadableOrder(int order, uint nameRaw)
    {
        byte[] state = _checkState!;
        if ((uint)order < (uint)state.Length && state[order] > _readableState)
            ThrowUnreadable(new NameId((int)nameRaw));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryLinkTelescope(ExprId head, in Node node, uint sub, bool check,
        out int teleIndex, out uint piSub, out uint fallback)
    {
        uint parameters = (node.Flags & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0;
        ref CallLink slot = ref Table.AtField(in _links, (nint)(head.Value & _linkMask));
        // The same head under another declaration's parameter set hits too.
        // The substitution, order and telescope never depended on that set,
        // only the proof that its levels are declared did. A mask with the
        // overflow bit names parameters it cannot list, so it proves nothing.
        if (check && sub == ValueStore.EmptySub
            && slot.Expr == head.Value && slot.Generation == _linkGeneration
            && Sees(slot.Order)
            && (slot.Parameters == parameters
                || (slot.Proven & (UParamOverflowBit | ~_uparamMasks[parameters])) == 0))
        {
            int order = slot.Order;
            NoteRead(order);
            slot.Parameters = parameters;
            teleIndex = slot.TeleIndex;
            piSub = slot.Sub;
            fallback = 0;
            // Last, so that nothing has to outlive a call that is seldom made. What it
            // throws ends the check, and all that is written above holds without it.
            if (_checkState is not null) CheckReadableOrder(order, node.A);
            return true;
        }
        bool link = check && sub == ValueStore.EmptySub && _linkGeneration != 0;
        bool linked = LinkTelescopeSlow(head, in node, sub, check, link, parameters, ref slot);
        teleIndex = _outTele;
        piSub = _outSub;
        fallback = _outType;
        return linked;
    }

    private struct CheckedList
    {
        internal uint Generation, List, Parameters;
        internal int Arity;
        // As in CallLink: the bits of every parameter set the list was
        // validated under, intersected.
        internal ulong Proven;
    }

    private readonly CheckedList[] _checkedLists;

    // Only a completed validation can supply the arity. Unchecked calls
    // and direct queries cannot establish a declaration's universe scope.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int UniverseArity(in Node node, bool check)
    {
        uint list = node.B;
        if (list == 0) return 0;
        if (!check) return _a.LevelList((int)list).Length;
        ref CheckedList slot = ref Table.AtField(in _checkedLists, (nint)(list & _mask16));
        bool known = _checkDeclaredLevels && slot.Generation == _generation && slot.List == list;
        if (known && slot.Parameters == _currentUParamSetId) return slot.Arity;
        return CheckDeclaredList(list, known, ref slot);
    }

    // A list declared under every set seen so far is declared under each set
    // that has all the names those sets share.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int CheckDeclaredList(uint list, bool known, ref CheckedList slot)
    {
        ulong declared = _uparamMasks[_currentUParamSetId];
        if (known && (slot.Proven & (UParamOverflowBit | ~declared)) == 0)
        {
            slot.Parameters = _currentUParamSetId;
            return slot.Arity;
        }

        ReadOnlySpan<LevelId> levels = _a.LevelList((int)list);
        foreach (LevelId level in levels) CheckLevelDeclared(level);
        if (_checkDeclaredLevels)
            slot = new CheckedList { Generation = _generation, List = list,
                Parameters = _currentUParamSetId, Arity = levels.Length,
                Proven = known ? slot.Proven & declared : declared };
        return levels.Length;
    }

    // Leaves the telescope, substitution and fallback type in _outTele, _outSub
    // and _outType, written last so nothing it calls can replace them.
    private bool LinkTelescopeSlow(ExprId head, in Node node, uint sub, bool check, bool link, uint parameters, ref CallLink slot)
    {
        // A head linked before keeps only the parameters common to every set
        // that validated it.
        ulong declared = _uparamMasks[parameters];
        bool sameHead = link && slot.Generation == _generation && slot.Expr == head.Value;
        ulong proven = sameHead ? slot.Proven & declared : declared;

        NameId name = new((int)node.A);
        int arity = UniverseArity(in node, check && sub == ValueStore.EmptySub);
        ConstantInfo info = RequireConstant(name);
        if (arity != info.LevelParams.Length)
            ThrowUniverseArity(info, arity);

        uint list = EvalList(node.B, sub);
        ExprId type = info.Type;
        ref readonly Node root = ref TermAt(type);
        if (root.Tag != ExprKind.ForallE)
        {
            uint fallback = GetConstType(info, list);
            _outTele = 0;
            _outSub = ValueStore.EmptySub;
            _outType = fallback;
            return false;
        }
        uint piSub = (root.Flags & ExprTraits.HasLevelParam) != 0
            ? base.InternSubForConst(name, info.LevelParams, list)
            : ValueStore.EmptySub;
        int teleIndex = GetOrCompileTelescope(type);
        if (link)
        {
            slot = new CallLink
            {
                Generation = _generation,
                Expr = head.Value,
                Parameters = parameters,
                Sub = piSub,
                Order = info.Order,
                TeleIndex = teleIndex,
                Proven = proven,
            };
        }
        _outTele = teleIndex;
        _outSub = piSub;
        _outType = 0;
        return true;
    }
#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryLink(ExprId head, in Node node, uint sub, bool check,
        out ExprId type, out uint piSub, out uint fallback)
    {
        bool link = check && sub == ValueStore.EmptySub && _checkDeclaredLevels && _scratchDepth == 0;
        uint parameters = (node.Flags & ExprTraits.HasLevelParam) != 0 ? _currentUParamSetId : 0;
        ref CallLink slot = ref _links[head.Value & (uint)(_links.Length - 1)];
        if (link && slot.Generation == _generation && slot.Expr == head.Value && slot.Parameters == parameters)
        {
            type = RequireConstant(new NameId((int)node.A)).Type;
            piSub = slot.Sub;
            fallback = 0;
            return true;
        }
        return LinkSlow(head, new NameId((int)node.A), sub, check, link, parameters, ref slot,
            out type, out piSub, out fallback);
    }

    private bool LinkSlow(ExprId head, NameId name, uint sub, bool check, bool link, uint parameters, ref CallLink slot,
        out ExprId type, out uint piSub, out uint fallback)
    {
        ReadOnlySpan<LevelId> levels = _a.ConstLevels(head);
        if (check && sub == ValueStore.EmptySub)
            foreach (LevelId level in levels) CheckLevelDeclared(level);
        ConstantInfo info = RequireConstant(name);
        if (levels.Length != info.LevelParams.Length)
            throw new TypeCheckException(
                $"Constant #{info.Name.Value} takes {info.LevelParams.Length} universe parameters, given {levels.Length}.");

        uint list = EvalConstLevelList(head, sub);
        type = info.Type;
        ref readonly Node root = ref TermAt(type);
        if (root.Tag != ExprKind.ForallE)
        {
            piSub = ValueStore.EmptySub;
            fallback = GetConstType(info, list);
            return false;
        }
        fallback = 0;
        piSub = (root.Flags & ExprTraits.HasLevelParam) != 0
            ? base.InternSubForConst(name, info.LevelParams, list)
            : ValueStore.EmptySub;
        if (link)
            slot = new CallLink { Generation = _generation, Expr = head.Value, Parameters = parameters, Sub = piSub };
        return true;
    }
#endif

#if DIESIS_V4
    // Decode the lambda prefix once per source and supplied arity. No value
    // ids live in the code, so substitution and scratch stores stay separate.
    private struct CallCode(uint source, int arity, ExprId body, int count, uint reads)
    {
        internal readonly uint Source = source;
        internal readonly int Arity = arity;
        internal readonly ExprId Body = body;
        internal readonly int Count = count;
        internal readonly uint Reads = reads;
#if DIESIS_V5
        internal uint Plan = 0;
#endif
    }
#if DIESIS_V5
    private readonly CallCode[] _calls;
#else
    private readonly CallCode[] _calls = LargePages.NewArray<CallCode>(1 << 17);
#endif

#if DIESIS_V5
    [MethodImpl(NativeCode.Inline)]
    private uint EvalUnfoldBody(ExprId source, CallCode code, ReadOnlySpan<uint> revEnv, uint sub)
    {
        uint planIdx = code.Plan;
        if (planIdx - 1u < RetPlanSeen1 - 1u)
            return ExecTelePlan(in _telePlans[planIdx], code.Body, revEnv, sub, revEpoch: 0);
        if (planIdx != RetPlanUncompilable && source.Value < (uint)_a.ScratchStart)
        {
            ref CallCode slot = ref _calls[source.Value & (uint)(_calls.Length - 1)];
            if (slot.Source == source.Value && slot.Arity == code.Arity)
            {
                {
                    int compiled = TryCompileExprPlan(code.Body);
                    uint stored = compiled > 0 ? (uint)compiled : RetPlanUncompilable;
                    slot.Plan = stored;
                    if (compiled > 0)
                    {
                        RecordCodeId(code.Body);
                        return ExecTelePlan(in _telePlans[compiled], code.Body, revEnv, sub, revEpoch: 0);
                    }
                }
            }
        }
        return EvalRev(code.Body, revEnv, sub, NextRevEpoch());
    }

    private bool AppliesSeveralFunctions(in TelePlan plan)
    {
        int count = 0;
        foreach (ref readonly TeleOp op in _teleOps.AsSpan(plan.OpStart, plan.OpCount))
            if (op.Kind == TeleOpKind.AppVal1 && ++count == 2) return true;
        return false;
    }

    private uint TryCompileRevAppPlan(ExprId expr, ulong currentOps, bool immediate = false)
    {
        if (expr.Value >= (uint)_a.ScratchStart) return 0;
        ref ApplicationCode slot = ref _programs[expr.Value & (uint)(_programs.Length - 1)];
        if (slot.Key != ProgramKey(expr)) return 0;
        if (!immediate)
        {
            if (currentOps == 0)
            {
                slot = new ApplicationCode(slot.Key, slot.Head, RevPlanSeen1);
                return 0;
            }
        }
        return CompileAndStoreRevAppPlan(expr, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CompileAndStoreRevAppPlan(ExprId expr, ref ApplicationCode slot)
    {
        int compiled = TryCompileExprPlan(expr);
        ulong stored = compiled <= 0 ? RevPlanUncompilable
            : AppliesSeveralFunctions(in _telePlans[compiled]) ? RevPlanTag | RevPlanBranches | (uint)compiled
            : RevPlanTag | (uint)compiled;
        slot = new ApplicationCode(slot.Key, slot.Head, stored);
        if (compiled > 0) RecordCodeId(expr);
        return compiled > 0 ? (uint)compiled : 0;
    }
#endif

    private CallCode Call(ExprId source, int arity)
    {
        ref CallCode code = ref _calls[source.Value & (uint)(_calls.Length - 1)];
        return code.Source == source.Value && code.Arity == arity ? code : NewCall(source, arity, ref code);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private CallCode NewCall(ExprId source, int arity, ref CallCode code)
    {
        ExprId body = source;
        uint reads = 0;
        int count = 0;
        while (count < arity && _a.Kind(body) == ExprKind.Lam)
        {
            // More binders than fit the read mask use the ordinary push chain.
            if (count == 32) return default;
            body = _a.BindingBody(body);
            reads = (reads << 1) | (_a.UsesBVar0(body) ? 1u : 0u);
            count++;
        }
        CallCode compiled = new(source.Value, arity, body, count, reads);
#if DIESIS_V5
        if (source.Value < (uint)_a.ScratchStart)
        {
            RecordCodeId(source);
            code = compiled;
        }
#else
        code = compiled;
#endif
        return compiled;
    }

    private uint BindCall(CallCode code, ReadOnlySpan<uint> args)
    {
        // Intern a complete environment so the normal closure graph can
        // share the body, even after the stack arguments have gone away.
#if DIESIS_V5
        uint frame = base.TryRegisterFrame(args[..code.Count], code.Reads);
        return frame != ValueStore.EmptyEnv ? frame : BindCallSlow(code, args);
    }

    private uint BindCallSlow(CallCode code, ReadOnlySpan<uint> args)
    {
#endif
        Span<uint> frame = stackalloc uint[code.Count];
        for (int i = 0; i < frame.Length; i++)
            frame[i] = ((code.Reads >> i) & 1) != 0 ? args[frame.Length - 1 - i] : ValueStore.DummyVal;
        return base.EnvFrame(frame);
    }
#endif

#if DIESIS_V5
    // Keep small register indices unchanged. Larger indices and level
    // ids that need the tag bits still use the general syntax matcher.
    private const uint SortDomain = 1u << 30;
    private const uint MonoDomain = 1u << 31;
#else
    // Code is shared between calls with different substitutions and captures.
    // It contains syntax ids and register positions only. Compile a binder at
    // a time, so a partial application never scans the unused telescope.
    private readonly struct BinderCode(uint key, ExprId domain, uint next, uint register)
    {
        internal readonly uint Key = key;
        internal readonly ExprId Domain = domain;
        // ExprArena indexes with int. The high bit records whether the tail
        // reads the just-checked argument.
        private readonly uint _next = next;
        internal ExprId Body => new(_next & int.MaxValue);
        internal bool NeedsValue => (_next >> 31) != 0;
        internal readonly uint Register = register;
    }

    private readonly BinderCode[] _binders = new BinderCode[4096];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private BinderCode Binder(ExprId pi)
    {
        ref BinderCode slot = ref _binders[pi.Value & (uint)(_binders.Length - 1)];
        if (slot.Key != pi.Value + 1) slot = CompileBinder(pi);
        return slot;
    }

    private BinderCode CompileBinder(ExprId pi)
    {
        ref readonly Node node = ref TermAt(pi);
        if (node.Tag != ExprKind.ForallE) return default;
        ExprId domain = new(node.A);
        ref readonly Node d = ref TermAt(domain);
        uint next = node.B;
        if (_a.UsesBVar0(new ExprId(next))) next |= 1u << 31;
        return new BinderCode(pi.Value + 1, domain, next, d.Tag == ExprKind.BVar ? d.A : uint.MaxValue);
    }
#endif

    // A constant applied to bound variables is a gather from the caller's
    // registers followed by one neutral application. One byte per operand,
    // low byte first. Zero terminates, so even register zero is unambiguous.
    // A zero program requests the general evaluator for the whole expression.
    private readonly struct ApplicationCode(uint key, ExprId head, ulong operands)
    {
        internal readonly uint Key = key;
        internal readonly ExprId Head = head;
        internal readonly ulong Operands = operands;
        internal int Arity => sizeof(ulong) - (BitOperations.LeadingZeroCount(Operands) >> 3);
    }

#if DIESIS_V5
    private readonly ApplicationCode[] _programs;
    private uint _programStamp = 1;

    // The slot index already checks the low bits of the expression id.
    // Use those bits for the syntax epoch and clear the table on wrap.
    private uint ProgramKey(ExprId expr) => (expr.Value & ~_mask18) | _programStamp;
#else
#if DIESIS_V5
    private readonly ApplicationCode[] _programs = LargePages.NewArray<ApplicationCode>(32768);
#else
    private readonly ApplicationCode[] _programs = new ApplicationCode[4096];
#endif
    private static uint ProgramKey(ExprId expr) => expr.Value + 1;
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ApplicationCode Program(ExprId expr, in Node node)
    {
#if DIESIS_V5
        ref ApplicationCode slot = ref Table.AtField(in _programs, (nint)(expr.Value & _mask18));
#else
        ref ApplicationCode slot = ref _programs[expr.Value & (uint)(_programs.Length - 1)];
#endif
        if (slot.Key != ProgramKey(expr))
        {
            ApplicationCode compiled = CompileApplication(expr, in node);
#if DIESIS_V5
            if (expr.Value < (uint)_a.ScratchStart)
            {
                RecordCodeId(expr);
                slot = compiled;
            }
#else
            slot = compiled;
#endif
            return compiled;
        }
        return slot;
    }

    [MethodImpl(NativeCode.Inline)]
    private ApplicationCode CompileApplication(ExprId expr, in Node root)
    {
        ExprId head = new(root.C);
        ulong operands = 0;
        if (_a.Kind(head) == ExprKind.Const)
        {
            ref readonly Node node = ref root;
            while (true)
            {
                ref readonly Node arg = ref TermAt(new ExprId(node.B));
#if DIESIS_V5
                if (arg.Tag != ExprKind.BVar || arg.A >= 126u || (operands >> 56) != 0)
#else
                if (arg.Tag != ExprKind.BVar || arg.A >= byte.MaxValue || (operands >> 56) != 0)
#endif
                {
                    operands = 0;
                    break;
                }
                operands = (operands << 8) | (arg.A + 1);
                if (node.A == head.Value) break;
                node = ref TermAt(new ExprId(node.A));
            }
        }
        return new ApplicationCode(ProgramKey(expr), head, operands);
    }

#if DIESIS_V5
    private readonly struct FrameOperand { }
    private readonly struct RegisterOperand { }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint RunApplication(ApplicationCode code, uint env, uint sub, ReadOnlySpan<uint> registers, bool reverse)
        => reverse
            ? GatherRegisterApp(code.Head, code.Operands, registers, sub)
            : Gather<FrameOperand>(in code, env, sub, registers);

    // Batched register-gather fast path for flat App(Const, BVar...) in EvalRevMiss.
    private uint GatherRegisterApp(ExprId head, ulong ops, ReadOnlySpan<uint> revEnv, uint sub)
    {
        uint len = (uint)revEnv.Length;
        for (ulong o = ops; o != 0; o >>= 8)
        {
            if ((byte)o > len)
                return Gather<RegisterOperand>(new ApplicationCode(0, head, ops), ValueStore.EmptyEnv, sub, revEnv);
        }
        int arity = sizeof(ulong) - (BitOperations.LeadingZeroCount(ops) >> 3);
        CountSteps(arity + 2);
        uint fn = EvalConst(head, in TermAt(head), sub);
        return GatherOperands(fn, ops, ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), revEnv.Length));
    }

    // The operands count the registers from the last one back.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint GatherOperands(uint fn, ulong ops, ref uint regEnd)
    {
        uint a = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
        if ((ops >>= 8) == 0) return base.InternApp1(fn, a, headClosed: true);
        uint b = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
        if ((ops >>= 8) == 0) return base.InternApp2(fn, a, b, headClosed: true);
        uint c = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
        if ((ops >>= 8) == 0) return base.InternApp3(fn, a, b, c, headClosed: true);
        uint d = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
        if ((ops >>= 8) == 0) return base.InternApp4(fn, a, b, c, d, headClosed: true);
        return GatherRetAppRest(fn, a, b, c, d, ops, ref regEnd);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Operand<T>(ulong ops, uint env, ReadOnlySpan<uint> registers) where T : struct
    {
        CountTraverse();
        uint index = (byte)ops - 1u;
        if (typeof(T) == typeof(FrameOperand)) return base.EnvLookup(env, index);
        if (index >= (uint)registers.Length) return LooseArgument(index);
        return registers[registers.Length - 1 - (int)index];
    }

    [System.Runtime.CompilerServices.InlineArray(8)]
    private struct Spine8Val
    {
        private uint _first;
    }

    // Fast path for flat App(Const, BVar...) telescope return types when all
    // operand offsets fit within revEnv. Uses precomputed head metadata, one
    // batched traversal check, and zero-bounds-check register reads.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint GatherRetApp(ExprId head, uint headNameAndFlags, ulong ops, ReadOnlySpan<uint> revEnv, uint sub)
    {
        int arity = sizeof(ulong) - (BitOperations.LeadingZeroCount(ops) >> 3);
        CountSteps(arity + 2);

        uint fn;
        if ((headNameAndFlags >> 31) != 0)
        {
            fn = base.MkConstMono(new NameId((int)(headNameAndFlags & 0x3FFF_FFFFu)));
        }
        else
        {
            uint effSub = ((headNameAndFlags >> 30) & 1u) != 0 ? sub : ValueStore.EmptySub;
            if (!base.TryGetEvalConst(head, effSub, out fn))
                fn = EvalConstSlow(head, new NameId((int)(headNameAndFlags & 0x3FFF_FFFFu)), effSub, TermAt(head).B);
        }

        return GatherOperands(fn, ops, ref Unsafe.Add(ref MemoryMarshal.GetReference(revEnv), revEnv.Length));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GatherRetAppRest(uint fn, uint a, uint b, uint c, uint d, ulong ops, ref uint regEnd)
    {
        int arity = 4 + sizeof(ulong) - (BitOperations.LeadingZeroCount(ops) >> 3);
        Unsafe.SkipInit(out Spine8Val buf);
        Span<uint> args = buf;
        ref uint dst = ref MemoryMarshal.GetReference(args);
        dst = a;
        Unsafe.Add(ref dst, 1) = b;
        Unsafe.Add(ref dst, 2) = c;
        Unsafe.Add(ref dst, 3) = d;
        var key = new ValueStore.SpineHash(fn, arity);
        key.Add(a);
        key.Add(b);
        key.Add(c);
        key.Add(d);
        int count = 4;
        do
        {
            uint value = Unsafe.Add(ref regEnd, -(nint)(byte)ops);
            key.Add(value);
            Unsafe.Add(ref dst, count++) = value;
        } while ((ops >>= 8) != 0);
        return base.InternSpine(fn, args[..count], key, headClosed: true);
    }

    // Both call sites require nonempty operands. The four shortest
    // programs can feed the interner directly without a temporary span.
    private uint Gather<T>(in ApplicationCode code, uint env, uint sub, ReadOnlySpan<uint> registers)
        where T : struct
    {
        if (typeof(T) == typeof(RegisterOperand)) CountTraverse();
        CountTraverse();
        uint fn = EvalConst(code.Head, in TermAt(code.Head), sub);
        ulong ops = code.Operands;
        if (typeof(T) == typeof(FrameOperand))
        {
            ref readonly EnvNode en = ref base.EnvAt(env);
            if ((en.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit)
                return GatherFrameDense(fn, ops, code.Arity, base.EnvPool, (int)en.A, en.B);
        }
        uint a = Operand<T>(ops, env, registers);
        if ((ops >>= 8) == 0) return base.InternApp1(fn, a, headClosed: true);
        uint b = Operand<T>(ops, env, registers);
        if ((ops >>= 8) == 0) return base.InternApp2(fn, a, b, headClosed: true);
        uint c = Operand<T>(ops, env, registers);
        if ((ops >>= 8) == 0) return base.InternApp3(fn, a, b, c, headClosed: true);
        uint d = Operand<T>(ops, env, registers);
        if ((ops >>= 8) == 0) return base.InternApp4(fn, a, b, c, d, headClosed: true);
        return GatherRest<T>(fn, a, b, c, d, ops, code.Arity, env, registers);
    }

    private uint GatherFrameDense(uint fn, ulong ops, int arity, uint[] pool, int start, uint len)
    {
        CountTraverse();
        uint idx = (byte)ops - 1u;
        uint a = idx < len ? pool[start + (int)idx] : LooseArgument(idx);
        if ((ops >>= 8) == 0) return base.InternApp1(fn, a, headClosed: true);
        CountTraverse();
        idx = (byte)ops - 1u;
        uint b = idx < len ? pool[start + (int)idx] : LooseArgument(idx);
        if ((ops >>= 8) == 0) return base.InternApp2(fn, a, b, headClosed: true);
        CountTraverse();
        idx = (byte)ops - 1u;
        uint c = idx < len ? pool[start + (int)idx] : LooseArgument(idx);
        if ((ops >>= 8) == 0) return base.InternApp3(fn, a, b, c, headClosed: true);
        CountTraverse();
        idx = (byte)ops - 1u;
        uint d = idx < len ? pool[start + (int)idx] : LooseArgument(idx);
        if ((ops >>= 8) == 0) return base.InternApp4(fn, a, b, c, d, headClosed: true);

        Unsafe.SkipInit(out Spine8Val buf);
        Span<uint> args = buf;
        args[0] = a;
        args[1] = b;
        args[2] = c;
        args[3] = d;
        var key = new ValueStore.SpineHash(fn, arity);
        key.Add(a);
        key.Add(b);
        key.Add(c);
        key.Add(d);
        int count = 4;
        do
        {
            CountTraverse();
            idx = (byte)ops - 1u;
            uint value = idx < len ? pool[start + (int)idx] : LooseArgument(idx);
            key.Add(value);
            args[count++] = value;
        } while ((ops >>= 8) != 0);
        return base.InternSpine(fn, args[..count], key, headClosed: true);
    }

    private uint GatherRest<T>(uint fn, uint a, uint b, uint c, uint d, ulong ops, int arity, uint env, ReadOnlySpan<uint> registers)
        where T : struct
    {
        Unsafe.SkipInit(out Spine8Val buf);
        Span<uint> args = buf;
        args[0] = a;
        args[1] = b;
        args[2] = c;
        args[3] = d;
        var key = new ValueStore.SpineHash(fn, arity);
        key.Add(a);
        key.Add(b);
        key.Add(c);
        key.Add(d);
        int count = 4;
        do
        {
            uint value = Operand<T>(ops, env, registers);
            key.Add(value);
            args[count++] = value;
        } while ((ops >>= 8) != 0);
        return base.InternSpine(fn, args[..count], key, headClosed: true);
    }
#else
    private uint RunApplication(ApplicationCode code, uint env, uint sub, ReadOnlySpan<uint> registers, bool reverse)
    {
        // EvalRev visits a closed constant twice, through Eval and EvalRev.
        if (reverse) CountTraverse();
        CountTraverse();
        uint fn = EvalConst(code.Head, in TermAt(code.Head), sub);
        Span<uint> args = stackalloc uint[sizeof(ulong)];
        int count = 0;
        for (ulong ops = code.Operands; ops != 0; ops >>= 8)
        {
            CountTraverse();
            uint index = (byte)ops - 1u;
            if (reverse && index >= (uint)registers.Length) return LooseArgument(index);
            args[count++] = reverse ? registers[registers.Length - 1 - (int)index] : base.EnvLookup(env, index);
        }
#if DIESIS_V5
        return base.ConstantApplication(fn, args[..count]);
#else
        return count switch
        {
            1 => base.MkApp1(fn, args[0]),
            2 => base.MkApp2(fn, args[0], args[1]),
            _ => base.MkApp(fn, args[..count]),
        };
#endif
    }

#endif
}
#endif
