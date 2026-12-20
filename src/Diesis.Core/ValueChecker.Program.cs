#if DIESIS_V2
using System;
using System.Numerics;
using System.Runtime.CompilerServices;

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
    }

    private uint _generation = 1;
    private readonly CallLink[] _links = new CallLink[4096];

#if DIESIS_V5
    // The binder, application, call and projection codes hold syntax ids
    // only. An id names another term only after a rollback, which advances
    // the arena epoch, or in another arena, such as the next round's fork.
    private ExprArena? _codeArena;
    private int _codeEpoch = -1;
#endif

    private void ResetPrograms()
    {
        if (++_generation == 0)
        {
            Array.Clear(_links);
            _generation = 1;
        }
#if DIESIS_V5
        if (ReferenceEquals(_codeArena, _a) && _codeEpoch == _a.Epoch) return;
        _codeArena = _a;
        _codeEpoch = _a.Epoch;
#endif
#if DIESIS_V3
        Array.Clear(_projections);
#endif
        Array.Clear(_binders);
        Array.Clear(_programs);
#if DIESIS_V4
        Array.Clear(_calls);
#endif
    }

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
        ref readonly Node root = ref _a[type];
        if (root.Tag != ExprKind.ForallE)
        {
            piSub = ValueStore.EmptySub;
            fallback = GetConstType(info, list);
            return false;
        }
        fallback = 0;
        piSub = (root.Flags & ExprTraits.HasLevelParam) != 0
            ? _store.InternSubForConst(name, info.LevelParams, list)
            : ValueStore.EmptySub;
        if (link)
            slot = new CallLink { Generation = _generation, Expr = head.Value, Parameters = parameters, Sub = piSub };
        return true;
    }

#if DIESIS_V4
    // Decode the lambda prefix once per source and supplied arity. No value
    // ids live in the code, so substitution and scratch stores stay separate.
    private readonly record struct CallCode(uint Source, int Arity, ExprId Body, int Count, uint Reads);
    private readonly CallCode[] _calls = new CallCode[4096];

    private CallCode Call(ExprId source, int arity)
    {
        ref CallCode code = ref _calls[source.Value & (uint)(_calls.Length - 1)];
        if (code.Source == source.Value && code.Arity == arity) return code;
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
        code = new CallCode(source.Value, arity, body, count, reads);
        return code;
    }

    private uint BindCall(CallCode code, ReadOnlySpan<uint> args)
    {
        // Intern a complete environment so the normal closure graph can
        // share the body, even after the stack arguments have gone away.
#if DIESIS_V5
        uint frame = _store.TryRegisterFrame(args[..code.Count], code.Reads);
        return frame != ValueStore.EmptyEnv ? frame : BindCallSlow(code, args);
    }

    private uint BindCallSlow(CallCode code, ReadOnlySpan<uint> args)
    {
#endif
        Span<uint> frame = stackalloc uint[code.Count];
        for (int i = 0; i < frame.Length; i++)
            frame[i] = ((code.Reads >> i) & 1) != 0 ? args[frame.Length - 1 - i] : ValueStore.DummyVal;
        return _store.EnvFrame(frame);
    }
#endif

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

#if DIESIS_V5
    // A long session reads more telescopes than the earlier table kept apart.
    private readonly BinderCode[] _binders = new BinderCode[16384];
#else
    private readonly BinderCode[] _binders = new BinderCode[4096];
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private BinderCode Binder(ExprId pi)
    {
        ref BinderCode slot = ref _binders[pi.Value & (uint)(_binders.Length - 1)];
        if (slot.Key != pi.Value + 1) slot = CompileBinder(pi);
        return slot;
    }

    private BinderCode CompileBinder(ExprId pi)
    {
        ref readonly Node node = ref _a[pi];
        if (node.Tag != ExprKind.ForallE) return default;
        ExprId domain = new(node.A);
        ref readonly Node d = ref _a[domain];
        uint next = node.B;
        if (_a.UsesBVar0(new ExprId(next))) next |= 1u << 31;
#if DIESIS_V5
        uint operand = d.Tag switch
        {
            ExprKind.BVar when d.A < GeneralDomain => d.A,
            ExprKind.Const when d.B == 0 && d.A < MonoDomain => MonoDomain | d.A,
            ExprKind.Sort when d.A < SortDomain => SortDomain | d.A,
            _ => GeneralDomain
        };
        return new BinderCode(pi.Value + 1, domain, next, operand);
#else
        return new BinderCode(pi.Value + 1, domain, next, d.Tag == ExprKind.BVar ? d.A : uint.MaxValue);
#endif
    }

#if DIESIS_V5
    // Keep small register indices unchanged. Larger indices and level
    // ids that need the tag bits still use the general syntax matcher.
    private const uint GeneralDomain = SortDomain - 1;
    private const uint SortDomain = 1u << 30;
    private const uint MonoDomain = 1u << 31;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MatchesBinder(in BinderCode code, uint actual, ReadOnlySpan<uint> registers, uint sub)
    {
        uint operand = code.Register;
        if (operand < SortDomain)
            return MatchesValRev(actual, code.Domain, registers, sub);
        ref readonly ValNode value = ref _store.Nodes[actual];
        if (operand >= MonoDomain)
            return value.Kind == ValKind.NeuConst && value.A == (operand ^ MonoDomain)
                && value.B == ValueStore.EmptyLevelList;
        return value.Kind == ValKind.Sort
            && value.A == (uint)EvalLevel(new LevelId((int)(operand ^ SortDomain)), sub).Value;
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
    private readonly ApplicationCode[] _programs = new ApplicationCode[16384];
#else
    private readonly ApplicationCode[] _programs = new ApplicationCode[4096];
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ApplicationCode Program(ExprId expr, in Node node)
    {
        ref ApplicationCode slot = ref _programs[expr.Value & (uint)(_programs.Length - 1)];
        if (slot.Key != expr.Value + 1) slot = CompileApplication(expr, in node);
        return slot;
    }

    private ApplicationCode CompileApplication(ExprId expr, in Node root)
    {
        ExprId head = new(root.C);
        ulong operands = 0;
        if (_a.Kind(head) == ExprKind.Const)
        {
            ref readonly Node node = ref root;
            while (true)
            {
                ref readonly Node arg = ref _a[new ExprId(node.B)];
                if (arg.Tag != ExprKind.BVar || arg.A >= byte.MaxValue || (operands >> 56) != 0)
                {
                    operands = 0;
                    break;
                }
                operands = (operands << 8) | (arg.A + 1);
                if (node.A == head.Value) break;
                node = ref _a[new ExprId(node.A)];
            }
        }
        return new ApplicationCode(expr.Value + 1, head, operands);
    }

#if DIESIS_V5
    private readonly struct FrameOperand { }
    private readonly struct RegisterOperand { }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint RunApplication(ApplicationCode code, uint env, uint sub, ReadOnlySpan<uint> registers, bool reverse)
        => reverse
            ? Gather<RegisterOperand>(in code, env, sub, registers)
            : Gather<FrameOperand>(in code, env, sub, registers);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint Operand<T>(ulong ops, uint env, ReadOnlySpan<uint> registers) where T : struct
    {
        CountTraverse();
        uint index = (byte)ops - 1u;
        if (typeof(T) == typeof(FrameOperand)) return _store.EnvLookup(env, index);
        if (index >= (uint)registers.Length) return LooseArgument(index);
        return registers[registers.Length - 1 - (int)index];
    }

    // Both call sites require nonempty operands. The two shortest
    // programs can feed the interner directly without a temporary span.
    private uint Gather<T>(in ApplicationCode code, uint env, uint sub, ReadOnlySpan<uint> registers)
        where T : struct
    {
        if (typeof(T) == typeof(RegisterOperand)) CountTraverse();
        CountTraverse();
        uint fn = EvalConst(code.Head, in _a[code.Head], sub);
        ulong ops = code.Operands;
        uint a = Operand<T>(ops, env, registers);
        if ((ops >>= 8) == 0) return _store.InternApp1(fn, a);
        uint b = Operand<T>(ops, env, registers);
        if ((ops >>= 8) == 0) return _store.InternApp2(fn, a, b);
        Span<uint> args = stackalloc uint[sizeof(ulong)];
        args[0] = a;
        args[1] = b;
        var key = new ValueStore.SpineHash(fn, code.Arity);
        key.Add(a);
        key.Add(b);
        int count = 2;
        do
        {
            uint value = Operand<T>(ops, env, registers);
            key.Add(value);
            args[count++] = value;
        } while ((ops >>= 8) != 0);
        return _store.InternSpine(fn, args[..count], key);
    }
#else
    private uint RunApplication(ApplicationCode code, uint env, uint sub, ReadOnlySpan<uint> registers, bool reverse)
    {
        // EvalRev visits a closed constant twice, through Eval and EvalRev.
        if (reverse) CountTraverse();
        CountTraverse();
        uint fn = EvalConst(code.Head, in _a[code.Head], sub);
        Span<uint> args = stackalloc uint[sizeof(ulong)];
        int count = 0;
        for (ulong ops = code.Operands; ops != 0; ops >>= 8)
        {
            CountTraverse();
            uint index = (byte)ops - 1u;
            if (reverse && index >= (uint)registers.Length) return LooseArgument(index);
            args[count++] = reverse ? registers[registers.Length - 1 - (int)index] : _store.EnvLookup(env, index);
        }
#if DIESIS_V5
        return _store.ConstantApplication(fn, args[..count]);
#else
        return count switch
        {
            1 => _store.MkApp1(fn, args[0]),
            2 => _store.MkApp2(fn, args[0], args[1]),
            _ => _store.MkApp(fn, args[..count]),
        };
#endif
    }

#endif

    // Execute the same program as a sufficient conversion test. The head
    // must have the exact universe instance. Each operand equality must
    // already hold. Failure gives the full conversion engine another try.
    private bool MatchApplication(ApplicationCode code, in ValNode actual, ReadOnlySpan<uint> registers, uint sub)
    {
        if (actual.C != code.Arity || !MatchesLeaf(actual.A, code.Head, in _a[code.Head], registers, sub))
            return false;

        uint at = actual.B;
        for (ulong ops = code.Operands; ops != 0; ops >>= 8)
        {
            int offset = (byte)ops;
            if (offset > registers.Length) return false;
            uint left = _store.SpinePool[at++];
            uint right = registers[registers.Length - offset];
            if (left != right && !_store.HasDefEqPos(left, right)) return false;
        }
        return true;
    }
}
#endif
