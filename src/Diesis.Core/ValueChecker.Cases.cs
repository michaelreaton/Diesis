#if DIESIS_V5
using System;
using System.Buffers;

namespace Diesis;

internal sealed partial class ValueChecker
{
    // A definition whose value applies a recursor, or another such definition,
    // to exactly its arguments and only forwards bound variables. Each minor
    // premise is an outer binder or a wrapper whose body applies an outer
    // binder to some of the wrapper's binders and to closed arguments.
    // Generated `casesOn` definitions, `ite`, `dite` and simple matchers have
    // this shape. Reduction checks the recursor's rule shape again.
    private sealed class CasesCode(
        ConstantInfo[] chain, int arity, ConstantInfo rec, int recArity, int major,
        int[] alts, int[] binders, int[][] programs, ExprId[][] closed)
    {
        // The definitions unfolded in turn, starting with the applied one.
        internal readonly ConstantInfo[] Chain = chain;
        internal readonly int Arity = arity;
        // The recursor as declared when the chain was decoded.
        internal readonly ConstantInfo Rec = rec;
        internal readonly int RecArity = recArity;
        internal readonly int Major = major;
        internal readonly int[] Alts = alts;
        // The binders of each recursor minor's wrapper, or -1 when the
        // recursor receives the alternative itself.
        internal readonly int[] Binders = binders;
        // The arguments each alternative receives: a field index, or the
        // complement of an index into the closed arguments.
        internal readonly int[][] Programs = programs;
        // Closed arguments, each without universe parameters.
        internal readonly ExprId[][] Closed = closed;
    }

    private readonly struct CasesEntry(ConstantInfo? owner, CasesCode? code)
    {
        internal readonly ConstantInfo? Owner = owner;
        internal readonly CasesCode? Code = code;
    }

    // Marks an induction hypothesis among a wrapper's inputs.
    private const int Hypothesis = int.MinValue;
    // Names can be sparse and very large. A collision evicts only a
    // decoded shape. The declaration identity is always verified.
    private readonly CasesEntry[] _cases = new CasesEntry[4096];

    private bool MaySelectBranch(ConstantInfo target)
    {
        ref readonly CasesEntry entry = ref _cases[target.Name.Value & (_cases.Length - 1)];
        return !ReferenceEquals(entry.Owner, target) || entry.Code?.Chain.Length == 1;
    }

    private ConstantInfo? CasesDeclaration(NameId name)
    {
        ConstantInfo? info = _env.Find(name);
        if (info is null || info.Order >= _visibleBelow) return null;
        if (_checkState is { } state && (uint)info.Order < (uint)state.Length
            && state[info.Order] > _readableState) return null;
        return info;
    }

    // Decode a direct recursor call, or a matcher forwarding its
    // arguments to such a call. Longer chains unfold normally.
    private CasesCode? CasesFor(NameId name, bool directOnly = false)
    {
        ConstantInfo? info = CasesDeclaration(name);
        if (info is null) return null;
        ref CasesEntry entry = ref _cases[name.Value & (_cases.Length - 1)];
        if (ReferenceEquals(entry.Owner, info))
        {
            if (!directOnly || entry.Code is null) return entry.Code;
            if (entry.Code.Chain.Length != 1) return null;
            if (ChainCurrent(entry.Code)) return entry.Code;
        }
        CasesCode? code = DecodeCases(info, directOnly);
        // Failure to decode a direct call does not exclude a matcher.
        if (!directOnly || code is not null) entry = new CasesEntry(info, code);
        return code;
    }

    private bool ChainCurrent(CasesCode code)
    {
        foreach (ConstantInfo info in code.Chain)
        {
            if (!ReferenceEquals(_env.Find(info.Name), info)) return false;
        }
        return ReferenceEquals(_env.Find(code.Rec.Name), code.Rec);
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

        int count = 0;
        ExprId head = body;
        while (_a.Kind(head) == ExprKind.App)
        {
            head = _a.AppFn(head);
            count++;
        }
        if (_a.Kind(head) != ExprKind.Const) return null;
        NameId headName = new((int)_a[head].A);
        ConstantInfo? headInfo = CasesDeclaration(headName);
        if (headInfo is null || _a.ConstLevels(head).Length != headInfo.LevelParams.Length) return null;

        ExprId[] args = new ExprId[count];
        ExprId walk = body;
        for (int i = count - 1; i >= 0; i--)
        {
            args[i] = _a.AppArg(walk);
            walk = _a.AppFn(walk);
        }

        RecursorMeta? rec = _owner.FindRecursor(headName);
        if (rec is not null)
        {
            if ((LeanProfile.Renovated && rec.RuleRightHandSides.Length == 0) || rec.IsK || rec.MutualCases is not null || rec.NumMotives != 1
                || count != rec.Arity || rec.NumMinors != (uint)rec.CtorNames.Length)
                return null;
            if (!TryOuter(args[rec.MajorPosition], 0, arity, out int major)) return null;
            int minors = (int)rec.NumMinors;
            int[] alts = new int[minors];
            int[] binders = new int[minors];
            int[][] programs = new int[minors][];
            ExprId[][] closed = new ExprId[minors][];
            int first = (int)(rec.NumParams + rec.NumMotives);
            for (int c = 0; c < minors; c++)
            {
                int fields = (int)rec.CtorFieldCounts[c];
                int[] inputs = new int[fields + rec.RecursiveFields[c].Length];
                for (int i = 0; i < inputs.Length; i++) inputs[i] = i < fields ? i : Hypothesis;
                if (!TryForward(args[first + c], arity, inputs, [], out alts[c], out binders[c],
                        out programs[c], out closed[c]))
                    return null;
            }
            return new CasesCode([info], arity, headInfo, rec.Arity, major, alts, binders, programs, closed);
        }

        // Another cases-shaped definition, applied to exactly its parameters.
        if (directOnly) return null;
        CasesCode? inner = CasesFor(headName, directOnly: true);
        if (inner is null || count != inner.Arity) return null;
        if (!TryOuter(args[inner.Major], 0, arity, out int outerMajor)) return null;
        int n = inner.Alts.Length;
        int[] outerAlts = new int[n];
        int[][] outerPrograms = new int[n][];
        ExprId[][] outerClosed = new ExprId[n][];
        for (int c = 0; c < n; c++)
        {
            if (!TryForward(args[inner.Alts[c]], arity, inner.Programs[c], inner.Closed[c],
                    out outerAlts[c], out _, out outerPrograms[c], out outerClosed[c]))
                return null;
        }
        ConstantInfo[] chain = [info, .. inner.Chain];
        return new CasesCode(chain, arity, inner.Rec, inner.RecArity, outerMajor, outerAlts, inner.Binders,
            outerPrograms, outerClosed);
    }

    // Accept an outer binder, or a wrapper with one binder per input whose body applies an
    // outer binder to some of those binders and to closed arguments. An induction
    // hypothesis may only be discarded.
    private bool TryForward(ExprId minor, int arity, int[] inputs, ExprId[] closedIn,
        out int position, out int binders, out int[] program, out ExprId[] closed)
    {
        binders = -1;
        program = inputs;
        closed = closedIn;
        if (TryOuter(minor, 0, arity, out position))
            return Array.IndexOf(inputs, Hypothesis) < 0;

        int depth = inputs.Length;
        ExprId inner = minor;
        for (int i = 0; i < depth; i++)
        {
            if (_a.Kind(inner) != ExprKind.Lam) return false;
            inner = _a.BindingBody(inner);
        }

        int count = 0;
        ExprId walk = inner;
        while (_a.Kind(walk) == ExprKind.App)
        {
            walk = _a.AppFn(walk);
            count++;
        }
        if (!TryOuter(walk, depth, arity, out position)) return false;

        int[] sources = new int[count];
        var more = new System.Collections.Generic.List<ExprId>(closedIn);
        for (int i = count - 1; i >= 0; i--)
        {
            ExprId arg = _a.AppArg(inner);
            inner = _a.AppFn(inner);
            ref readonly Node an = ref _a[arg];
            if (an.Tag == ExprKind.BVar && an.A < (uint)depth)
            {
                int source = inputs[depth - 1 - (int)an.A];
                if (source == Hypothesis) return false;
                sources[i] = source;
            }
            else if (an.LooseBVars == 0 && (an.Flags & ExprTraits.HasLevelParam) == 0 && !_a.HasFVar(arg))
            {
                sources[i] = ~more.Count;
                more.Add(arg);
            }
            else return false;
        }
        binders = depth;
        program = sources;
        closed = [.. more];
        return true;
    }

    // Resolve a variable under `depth` local binders to an outer binder position.
    private bool TryOuter(ExprId e, int depth, int arity, out int position)
    {
        position = 0;
        if (_a.Kind(e) != ExprKind.BVar) return false;
        uint index = _a[e].A;
        if (index < (uint)depth || index - (uint)depth >= (uint)arity) return false;
        position = arity - 1 - (int)(index - (uint)depth);
        return true;
    }

    /// <summary>
    /// Reduces a saturated application of a cases-shaped definition whose major
    /// premise reaches a constructor. The result is the one the delta steps, the
    /// recursor step and the beta steps through the wrappers would produce. Any
    /// other outcome leaves the ordinary unfolding to the caller.
    /// </summary>
    private bool TryReduceCases(uint val, out uint result, bool oneDelta = false)
    {
        result = 0;
        ref readonly ValNode n = ref _store.Nodes[val];
        if (n.Kind != ValKind.NeuApp) return false;
        uint headVal = n.A;
        ref readonly ValNode hn = ref _store.Nodes[headVal];
        if (hn.Kind != ValKind.NeuConst) return false;
        var args = new SpineCaseArgs((int)n.B, (int)n.C);
        return TryReduceCasesCore(new NameId((int)hn.A), (uint)_store.LevelListLen[hn.B], ref args, [], out result, oneDelta);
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
        public uint Get(ValueChecker checker, int index) => checker._store.SpinePool[start + index];
    }

    // Arguments still in a definition body. Each is evaluated at most once,
    // in its frame, when the selection first needs it.
    private ref struct BodyCaseArgs(ExprId[] exprs, uint env, uint sub, Span<uint> values) : ICaseArgs
    {
        private readonly Span<uint> _values = values;
        public readonly int Count => exprs.Length;
        public readonly uint Get(ValueChecker checker, int index)
        {
            uint known = _values[index];
            if (known != 0) return known - 1;
            uint value = checker.Eval(exprs[index], env, sub);
            _values[index] = value + 1;
            return value;
        }
    }

    // The selection made by TryReduceCases. Trailing arguments of an
    // enclosing unfolded call follow the call's own extra arguments.
    private bool TryReduceCasesCore<T>(NameId name, uint levels, ref T args, ReadOnlySpan<uint> tail, out uint result, bool oneDelta = false)
        where T : ICaseArgs, allows ref struct
    {
        result = 0;
        int spineLen = args.Count;
        CasesCode? code = CasesFor(name);
        if (code is null || spineLen < code.Arity || (oneDelta && code.Chain.Length != 1)) return false;

        // The same reads as the unfoldings and the recursor step.
        ConstantInfo? info = FindConstant(name);
        if (info is null || !ReferenceEquals(info, code.Chain[0]) || levels != (uint)info.LevelParams.Length)
            return false;
        for (int i = 1; i < code.Chain.Length; i++)
        {
            if (!ReferenceEquals(FindConstant(code.Chain[i].Name), code.Chain[i]))
            {
                if (!ChainCurrent(code)) _cases[name.Value & (_cases.Length - 1)] = default;
                return false;
            }
        }
        RecursorMeta? rec = FindVisibleRecursor(code.Rec.Name);
        if (rec is null || rec.Arity != code.RecArity || rec.NumMinors != (uint)code.Alts.Length) return false;
        if (!ReferenceEquals(FindConstant(rec.Name), code.Rec))
        {
            if (!ChainCurrent(code)) _cases[name.Value & (_cases.Length - 1)] = default;
            return false;
        }

        // The recursor would apply a constant minor without the major. A wrapper
        // reads an outer binder, so only a passed-through minor can be constant.
        int last = code.Alts.Length - 1;
        if (rec.ConstantMinorArity != 0 && last >= 0 && code.Binders[last] < 0)
        {
            if (code.Chain.Length != 1) return false;
            ValNode minor = _store.Nodes[args.Get(this, code.Alts[last])];
            if (minor.Kind == ValKind.Lam && rec.TryConstantMinor(_a, new ExprId(minor.A), out _))
                return false;
        }

        foreach (ConstantInfo _ in code.Chain) Burn();
        uint major = Whnf(args.Get(this, code.Major));
        ConstructorMeta? seen = null;
        if (TryExpandNatLit(major, out uint expNat)) major = expNat;
        else if (TryExpandStrLit(major, out uint expStr)) major = Whnf(expStr);
        else if ((seen = ConstructorHead(major)) is null
            && TryEtaExpandStructure(rec.InductiveName, major, out uint reassembled))
            major = reassembled;

        ref readonly ValNode mn = ref _store.Nodes[major];
        uint ctorHead;
        int ctorStart = 0;
        int ctorLen = 0;
        if (mn.Kind == ValKind.NeuConst) ctorHead = major;
        else if (mn.Kind == ValKind.NeuApp)
        {
            ctorHead = mn.A;
            ctorStart = (int)mn.B;
            ctorLen = (int)mn.C;
            if (_store.Nodes[ctorHead].Kind != ValKind.NeuConst) return false;
        }
        else return false;

        ConstructorMeta? ctor = seen ?? FindVisibleConstructor(new NameId((int)_store.Nodes[ctorHead].A));
        if (ctor is null || ctor.InductiveName != rec.InductiveName
            || (uint)ctorLen != ctor.NumParams + ctor.NumFields)
            return false;
        int c = (int)ctor.Cidx;
        if (c >= rec.CtorNames.Length || rec.CtorNames[c] != ctor.Name
            || ctor.NumFields != rec.CtorFieldCounts[c])
            return false;
        int hypotheses = rec.RecursiveFields[c].Length;
        int binders = code.Binders[c];
        if (binders < 0 ? hypotheses != 0 : binders != (int)ctor.NumFields + hypotheses) return false;

        int[] program = code.Programs[c];
        ExprId[] closed = code.Closed[c];
        int fieldStart = ctorStart + (int)ctor.NumParams;
        int extra = spineLen - code.Arity;
        int total = program.Length + extra + tail.Length;
        uint alt = args.Get(this, code.Alts[c]);
        if (total == 0)
        {
            result = alt;
            return true;
        }

        uint[]? rented = total <= 32 ? null : ArrayPool<uint>.Shared.Rent(total);
        Span<uint> callArgs = rented is null ? stackalloc uint[total] : rented.AsSpan(0, total);
        try
        {
            for (int i = 0; i < extra; i++)
                callArgs[program.Length + i] = args.Get(this, code.Arity + i);
            tail.CopyTo(callArgs[(program.Length + extra)..]);
            for (int i = 0; i < program.Length; i++)
            {
                int source = program[i];
                callArgs[i] = source >= 0
                    ? _store.SpinePool[fieldStart + source]
                    : Eval(closed[~source], ValueStore.EmptyEnv, ValueStore.EmptySub);
            }
            result = ApplyMany(alt, callArgs);
            return true;
        }
        finally
        {
            if (rented is not null) ArrayPool<uint>.Shared.Return(rented);
        }
    }
}
#endif
