// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis;

internal enum ConstantKind : byte
{
    Axiom = 0,
    Definition = 1,
    Theorem = 2,
    Opaque = 3,
    Quot = 4,
    Inductive = 5,
    Constructor = 6,
    Recursor = 7,
}

/// <summary>Reduction hint: the order in which lazy delta unfolds definitions.</summary>
/// <remarks>
/// A hint never forbids unfolding, as in Lean's kernel. When two definitions meet, an
/// abbreviation is unfolded before a regular definition, a regular one before an opaque one,
/// and of two regular ones the greater height first.
/// </remarks>
internal enum ReducibilityKind : byte
{
    /// <summary>Unfolded last.</summary>
    Opaque = 0,

    /// <summary>Unfolded first.</summary>
    Abbrev = 1,

    /// <summary>Unfolded by height, the greater first.</summary>
    Regular = 2,
}

/// <summary>
/// A definition <c>fun x₁ … xₙ => xᵢ.f</c> that only projects one of its arguments: how many it takes,
/// which one it reads, and the field. The arity is zero for any other value.
/// </summary>
internal sealed class ProjectionCode(int arity, int source, NameId structure, uint field)
{
    internal static readonly ProjectionCode None = new(0, 0, default, 0);
    internal readonly int Arity = arity, Source = source;
    internal readonly NameId Structure = structure;
    internal readonly uint Field = field;

    // The first 64 parameters other than the structure. They leave no trace once the function
    // is unfolded, so Lean, which unfolds two calls at once, never compares them. A call with
    // fewer arguments than parameters does not unfold, and neither does one that is a proof.
    // There they count.
    internal readonly ulong Unread = (arity >= 64 ? ulong.MaxValue : (1UL << arity) - 1) & ~(source >= 64 ? 0 : 1UL << source);
}

/// <summary>A constant admitted to the environment.</summary>
internal sealed class ConstantInfo
{
    public ConstantInfo(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility,
        uint height)
    {
        Kind = kind;
        Name = name;
        LevelParams = levelParams;
        Type = type;
        Value = value;
        IsDeltaCandidate = value.HasValue && kind is ConstantKind.Definition or ConstantKind.Theorem;
        Reducibility = reducibility;
        Height = height;
    }

    public ConstantKind Kind { get; }
    public NameId Name { get; }
    public NameId[] LevelParams { get; }
    public ExprId Type { get; }

    /// <summary>The definiens, when the constant has one.</summary>
    public ExprId? Value { get; }

    public ReducibilityKind Reducibility { get; }

    /// <summary>
    /// The height of a regular definition: the one its declaration states when it states one,
    /// otherwise one more than the greatest height among the constants it references. Zero for
    /// a theorem, an opaque constant, an axiom and a definition whose hint is not regular, for
    /// which it is never read.
    /// </summary>
    /// <remarks>
    /// Lazy delta unfolds the taller of two regular definitions first, and both at once when
    /// they are equally tall. The height only orders unfolding: a wrong one can cost time, or
    /// leave a true equation undecided, and cannot make a false one hold.
    /// </remarks>
    public uint Height { get; }

    /// <summary>Whether delta may unfold this constant at all.</summary>
    /// <remarks>
    /// Definitions and theorems unfold; opaque constants never do. A definition's reducibility
    /// hint, including the hint <c>opaque</c>, only orders unfolding and never forbids it: a
    /// definition exported with that hint is still definitionally equal to its value.
    /// </remarks>
    /// <summary>
    /// The position of this constant among everything the environment ever admitted: a constant
    /// admitted later has a greater one. -1 until the environment admits it.
    /// </summary>
    /// <remarks>
    /// Read where a declaration is checked after later declarations are already in the
    /// environment (<see cref="TypeChecker.CheckRegistered"/>): it may name only constants
    /// with a smaller order than its own, which are the ones that were there when a check in
    /// file order would have reached it.
    /// </remarks>
    public int Order { get; internal set; } = -1;

    // What the value projects, null until someone asks. It is a function of the
    // value alone and never changes, so threads that work it out at the same
    // time store equal objects. All its fields are written before it is stored.
    internal ProjectionCode? Projection;

    // The constant that the value applies below all its binders, by number, and how many
    // binders those are: 0 until someone asks, -1 if there is none. A function of
    // the value alone, like the above. The number of binders, at most 65,535, is written first.
    internal int AppliedBelowBinders;
    internal ushort BindersAbove;

    // An application to fewer arguments than this is no proof, by the type as written:
    // 0 until someone asks, -1 if the type does not say so. Then the type may end in one of the
    // arguments. If it does, that is the one at NotProofArgument, which is -1 otherwise, below
    // NotProofBinders binders. Those two are written first.
    internal int NotProofBelow;
    internal short NotProofArgument, NotProofBinders;

    // Which of the first 64 arguments are proofs, by the type as written. Counts
    // only once ProofArgumentsKnown is set, which is written after it.
    internal ulong ProofArguments;
    internal bool ProofArgumentsKnown;

    public bool IsDeltaCandidate { get; }

    /// <summary>
    /// Whether this constant is an assumption rather than a construction: an axiom, or one of
    /// the four quotient constants, which the kernel admits without a definition.
    /// </summary>
    public bool IsAxiomatic => Kind is ConstantKind.Axiom or ConstantKind.Quot;
}

/// <summary>
/// The set of admitted constants.
/// </summary>
/// <remarks>
/// Nothing is ever replaced. The only removal is a checker withdrawing what it admitted while
/// an admission was open that was not kept: the constants of an inductive declaration that
/// failed a check after some of them were admitted, and anything else declared inside that
/// admission. It happens only while no other thread reads the environment, and only if one
/// checker was made over it: with several of them the environment does nothing but grow.
/// </remarks>
internal sealed class Env
{
    // Dense NameId-indexed array for O(1) lookup with zero hashing; sparse overflow
    // dictionary handles negative or non-contiguous NameIds without padding huge gaps.
    private ConstantInfo?[] _dense = new ConstantInfo?[1024];
    private Dictionary<int, ConstantInfo>? _sparse;
    private int _count;
    private readonly Dictionary<int, NameId[]> _axiomClosureCache = new();
    private int _nextOrder;

    /// <summary>
    /// The order the next admitted constant gets: every constant admitted so far has a smaller
    /// one, every later constant this one or a greater.
    /// </summary>
    internal int NextOrder => _nextOrder;
    internal long Withdrawals { get; private set; }
    private bool _frozen;
    // In a branch, the environment it lies over. A branch has no array: what it adds is in its
    // dictionary, and every other name is looked up in that one.
    private readonly Env? _below;
    private bool _hasBranches;
    // Whether Add has more to look at than its own array: frozen, or a branch.
    private bool _addsWithCare;
    private volatile bool _looksIntoProofs;
    private int _checkers, _openAdmissions;
    // Where the terms of the constants are: in the arena of the first checker.
    private ExprArena? _terms;

    public Env()
    {
    }

    private Env(Env below)
    {
        _below = below;
        _dense = [];
        _addsWithCare = true;
        _count = below._count;
        _nextOrder = below._nextOrder;
        _looksIntoProofs = below._looksIntoProofs;
    }

    /// <summary>
    /// An environment that begins with every constant of this one and goes on by itself. What
    /// is admitted to it or withdrawn from it is unknown here and to every other branch.
    /// </summary>
    /// <remarks>
    /// This one must be frozen, and from the first branch on it stays so: a branch reads its
    /// tables for as long as it lives and never writes them. Several threads may each have
    /// branches at the same time.
    /// </remarks>
    internal Env Branch()
    {
        if (!_frozen)
            throw new InvalidOperationException("Only a frozen environment can be branched.");
        if (_below is not null)
            throw new InvalidOperationException("A branch of an environment cannot be branched again.");
        _hasBranches = true;
        return new Env(this);
    }

    /// <summary>
    /// Notes a checker made for this environment. The forks of a checker do not count: they
    /// read an environment that is frozen, and give up what they know when it was thawed.
    /// </summary>
    /// <exception cref="InvalidOperationException">Another checker has an admission open, or the terms of the constants are in another arena.</exception>
    /// <remarks>
    /// A constant holds the numbers of its type and value, and in another arena the same numbers are other
    /// terms. So all checkers of an environment share the arena of the first.
    /// <para>
    /// What a checker keeps rests on the environment only growing, and one that withdraws a
    /// constant empties its own tables and not those of another checker, which may also have
    /// admitted a theorem that names the constant. So an environment with several checkers
    /// does nothing but grow: no admission is open when the second one comes, and none is
    /// opened after that.
    /// </para>
    /// </remarks>
    internal void NoteChecker(ExprArena terms)
    {
        if (_openAdmissions != 0)
            throw new InvalidOperationException(
                "Another checker has an admission open on this environment, and could withdraw what this one uses.");
        if (_terms is not null && !ReferenceEquals(_terms, terms))
            throw new InvalidOperationException("The constants of this environment are made of the terms of another arena.");
        _terms = terms;
        _checkers++;
    }

    internal void NoteOpenAdmission()
    {
        if (_checkers > 1)
            throw new InvalidOperationException(
                "This environment has several checkers. An admission could withdraw what another one uses, so none can be opened.");
        _openAdmissions++;
    }

    internal void NoteClosedAdmission() => _openAdmissions--;

    /// <summary>
    /// Whether some constant can take data out of a proof, so that two equal proofs give data
    /// that is not found equal. Set for good, before a declaration can name the constant.
    /// </summary>
    /// <remarks>
    /// Lean compares two proofs at the same argument place by what they prove, and a comparison
    /// here leaves them out (<see cref="TypeChecker.ProofArgumentMask"/>). The answers differ
    /// only where equality does not chain: a proof of one statement, a proof of another, and
    /// between the two a third to which both are equal. That takes such a constant: a recursor
    /// into data that finds the constructor of a proof when it is written out, and finds none in
    /// an equal proof that is a variable. The rules of Lean 4.38 grant none. A proposition with
    /// constructors only has a recursor into data if it is K-like or has eta, and either gives
    /// the same for equal proofs, and a quotient is never a proposition. But a declaration can
    /// be stated here without the flags of 4.38, and then has the recursor of earlier versions.
    /// </remarks>
    internal bool LooksIntoProofs => _looksIntoProofs;

    internal void NoteLookIntoProofs() => _looksIntoProofs = true;

    /// <summary>
    /// Forbids admitting or withdrawing a constant until <see cref="Thaw"/>, so that several
    /// threads can read the environment at once: it is then read by all and written by none.
    /// </summary>
    public void Freeze()
    {
        if (_frozen) return;
        _frozen = true;
        _addsWithCare = true;
        Freezes++;
    }

    /// <summary>
    /// How many times the environment has been frozen. A checker forked for other threads is
    /// of one freeze, and is of no use once the environment was thawed: it may have changed.
    /// </summary>
    public long Freezes { get; private set; }

    /// <summary>Allows changes again. The caller must have stopped every other reader.</summary>
    /// <exception cref="InvalidOperationException">It has branches, which read it for good.</exception>
    public void Thaw()
    {
        if (_hasBranches)
            throw new InvalidOperationException("The environment has branches that read it, and stays frozen.");
        _frozen = false;
        _addsWithCare = _below is not null;
    }

    /// <summary>Whether <see cref="Freeze"/> is in force.</summary>
    public bool IsFrozen => _frozen;

    private void RequireWritable()
    {
        if (_frozen)
            throw new InvalidOperationException(
                "The environment is frozen while other threads read it; no constant can be admitted or withdrawn.");
    }

    public int Count => _count;

    /// <summary>
    /// Makes room at once for constants with names below <paramref name="names"/>, so that the
    /// array is not copied on the way there. It changes no answer.
    /// </summary>
    internal void MakeRoom(int names)
    {
        RequireWritable();
        // The names in the dictionary stay there, and are looked for there only when they are past
        // the end of the array: with one there already the array keeps its size.
        // A branch has none.
        if (_below is null && _sparse is null && names > _dense.Length && names <= 1 << 29)
            Array.Resize(ref _dense, names);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool Contains(NameId name) => Find(name) is not null;

    /// <summary>The constant if the array holds it, else null, also for one kept elsewhere.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ConstantInfo? FindDense(NameId name)
    {
        uint id = (uint)name.Value;
        ConstantInfo?[] dense = _dense;
        return id < (uint)dense.Length ? dense[id] : null;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ConstantInfo? Find(NameId name)
    {
        uint id = (uint)name.Value;
        ConstantInfo?[] dense = _dense;
        if (id < (uint)dense.Length) return dense[id];
        return FindSparse(name);
    }

    // Out of line, so callers that inline Find carry neither the dictionary
    // call nor the address-taken out local it needs, zeroed in their prolog.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ConstantInfo? FindSparse(NameId name)
    {
        return _sparse is not null && _sparse.TryGetValue(name.Value, out ConstantInfo? c) ? c : _below?.Find(name);
    }

    public ConstantInfo Get(NameId name)
        => Find(name) ?? throw new InvalidOperationException($"Unknown constant #{name.Value}.");

    public IEnumerable<ConstantInfo> Constants
    {
        get
        {
            for (Env? e = this; e is not null; e = e._below)
            {
                ConstantInfo?[] dense = e._dense;
                for (int i = 0; i < dense.Length; i++)
                    if (dense[i] is { } c) yield return c;
                if (e._sparse is not null)
                    foreach ((_, ConstantInfo c) in e._sparse) yield return c;
            }
        }
    }

    /// <summary>
    /// Admits a constant. The type checker calls this only after checking, and nothing else calls it.
    /// </summary>
    public void Add(ConstantInfo info)
    {
        // A new constant with a place in the array, and nothing to refuse.
        ConstantInfo?[] dense = _dense;
        if (info is not null && !_addsWithCare && info.Order < 0)
        {
            uint at = (uint)info.Name.Value;
            if (at < (uint)dense.Length && dense[at] is null)
            {
                info.Order = _nextOrder++;
                dense[at] = info;
                _count++;
                return;
            }
        }
        AddSlow(info!);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AddSlow(ConstantInfo info)
    {
        ArgumentNullException.ThrowIfNull(info);
        RequireWritable();
        if (Find(info.Name) is not null)
            throw new InvalidOperationException($"Constant #{info.Name.Value} is already declared.");
        if (info.Order >= 0)
            throw new InvalidOperationException($"Constant #{info.Name.Value} was already admitted to an environment.");
        info.Order = _nextOrder++;
        int raw = info.Name.Value;
        if (raw >= 0)
        {
            if (_below is not null)
            {
                (_sparse ??= []).Add(raw, info);
            }
            else if (raw < _dense.Length)
            {
                _dense[raw] = info;
            }
            else if (raw < (1 << 29) && raw < Math.Max(_dense.Length * 4, 65536))
            {
                int newLen = _dense.Length;
                while (newLen <= raw) newLen <<= 1;
                Array.Resize(ref _dense, newLen);
                _dense[raw] = info;
                if (_sparse is not null && _sparse.Count > 0)
                {
                    List<int>? promoted = null;
                    foreach (var kv in _sparse)
                    {
                        if ((uint)kv.Key < (uint)newLen)
                        {
                            _dense[kv.Key] = kv.Value;
                            (promoted ??= []).Add(kv.Key);
                        }
                    }
                    if (promoted is not null)
                        foreach (int k in promoted) _sparse.Remove(k);
                }
            }
            else
            {
                (_sparse ??= []).Add(raw, info);
            }
        }
        else
        {
            (_sparse ??= []).Add(raw, info);
        }
        _count++;
        // The axiom-closure cache is deliberately NOT invalidated here. A cached entry is only
        // ever stored when its walk reached no missing constant, and an environment that only
        // grows cannot change a constant's type or value — so a complete closure stays complete.
    }

    /// <summary>
    /// Withdraws a constant admitted inside an admission that was not kept. Only the kernel
    /// calls this, and only for constants it admitted within that same admission.
    /// </summary>
    internal void Withdraw(NameId name)
    {
        RequireWritable();
        if (_below?.Find(name) is not null)
            throw new InvalidOperationException($"Constant #{name.Value} belongs to the base of this environment and stays.");
        int raw = name.Value;
        bool removed = false;
        if ((uint)raw < (uint)_dense.Length)
        {
            if (_dense[raw] is not null)
            {
                _dense[raw] = null;
                removed = true;
            }
        }
        else if (_sparse is not null)
        {
            removed = _sparse.Remove(raw);
        }
        if (removed)
        {
            _count--;
            Withdrawals++;
        }
        _axiomClosureCache.Clear();
    }

    /// <summary>
    /// Computes the height a new constant should carry, given the constants its type and
    /// value reference.
    /// </summary>
    public uint HeightOf(ExprArena a, params ExprId[] roots)
    {
        uint max = 0;
        foreach (ExprId root in roots)
        {
            foreach (NameId n in ReferencedConstants(a, root))
            {
                ConstantInfo? c = Find(n);
                if (c is not null && c.Height > max) max = c.Height;
            }
        }
        return max + 1;
    }

    /// <summary>Every constant named directly inside a term.</summary>
    public static IEnumerable<NameId> ReferencedConstants(ExprArena a, ExprId root)
    {
        ArgumentNullException.ThrowIfNull(a);
        var seen = new HashSet<uint>();
        var stack = new Stack<ExprId>();
        var found = new List<NameId>();

        stack.Push(root);
        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value)) continue;

            switch (a.Kind(e))
            {
                case ExprKind.Const:
                    found.Add(a.ConstName(e));
                    break;
                case ExprKind.App:
                    stack.Push(a.AppFn(e));
                    stack.Push(a.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    stack.Push(a.BindingDomain(e));
                    stack.Push(a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    stack.Push(a.LetType(e));
                    stack.Push(a.LetValue(e));
                    stack.Push(a.LetBody(e));
                    break;
                case ExprKind.Proj:
                    stack.Push(a.ProjExpr(e));
                    break;
            }
        }

        return found;
    }

    /// <summary>
    /// The axioms and quotient constants a constant transitively depends on.
    /// </summary>
    /// <remarks>
    /// A first-class kernel feature, not a reporting tool. "Does this proof use
    /// Classical.choice?" and, far more urgently, "does this proof use sorryAx?" are questions
    /// a checker that cannot answer them has no business being trusted with.
    /// </remarks>
    public NameId[] AxiomClosure(ExprArena a, NameId root)
    {
        ArgumentNullException.ThrowIfNull(a);
        if (_axiomClosureCache.TryGetValue(root.Value, out NameId[]? cached))
            return cached;

        var visited = new HashSet<int>();
        var axioms = new SortedSet<int>();
        var stack = new Stack<NameId>();
        stack.Push(root);
        // Only the union of the names matters, so one walk over all the terms reached
        // visits each shared subterm once, however many constants mention it.
        var seenTerms = new HashSet<uint>();
        var terms = new Stack<ExprId>();

        // A walk that reaches a constant which has not been admitted has not established the
        // closure — it has only established a lower bound on it. Such a result is still
        // returned, because reporting the axioms found so far is better than reporting none,
        // but it must not be cached: a later declaration could complete it.
        bool complete = true;

        while (stack.Count > 0)
        {
            NameId n = stack.Pop();
            if (!visited.Add(n.Value)) continue;

            // A dependency's closure is complete reachability from that dependency, so folding
            // it in and not descending is exactly equivalent to walking it again. Without this,
            // every declaration re-walks its whole transitive graph and the pass is quadratic
            // in the size of the library: 3,268 declarations hid it, 57,977 did not.
            if (n.Value != root.Value && _axiomClosureCache.TryGetValue(n.Value, out NameId[]? sub))
            {
                foreach (NameId ax in sub) axioms.Add(ax.Value);
                continue;
            }

            ConstantInfo? c = Find(n);
            if (c is null) { complete = false; continue; }

            if (c.IsAxiomatic)
                axioms.Add(n.Value);

            // An axiom's *type* is traversed too, and stopping at the axiom is wrong.
            // Assuming `imp : A -> B` assumes A and B as well, so a closure that reported
            // only `imp` would understate what the proof rests on — which is the one thing
            // this feature exists to get right.
            PushReferencedConstants(a, c.Type, seenTerms, terms, stack);
            if (c.Value is { } v)
                PushReferencedConstants(a, v, seenTerms, terms, stack);
        }

        var result = new NameId[axioms.Count];
        int i = 0;
        foreach (int v in axioms) result[i++] = new NameId(v);

        if (complete) _axiomClosureCache[root.Value] = result;
        return result;
    }

    // What ReferencedConstants finds, pushed straight onto the walk over constants. A
    // subterm already in seenTerms was walked for an earlier term of the same closure.
    private static void PushReferencedConstants(
        ExprArena a, ExprId root, HashSet<uint> seenTerms, Stack<ExprId> terms, Stack<NameId> names)
    {
        terms.Push(root);
        while (terms.Count > 0)
        {
            ExprId e = terms.Pop();
            if (!seenTerms.Add(e.Value)) continue;

            switch (a.Kind(e))
            {
                case ExprKind.Const:
                    names.Push(a.ConstName(e));
                    break;
                case ExprKind.App:
                    terms.Push(a.AppFn(e));
                    terms.Push(a.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    terms.Push(a.BindingDomain(e));
                    terms.Push(a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    terms.Push(a.LetType(e));
                    terms.Push(a.LetValue(e));
                    terms.Push(a.LetBody(e));
                    break;
                case ExprKind.Proj:
                    terms.Push(a.ProjExpr(e));
                    break;
            }
        }
    }
}
