// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis;

public enum ConstantKind : byte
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
public enum ReducibilityKind : byte
{
    /// <summary>Unfolded last.</summary>
    Opaque = 0,

    /// <summary>Unfolded first.</summary>
    Abbrev = 1,

    /// <summary>Unfolded by height, the greater first.</summary>
    Regular = 2,
}

#if DIESIS_V5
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
}
#endif

/// <summary>A constant admitted to the environment.</summary>
public sealed class ConstantInfo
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

#if DIESIS_V5
    // What the value projects, null until someone asks. It is a function of the
    // value alone and never changes, so threads that work it out at the same
    // time store equal objects. All its fields are written before it is stored.
    internal ProjectionCode? Projection;
#endif

    public bool IsDeltaCandidate
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Value.HasValue && Kind is ConstantKind.Definition or ConstantKind.Theorem;
    }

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
/// admission. One checker adds to an environment and withdraws from it, and only while no
/// other thread reads it; two checkers made over one environment are not kept apart, and
/// what one withdraws the other may already have used.
/// </remarks>
public sealed class Env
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

    /// <summary>
    /// Forbids admitting or withdrawing a constant until <see cref="Thaw"/>, so that several
    /// threads can read the environment at once: it is then read by all and written by none.
    /// </summary>
    public void Freeze()
    {
        if (_frozen) return;
        _frozen = true;
        Freezes++;
    }

    /// <summary>
    /// How many times the environment has been frozen. A checker forked for other threads is
    /// of one freeze, and is of no use once the environment was thawed: it may have changed.
    /// </summary>
    public long Freezes { get; private set; }

    /// <summary>Allows changes again. The caller must have stopped every other reader.</summary>
    public void Thaw() => _frozen = false;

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
        if (_sparse is null && names > _dense.Length && names <= 1 << 29)
            Array.Resize(ref _dense, names);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool Contains(NameId name) => Find(name) is not null;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ConstantInfo? Find(NameId name)
    {
        uint id = (uint)name.Value;
        ConstantInfo?[] dense = _dense;
        if (id < (uint)dense.Length) return dense[id];
#if DIESIS_V5
        return FindSparse(name);
    }

    // Out of line, so callers that inline Find carry neither the dictionary
    // call nor the address-taken out local it needs, zeroed in their prolog.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ConstantInfo? FindSparse(NameId name)
    {
#endif
        return _sparse is not null && _sparse.TryGetValue(name.Value, out ConstantInfo? c) ? c : null;
    }

    public ConstantInfo Get(NameId name)
        => Find(name) ?? throw new InvalidOperationException($"Unknown constant #{name.Value}.");

    public IEnumerable<ConstantInfo> Constants
    {
        get
        {
            ConstantInfo?[] dense = _dense;
            for (int i = 0; i < dense.Length; i++)
                if (dense[i] is { } c) yield return c;
            if (_sparse is not null)
                foreach (ConstantInfo c in _sparse.Values) yield return c;
        }
    }

    /// <summary>
    /// Admits a constant. The type checker calls this only after checking; nothing else
    /// should call it at all.
    /// </summary>
    public void Add(ConstantInfo info)
    {
#if DIESIS_V5
        // A new constant with a place in the array, and nothing to refuse.
        ConstantInfo?[] dense = _dense;
        if (info is not null && !_frozen && info.Order < 0)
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
#endif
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
            if (raw < _dense.Length)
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
#if DIESIS_V5
        // Only the union of the names matters, so one walk over all the terms reached
        // visits each shared subterm once, however many constants mention it.
        var seenTerms = new HashSet<uint>();
        var terms = new Stack<ExprId>();
#endif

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
#if DIESIS_V5
            PushReferencedConstants(a, c.Type, seenTerms, terms, stack);
            if (c.Value is { } v)
                PushReferencedConstants(a, v, seenTerms, terms, stack);
#else
            foreach (NameId dep in ReferencedConstants(a, c.Type)) stack.Push(dep);
            if (c.Value is { } v)
                foreach (NameId dep in ReferencedConstants(a, v)) stack.Push(dep);
#endif
        }

        var result = new NameId[axioms.Count];
        int i = 0;
        foreach (int v in axioms) result[i++] = new NameId(v);

        if (complete) _axiomClosureCache[root.Value] = result;
        return result;
    }

#if DIESIS_V5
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
#endif
}
