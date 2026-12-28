// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
#if DIESIS_V5
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
#endif

namespace Diesis;

public enum LiteralKind : byte
{
    Nat = 0,
    Str = 1,
}

/// <summary>
/// A literal, held in a side table because <see cref="BigInteger"/> and <see cref="string"/>
/// are managed references and may never appear inside a <see cref="Node"/>.
/// </summary>
/// <remarks>
/// The hybrid representation is deliberate: nearly every Nat literal in real proofs fits in
/// a machine word, so the <see cref="BigInteger"/> path stays out of the hot loop and out of
/// most runs entirely.
/// </remarks>
public readonly struct LiteralValue
{
    public LiteralKind Kind { get; }

    public bool IsBig { get; }

    public ulong Small { get; }

    public BigInteger Big { get; }

    public string? Str { get; }

    // The runtime's keyed hash of the text, or zero. A text can be megabytes long, and each table that looks for it
    // needs the hash, so it is taken once. It lies where the struct had unused bytes.
    internal int TextHash { get; }

    private LiteralValue(LiteralKind kind, bool isBig, ulong small, BigInteger big, string? str)
    {
        if (str is not null) TextHash = string.GetHashCode(str);
        Kind = kind;
        IsBig = isBig;
        Small = small;
        Big = big;
        Str = str;
    }

    public static LiteralValue Nat(ulong v) => new(LiteralKind.Nat, false, v, default, null);

    public static LiteralValue Nat(BigInteger v)
    {
        if (v.Sign < 0) throw new ArgumentOutOfRangeException(nameof(v), "Nat literals are non-negative.");
        return v <= ulong.MaxValue
            ? new LiteralValue(LiteralKind.Nat, false, (ulong)v, default, null)
            : new LiteralValue(LiteralKind.Nat, true, 0, v, null);
    }

    public static LiteralValue OfString(string s)
    {
        ArgumentNullException.ThrowIfNull(s);
        return new LiteralValue(LiteralKind.Str, false, 0, default, s);
    }

    public BigInteger AsBigInteger() => IsBig ? Big : Small;
}

/// <summary>
/// Deterministic accounting for the arena's retained backing storage.
/// </summary>
/// <remarks>
/// Array bytes are exact. Dictionary fields use a stable entry-and-bucket estimate because the
/// runtime does not expose a generic dictionary's private entry layout; the estimate is reported
/// separately from the exact node, side-array, and intern-slot counts so it is never mistaken for
/// a process working-set measurement.
/// </remarks>
public readonly record struct ArenaRetention(
    long NodeBlockBytes,
    long MaxFVarBlockBytes,
    long InternSlotBytes,
    long NodeBlockDirectoryBytes,
    long MaxFVarBlockDirectoryBytes,
    long BinderNameDictionaryBytes,
    long LevelSideTableBytes,
    long LiteralSideTableBytes,
    long RollbackMetadataBytes,
    long SpareBlockBytes)
{
    /// <summary>Sum of the exact array bytes and deterministic dictionary estimates.</summary>
    public long TrackedBytes => checked(
        NodeBlockBytes
        + MaxFVarBlockBytes
        + InternSlotBytes
        + NodeBlockDirectoryBytes
        + MaxFVarBlockDirectoryBytes
        + BinderNameDictionaryBytes
        + LevelSideTableBytes
        + LiteralSideTableBytes
        + RollbackMetadataBytes
        + SpareBlockBytes);
}

/// <summary>
/// Raised when the term arena cannot hold another distinct term or universe list, or a table of
/// names or numbers another entry, because a structure has reached a bound of the runtime.
/// </summary>
/// <remarks>
/// A <see cref="BudgetExceededException"/>, so a declaration that meets it is declined, never
/// rejected: running out of room says nothing about whether the declaration is valid. It is
/// raised before anything is added, so the arena is left as it was.
/// </remarks>
public sealed class ArenaCapacityException(string message, long currentBytes, long limitBytes)
    : BudgetExceededException(message)
{
    /// <summary>The bytes of the structure that is full.</summary>
    public long CurrentBytes { get; } = currentBytes;

    /// <summary>The bytes that structure has at the runtime's bound.</summary>
    public long LimitBytes { get; } = limitBytes;
}

/// <summary>
/// Hash-consed term storage: a chunked arena of 24-byte pointer-free nodes addressed by
/// <see cref="ExprId"/>.
/// </summary>
/// <remarks>
/// <para>
/// Blocks let the arena grow without copying and without requiring a single large array.
/// After a successful bulk read the complete blocks can move to a single read-only array
/// to save a directory lookup on every access. Growth still uses ordinary blocks.
/// </para>
/// <para>
/// Hash-consing makes physical equality — an integer compare — a complete test for
/// structural alpha-equality. The intern key deliberately excludes binder names: they are
/// pretty-printing hints, and including them would both destroy sharing between
/// <c>fun x =&gt; x</c> and <c>fun y =&gt; y</c> and reproduce the class of leak behind the
/// historical trepplein/leanchecker divergence over anonymous binder names.
/// </para>
/// <para>
/// Nodes are built bottom-up, so flags and loose-bvar ranges are computed in O(1) at
/// construction from children that already carry theirs. No traversal is ever required.
/// </para>
/// </remarks>
public sealed class ExprArena
{
    private readonly int _blockShift;
    private readonly int _blockSize;
    private readonly uint _blockMask;
#if DIESIS_V5
    // The block shift for which the reader writes terms without a call.
    internal const int BulkBlockShift = 18 + TermNodes.BlockShift;
#endif

    // Whole blocks only. Entries below _loaded.Length are always live, even in forks.
    // Their node directory slots are null, but their side tables keep the same numbering.
    private TermUnit[] _loaded = [];
    // Below this number a whole term lies in _loaded. A number that no term begins at can be less than
    // _loaded.Length and still have its last words behind the array.
    private uint _loadedEnd;
    internal ref readonly TermUnit[] LoadedNodes => ref _loaded;

    private void SetLoaded(TermUnit[] terms)
    {
        _loaded = terms;
        _loadedEnd = (uint)Math.Max(0, terms.Length - TermNodes.Spill);
    }

    private TermUnit[][] _blocks;

    // One array per node block, holding each node's largest free variable plus one, or null
    // while every node in the block has none. Terms read from an export never contain a free
    // variable, so the blocks they fill never get one: for Mathlib that is 107 million nodes,
    // whose zeroes took 428 MB until December 2026. Checking makes nodes with free variables,
    // and the block they land in gets its array then.
    private uint[]?[] _maxFVarBlocks;

    /// <summary>In <see cref="SupportMask"/>: a variable after the 31st may occur loose.</summary>
    public const uint SupportWideBit = 1u << 31;

    // Blocks a rollback released, kept for the nodes made next (see RollbackTo), and how many
    // may be kept.
    private readonly Stack<TermUnit[]> _spareNodes = new();
    private readonly Stack<uint[]> _spareMaxFVar = new();
    private int _spareAllowance;
    private int _count;
    private bool _bulkLoading;
    private uint _internOrigin;
    private int _bulkCurBlock = -1;
    private TermUnit[]? _bulkCurNodes;
#if DIESIS_V5
    // Pre-allocated contiguous storage for whole blocks during bulk load of a
    // seekable export. On EndBulkLoad, filled blocks transfer directly to _loaded
    // without allocating or copying a second buffer.
    private TermUnit[]? _bulkContiguous;
    private int _bulkContiguousBlocks;
    private bool _compacted;
#endif
    private readonly IResourceBudget? _resourceBudget;
    private int _resourceCheckCountdown;
    private const int ResourceCheckInterval = 4096;

    // Open-addressed intern table. Each slot holds a node offset and part of its hash (Pack).
    // The size is a power of two, at most _maxInternSlots. One slot always stays empty
    // (zero), which ends every probe.
    //
    // Deliberately not a Dictionary<NodeKey, ExprId>. The key is already stored in the arena,
    // so storing it again in the table doubles the cost of every node. Measured at 20M nodes:
    // a keyed dictionary cost ~1040 MB against 400 MB of actual node data, making the index
    // more expensive than the thing it indexes. The packed slot takes four bytes.
    private uint[] _internSlots;
    private int _internCount;
    private uint _internMask;
    private readonly int _maxInternSlots;

    // The scratch table: the intern entries of the terms made since the last mark, while one is
    // open. Same layout as the table above, and never holding a term that one holds. A term is
    // looked up in the main table first and here second, and a new one goes here; rolling back
    // to the mark empties this table, so that discarding a declaration's terms no longer means
    // finding and deleting each of their entries in the main table, one random access and a
    // backward shift each. That deletion was 12% of the samples on the first 100,000
    // declarations of Mathlib. Lean has nothing to delete: its terms are not hash-consed, and
    // reference counting frees the ones a declaration made. -1 when no mark is open.
    private uint[] _scratchSlots = new uint[MinInternSlots];
    private int _scratchCount;
    private uint _scratchMask = MinInternSlots - 1;
    private int _scratchFrom = -1;

    // The scratch slots in use, so that emptying the table touches only those.
    private List<uint> _scratchUsed = [];

    // The let binders that have a name, in the order of their ids, which is the order in which
    // they are made: a rollback removes the last ones, and a name is found by halving. A lambda
    // or forall keeps its name in the node's third operand, which those two kinds do not
    // otherwise use and which is not part of their identity.
    private readonly List<LetName> _letNames = [];

    internal readonly record struct LetName(uint Term, NameId Name);

    private readonly LevelArena _levels;

    // Forking, for checking on several threads (see Fork). -1 in an arena that is not a fork;
    // in a fork, the first id of its own: every id below names a term of the arena it was
    // forked from, in node blocks and a main intern table that the fork shares and never
    // writes.
    private readonly int _forkBase = -1;

#if DIESIS_V5
    // In a fork, the arena it was forked from, and that arena's terms and rollbacks then.
    private readonly ExprArena? _forkOf;
    private readonly int _forkOfCount, _forkOfEpoch;

    /// <summary>
    /// For two forks of one arena, a bound below which every id names the same term in both:
    /// one that arena had made when the earlier fork was taken, and has not discarded since.
    /// Zero when the two are not forks of one arena. The arena is frozen, so any thread may ask.
    /// </summary>
    internal int SharedWithEarlierFork(ExprArena earlier)
        => _forkOf is { } source && ReferenceEquals(source, earlier._forkOf)
            ? Math.Min(earlier._forkOfCount, source.LiveBelow(earlier._forkOfEpoch))
            : 0;
#endif

    // Set while forks of this arena exist: nothing may then be added to it or taken from it.
    private bool _frozen;

    // A fork that keeps what is made between two marks (see Branch), and an arena that has some.
    private bool _isBranch, _hasBranches;

    // In a fork, the let binder names of the arena it was forked from: read, never written.
    private readonly List<LetName>? _baseLetNames;

    // Side tables. None of this may ever move into Node.
    // The universes of every list, end to end, and for each list where it starts (the low half)
    // and how many it has (the high half). Plain arrays rather than lists: a universe list is
    // read at every use of a polymorphic constant.
    private LevelId[] _levelPool = [];
    private int _levelPoolUsed;
    private ulong[] _levelLists = [];
    private int _levelListsUsed;
    private ulong[] _levelListSlots = NoLevelListSlots;
    private readonly List<LiteralValue> _literals = new();
    private readonly Dictionary<LiteralKey, uint> _literalIntern = new();

    /// <summary>
    /// For a fork: the side tables of the arena it was forked from, which hold every universe
    /// list and literal the fork started with. They are read here and never written; the
    /// fork's own tables hold only what it has made since. Null otherwise.
    /// </summary>
    private readonly LevelId[]? _baseLevelPool;
    private readonly ulong[]? _baseLevelLists;
    private readonly ulong[]? _baseLevelListSlots;
    private readonly List<LiteralValue>? _baseLiterals;
    private readonly Dictionary<LiteralKey, uint>? _baseLiteralIntern;

    /// <summary>
    /// For a fork: how many literals, universe lists and pooled universes it started with.
    /// An index below these is into the shared tables and any other into the fork's own,
    /// counted from here. Zero otherwise, so that every index is into this arena's own.
    /// </summary>
    private readonly int _forkLiterals, _forkLevelLists, _forkLevelPool;

    private int LiteralCount => _forkLiterals + _literals.Count;

    private int LevelListCount => _forkLevelLists + _levelListsUsed;

    private int LevelPoolCount => _forkLevelPool + _levelPoolUsed;

    /// <summary>The universes of the list with the given index.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ReadOnlySpan<LevelId> LevelList(int index)
    {
        // The pools are append-only, so a slice is stable.
        if ((uint)index < (uint)_lowLevelListCount)
        {
            ulong range = _lowLevelLists[index];
            return new ReadOnlySpan<LevelId>(_lowLevelPool, (int)(uint)range, (int)(range >> 32));
        }

        return OwnLevelListOfFork(index);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ReadOnlySpan<LevelId> OwnLevelListOfFork(int index)
    {
        // Only a fork has lists above the low ones. Anything else names no list of this arena.
        int own = index - _forkLevelLists;
        if (_baseLevelLists is null || (uint)own >= (uint)_levelListsUsed)
            throw new ArgumentOutOfRangeException(nameof(index), index, "The universe list is not in this arena.");
        ulong range = _levelLists[own];
        return new ReadOnlySpan<LevelId>(_levelPool, (int)(uint)range, (int)(range >> 32));
    }

    // The lists that an index reaches directly: for a fork the ones it started with, which are
    // most of those it reads and never change, and for any other arena its own.
    private LevelId[] _lowLevelPool = [];
    private ulong[] _lowLevelLists = [];
    private int _lowLevelListCount;

    // Called wherever the lists of an arena or the arrays that hold them have changed.
    private void SyncLowLevelLists()
    {
        if (_baseLevelLists is not null) return;
        _lowLevelPool = _levelPool;
        _lowLevelLists = _levelLists;
        _lowLevelListCount = _levelListsUsed;
    }

    internal const int NodeBytes = 24;
    private const int UIntBytes = 4;
    private const int IntBytes = 4;
    private const int DictionaryBucketBytes = 4;
    private const int LiteralEntryBytes = 72;

    private readonly record struct LiteralKey(LiteralKind Kind, bool IsBig, ulong Small, BigInteger Big, string? Str, int TextHash)
    {
        internal LiteralKey(in LiteralValue v) : this(v.Kind, v.IsBig, v.Small, v.Big, v.Str, v.TextHash) { }

        public override int GetHashCode() => Str is null ? HashCode.Combine(Small, Big) : TextHash;
    }

    /// <param name="expectedNodes">
    /// Sizes the intern table up front. Growing it rehashes every entry and allocates on the
    /// large object heap, so a caller that knows the scale — the export reader does, from the
    /// file size — should say so rather than pay for a dozen doublings.
    /// </param>
    public ExprArena(
        LevelArena levels,
        int blockShift = 16,
        int expectedNodes = 0,
        IResourceBudget? resourceBudget = null)
        : this(levels, blockShift, expectedNodes, resourceBudget, MaxInternSlots)
    {
    }

    /// <param name="maxInternSlots">
    /// The largest the intern table may grow. Every arena outside the tests uses
    /// <see cref="MaxInternSlots"/>, the runtime's bound. Tests pass a small power of two so that
    /// they can fill the table and reach the path a full table takes without allocating a
    /// billion slots.
    /// </param>
    internal ExprArena(
        LevelArena levels,
        int blockShift,
        int expectedNodes,
        IResourceBudget? resourceBudget,
        int maxInternSlots)
    {
        ArgumentNullException.ThrowIfNull(levels);
        if (blockShift is < 8 or > 24)
            throw new ArgumentOutOfRangeException(nameof(blockShift), blockShift, "Block shift must be in 8..24.");
        ArgumentOutOfRangeException.ThrowIfNegative(expectedNodes);
        if (maxInternSlots < MinInternSlots || maxInternSlots > MaxInternSlots || !BitOperations.IsPow2(maxInternSlots))
            throw new ArgumentOutOfRangeException(nameof(maxInternSlots), maxInternSlots,
                $"The intern table's largest size must be a power of two in {MinInternSlots}..{MaxInternSlots}.");

        _levels = levels;
        _maxInternSlots = maxInternSlots;
        _resourceBudget = resourceBudget;
        _blockShift = blockShift + TermNodes.BlockShift;
        _blockSize = 1 << _blockShift;
        _blockMask = (uint)(_blockSize - 1);
        MostBlocks = LastNumber >> _blockShift;
        _blocks = new TermUnit[4][];
        _maxFVarBlocks = new uint[_blocks.Length][];

        // Round up to a power of two with headroom for the 70% load factor, and then again for
        // the scratch a check produces on top of what was loaded. Growing rehashes every entry
        // and allocates on the large object heap; a profiler put GrowIntern at 9.5% of real work,
        // which is what paying for a dozen doublings during the run looks like. Two extra
        // doublings up front cost tens of megabytes once.
        int slots = MinInternSlots;
        long wanted = (long)(expectedNodes / 0.7) * 4 + 1;
        while (slots < wanted && slots < _maxInternSlots) slots <<= 1;
        _internSlots = LargePages.Allocate<uint>(slots);
        _internMask = (uint)slots - 1;

        // Index 0 of the level-list table is the empty list, so a monomorphic constant
        // needs no allocation at all.
        AppendLevelList([]);
    }

    private ExprArena(ExprArena parent, LevelArena levels)
    {
        _levels = levels;
        SetLoaded(parent._loaded);
        _maxInternSlots = parent._maxInternSlots;
        _blockShift = parent._blockShift;
        _blockSize = parent._blockSize;
        _blockMask = parent._blockMask;
        MostBlocks = parent.MostBlocks;

        // The fork's own terms start at a block boundary, so that no block is written by two
        // arenas: the ids between the parent's last term and the boundary are never issued.
        int baseBlocks = BlocksFor(parent._count);
        _forkBase = TermNodes.From((long)baseBlocks << _blockShift);
        _blocks = new TermUnit[Math.Max(parent._blocks.Length, baseBlocks + 1)][];
        _maxFVarBlocks = new uint[_blocks.Length][];
        Array.Copy(parent._blocks, _blocks, baseBlocks);
        Array.Copy(parent._maxFVarBlocks, _maxFVarBlocks, baseBlocks);
        _count = _forkBase;

        _internSlots = parent._internSlots;
        _internMask = parent._internMask;
        _internCount = parent._internCount;
        _internOrigin = parent._internOrigin;
#if DIESIS_V5
        _firstConstants = parent._firstConstants;
        _firstConstantsKnown = parent._firstConstantsKnown;
        _projections = parent._projections;
        _projectionCount = parent._projectionCount;
        _shapeNumbers = parent._shapeNumbers;
        _wideNames = parent._wideNames;
        _forkOf = parent;
        _forkOfCount = parent._count;
        _forkOfEpoch = parent.Epoch;
#endif
        _scratchFrom = _forkBase;

        _baseLetNames = parent._letNames;
        _baseLevelPool = parent._levelPool;
        _baseLevelLists = parent._levelLists;
        _baseLevelListSlots = parent._levelListSlots;
        _baseLiterals = parent._literals;
        _baseLiteralIntern = parent._literalIntern;
        _forkLiterals = parent._literals.Count;
        _forkLevelLists = parent._levelListsUsed;
        _lowLevelPool = _baseLevelPool;
        _lowLevelLists = _baseLevelLists;
        _lowLevelListCount = _forkLevelLists;
        _forkLevelPool = parent._levelPoolUsed;
    }

    /// <summary>
    /// Forbids every change to this arena until <see cref="Thaw"/>: no term, literal or universe
    /// list can be added, no mark taken and nothing rolled back. Looking up a term that exists
    /// still works. Forks are made of a frozen arena.
    /// </summary>
    /// <remarks>
    /// Throws as <see cref="Mark"/> does when the main table has no room for the terms kept
    /// since the last mark; the arena is then not frozen.
    /// </remarks>
    public void Freeze()
    {
        if (_forkBase >= 0)
            throw new InvalidOperationException("A forked arena cannot be frozen and forked again.");
        if (_bulkLoading)
            throw new InvalidOperationException("Cannot freeze an arena while bulk loading is active.");
        // Terms made since the last mark and kept (an inductive type's) are still in the
        // scratch table, which a fork does not have: they go into the main table first, as
        // they would at the next mark.
        if (_scratchFrom >= 0 && _scratchCount > 0) SealScratch();
        _frozen = true;
        _levels.Freeze();
    }

    /// <summary>Allows changes again. The caller must have stopped using every fork.</summary>
    public void Thaw()
    {
        if (_forkBase >= 0)
            throw new InvalidOperationException("A fork is frozen only when it is given up, and stays so.");
        if (_hasBranches)
            throw new InvalidOperationException("The arena has branches that read it, and stays frozen.");
        _frozen = false;
        _levels.Thaw();
    }

    /// <summary>Whether <see cref="Freeze"/> is in force.</summary>
    public bool IsFrozen => _frozen;

    /// <summary>Whether this arena was made by <see cref="Fork"/>.</summary>
    public bool IsFork => _forkBase >= 0;

    /// <summary>
    /// An arena for one more checking thread: it holds every term of this arena under the same
    /// id, and the terms made in it are its own.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The fork shares this arena's node blocks and its main intern table and never writes
    /// either: its own terms start at the next block boundary and are interned in its own
    /// scratch table, exactly as the terms a declaration makes after a mark are. So a term
    /// equal to one of this arena's is found in the shared table and has this arena's id, and
    /// any other term is the fork's alone. The side tables (universe lists, literals) are
    /// shared in the same way: read and never written, with tables of the fork's own for what
    /// it adds, numbered on from this arena's counts. Nothing that grows with the arena is
    /// copied, so a fork of a large arena costs what a fork of a small one does.
    /// <paramref name="levels"/> must be a fork or a copy of this arena's levels
    /// (<see cref="LevelArena.Fork"/>, <see cref="LevelArena.Clone"/>) that no other thread
    /// uses.
    /// </para>
    /// <para>
    /// What makes sharing safe is that this arena is frozen (<see cref="Freeze"/>) for as long
    /// as a fork is in use: the shared arrays are then read by every thread and written by
    /// none. A fork starts a thread's work after the freeze, so the thread sees every shared
    /// write. A fork can take a mark and roll back to it, and nothing else: it cannot keep
    /// the terms made since a mark, because they would have to enter the shared table.
    /// </para>
    /// </remarks>
    /// <param name="levels">The fork's levels.</param>
    /// <param name="spent">
    /// A fork the same thread has finished with, or null. The new fork takes the memory of one
    /// of its node blocks, so that a thread which forks again and again (once for every round
    /// of checks) does not allocate a block each time. Nothing else passes from one to the
    /// other: a block is written before it is read. The spent fork can make no term afterwards.
    /// </param>
    public ExprArena Fork(LevelArena levels, ExprArena? spent = null)
    {
        ArgumentNullException.ThrowIfNull(levels);
        if (!_frozen)
            throw new InvalidOperationException("Only a frozen arena can be forked.");
        if (!levels.IsCompatibleForkOf(_levels))
            throw new ArgumentException("A fork needs its own copy of this arena's levels.", nameof(levels));
        if (spent is not null && (spent._forkBase < 0 || spent._blockSize != _blockSize || spent._frozen))
            throw new ArgumentException(
                "Only a fork that is still in use by its thread, with blocks of this arena's size, can be given up.",
                nameof(spent));

        var fork = new ExprArena(this, levels);
        if (spent is not null) fork.TakeBlockOf(spent);
        return fork;
    }

    /// <summary>
    /// A fork for a checker that admits declarations on top of this arena's
    /// (<see cref="TypeChecker.Branch"/>). The arena stays frozen from now on.
    /// </summary>
    /// <remarks>
    /// A checker that admits takes a mark for each declaration, and what was made before it
    /// stays: the terms of the declarations to come, and the types of the recursors that were
    /// derived. A fork has no main table to move them into, so they stay in its own table, and a
    /// rollback to the mark takes the later entries out one by one, as after
    /// <see cref="MarkForARollback"/>. All of them count as scratch, for which the kernel keeps less.
    /// </remarks>
    internal ExprArena Branch(LevelArena levels)
    {
        ExprArena branch = Fork(levels);
        branch._isBranch = true;
        branch._branchOf = this;
        if (_blocksOfBranches.TryTake(out TermUnit[]? block)) branch._spareNodes.Push(block);
        _hasBranches = true;
        return branch;
    }

    // The arena a branch was made of, until the branch ends.
    private ExprArena? _branchOf;

    // The first block of terms of each branch that ended, for the next one. As with a block that
    // passes between forks (TakeBlockOf), whatever is in it is written before it is read, and
    // the table in which a branch looks up its terms is always its own and new.
    private readonly System.Collections.Concurrent.ConcurrentBag<TermUnit[]> _blocksOfBranches = [];

    /// <summary>Ends the use of a branch, whose terms are gone with it, and keeps its first block for the next.</summary>
    internal void EndBranch()
    {
        if (_branchOf is not { } below) return;
        _branchOf = null;
        _frozen = true;
        int first = _forkBase >> _blockShift;
        if (first >= _blocks.Length || _blocks[first] is not { } block) return;
        _blocks[first] = null!;
        below._blocksOfBranches.Add(block);
    }

    /// <summary>
    /// Takes the blocks a fork that is finished with holds in reserve, or failing that the first
    /// block it wrote and that block's array of free-variable bounds, as this arena's blocks in
    /// reserve; and ends the other fork's use.
    /// </summary>
    /// <remarks>
    /// A block in reserve holds whatever was last written to it, as it does after any
    /// rollback: a node is written before it can be read, and the array of bounds is cleared
    /// below the first node that needs it. Each block is taken out of the other fork, which
    /// keeps no reference to it and is frozen for good, so no block is ever written by two
    /// arenas.
    /// </remarks>
    private void TakeBlockOf(ExprArena spent)
    {
        while (spent._spareNodes.TryPop(out TermUnit[]? nodes)) _spareNodes.Push(nodes);
        while (spent._spareMaxFVar.TryPop(out uint[]? bounds)) _spareMaxFVar.Push(bounds);
        _spareAllowance = spent._spareAllowance;
        spent._spareAllowance = 0;

        // A fork that ended in the middle of a declaration has its block still in place.
        for (int b = spent._forkBase >> _blockShift; _spareNodes.Count == 0 && b < spent._blocks.Length; b++)
        {
            if (spent._blocks[b] is { } nodes) _spareNodes.Push(nodes);
            if (_spareMaxFVar.Count == 0 && spent._maxFVarBlocks[b] is { } bounds) _spareMaxFVar.Push(bounds);
            spent._blocks[b] = null!;
            spent._maxFVarBlocks[b] = null;
        }

        // Whatever the other fork had made went with its block: it holds no term of its own
        // any more, and makes none. Clear its scratch table in place and take the empty backing
        // array when it is not oversized, avoiding per-round LOH/Gen2 table reallocations.
        spent.EmptyScratch(release: false);
        if (spent._scratchSlots.Length >= MinInternSlots && spent._scratchSlots.Length <= 1 << 20)
        {
            _scratchSlots = spent._scratchSlots;
            _scratchMask = spent._scratchMask;
            _scratchUsed = spent._scratchUsed;
        }
        spent._scratchSlots = [];
        spent._scratchMask = 0;
        spent._scratchUsed = [];
        spent._count = spent._forkBase;
        spent._scratchFrom = spent._forkBase;
        spent._frozen = true;
    }

    /// <summary>Adds the work counters of a fork to this arena's, for a report of the whole run.</summary>
    public void AddCounters(ExprArena fork)
    {
        ArgumentNullException.ThrowIfNull(fork);
        ProbeCalls += fork.ProbeCalls;
        ProbeSteps += fork.ProbeSteps;
        InternLevelListCalls += fork.InternLevelListCalls;
        BlocksAllocated += fork.BlocksAllocated;
        BlocksReused += fork.BlocksReused;
        InternResizes += fork.InternResizes;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void RequireWritable()
    {
        if (_frozen) ThrowFrozen();
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowFrozen()
        => throw new InvalidOperationException(
            "The term arena is frozen while other threads read it; nothing can be added or removed.");

    private void RequireOwnMainTable()
    {
        if (_forkBase >= 0)
            throw new InvalidOperationException(
                "A forked arena cannot change the main intern table: it belongs to the arena it was forked from.");
    }

    /// <summary>How many terms there are.</summary>
    public int Count => _count / TermNodes.Step;

    /// <summary>The number that the next term gets: more than that of any term.</summary>
    internal int End => _count;

    /// <summary>How many loaded terms lie in one array.</summary>
    internal int LoadedCount => _loaded.Length / TermNodes.Step;

    /// <summary>How many terms come before one in its arena. The value of an <see cref="ExprId"/> can have gaps, this has none.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int IndexOf(ExprId term) => (int)TermNodes.Before(term.Value);

    /// <summary>The term that has so many before it.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static ExprId TermAt(int index) => TermNodes.Nth((uint)index);

    /// <summary>How many times a non-empty universe list was offered to the interner.</summary>
    public long InternLevelListCalls { get; private set; }

    /// <summary>How many node blocks were allocated. Each is <c>_blockSize</c> nodes wide.</summary>
    public long BlocksAllocated { get; private set; }

    /// <summary>How many released node/free-variable block pairs were served from the spare pair.</summary>
    public long BlocksReused { get; private set; }

    /// <summary>How many intern-table allocations or resizes have occurred.</summary>
    public long InternResizes { get; private set; }

    /// <summary>
    /// Hash-cons table consultations, and the linear-probe steps they took.
    /// </summary>
    /// <remarks>
    /// Steps per call is the number that matters. Every step past the first dereferences a node
    /// through a chunked-array indirection at an effectively random address, so a table that has
    /// developed long clusters costs cache misses on the hottest path in the kernel.
    /// </remarks>
    public long ProbeCalls { get; private set; }

    /// <inheritdoc cref="ProbeCalls"/>
    public long ProbeSteps { get; private set; }

    // A memo for Lift and single-variable instantiation was built here and removed. It cut
    // Subst.Traverse calls by 72% at a 62% hit rate and changed CPU time by nothing at all —
    // interleaved medians 132.7s against 131.3s. The traversals it replaced are on terms of two
    // or three arguments, and walking one of those costs about what a tuple-keyed dictionary
    // lookup costs. It is recorded in docs/performance.md rather than kept: it carried two
    // dictionaries and a rollback-invalidation obligation for no measured gain.

    public LevelArena Levels => _levels;

    /// <summary>Number of 24-byte node slots currently allocated across all blocks.</summary>
    public long AllocatedNodes
    {
        get => (long)ActiveBlockCount() * _blockSize / TermNodes.Step;
    }

    /// <summary>
    /// Reports the arena's retained backing arrays and stable dictionary estimates.
    /// </summary>
    public ArenaRetention RetainedBytes
    {
        get
        {
            int activeBlocks = ActiveBlockCount();
            int literalCapacity = _literalIntern.EnsureCapacity(0);

            long nodeBlockBytes = (long)activeBlocks * (_blockSize + TermNodes.Spill) * TermNodes.UnitBytes;
            long maxFVarBlockBytes = (long)ActiveMaxFVarBlockCount() * _blockSize * UIntBytes;
            long levelSideTableBytes = checked(
                ((long)_levelPool.Length
                    + 2L * _levelLists.Length + 2L * _levelListSlots.Length) * sizeof(int));
#if DIESIS_V5
            if (_bulkLevels is not null)
                levelSideTableBytes += (long)_bulkLevels.Length * Unsafe.SizeOf<BulkLevelEntry>();
            levelSideTableBytes += ((long)_firstConstants.Length + _projections.Length) * UIntBytes;
            levelSideTableBytes += (long)_shapeNumbers.Length * sizeof(ushort) + _wideNames.Bytes;
#endif
            long literalSideTableBytes = checked(
                (long)_literals.Capacity * Unsafe.SizeOf<LiteralValue>()
                + EstimateDictionaryBytes(literalCapacity, LiteralEntryBytes));

            return new ArenaRetention(
                nodeBlockBytes,
                maxFVarBlockBytes,
                (_internSlots.LongLength + _scratchSlots.LongLength + _scratchUsed.Capacity) * UIntBytes,
                (long)_blocks.Length * IntPtr.Size,
                (long)_maxFVarBlocks.Length * IntPtr.Size,
                (long)_letNames.Capacity * Unsafe.SizeOf<LetName>(),
                levelSideTableBytes,
                literalSideTableBytes,
                (long)_rollbackMarks.Capacity * IntBytes,
                (long)_spareNodes.Count * (_blockSize + TermNodes.Spill) * TermNodes.UnitBytes
                    + (long)_spareMaxFVar.Count * _blockSize * UIntBytes);
        }
    }

    /// <summary>
    /// Direct access to a node, by reference. Returning by reference is not a stylistic
    /// choice: a 24-byte struct copy in the hottest loop in the program is a real cost.
    /// </summary>
    public ref readonly Node this[ExprId id]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get
        {
            uint v = id.Value;
            if (v < _loadedEnd) return ref TermNodes.At(ref Table.First(in _loaded), (nint)v);
            if (v >= (uint)_count) ThrowNotInArena(v);
#if DIESIS_V5
            if (_bulkContiguous is { } contig && v + TermNodes.Spill < (uint)contig.Length) return ref TermNodes.At(contig, v);
#endif
            // A loaded block has no array here. So a number inside of the last loaded term, where no term begins,
            // ends in an exception and reads nothing. A test for a better message would be paid by every read.
            return ref TermNodes.At(_blocks[v >> _blockShift], v & _blockMask);
        }
    }

    // V5 lets the JIT read this body, see that it always throws and mark
    // every call no-return. The indexer's block path then keeps nothing
    // live across the call and its hundreds of inlined copies stop
    // forcing spills around the loaded fast path.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
#if !DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private static void ThrowNotInArena(uint id)
        => throw new ArgumentOutOfRangeException(nameof(id), id, "ExprId is not in this arena.");

    /// <summary>
    /// Refuses a number that is no term of this arena. Asked where a number comes from a caller. The parts of
    /// a term need no test: a term is only made of terms.
    /// </summary>
    internal void RequireTerm(ExprId id)
    {
        if (id.Value >= (uint)_count || !TermNodes.Begins(id.Value)) ThrowNotInArena(id.Value);
    }

    // ---- accessors -------------------------------------------------------

    public ExprKind Kind(ExprId e) => this[e].Tag;

    public BinderInfo Binder(ExprId e) => this[e].Binder;

    public ExprTraits Flags(ExprId e) => this[e].Flags & ExprTraits.PublicMask;

    /// <summary>One past the largest loose de Bruijn index; 0 when the term is closed.</summary>
    public uint LooseBVars(ExprId e) => this[e].LooseBVars;

    public bool IsClosed(ExprId e) => this[e].Loose == 0;

    public bool HasFVar(ExprId e) => (this[e].Flags & ExprTraits.HasFVar) != 0;

    public bool HasMVar(ExprId e) => (this[e].Flags & ExprTraits.HasMVar) != 0;

    public uint BVarIndex(ExprId e) => Field(e, ExprKind.BVar).A;

    public uint FVarId(ExprId e) => Field(e, ExprKind.FVar).A;

    public uint MVarId(ExprId e) => Field(e, ExprKind.MVar).A;

    public LevelId SortLevel(ExprId e) => new((int)Field(e, ExprKind.Sort).A);

    public NameId ConstName(ExprId e) => new((int)Field(e, ExprKind.Const).A);

    /// <summary>
    /// The interned identity of a constant's universe argument list.
    /// </summary>
    /// <remarks>
    /// Level lists are interned, so this is a single integer that stands for the whole list and
    /// can key a cache. Substituting universes into a polymorphic definition depends only on the
    /// constant and this, so the result is reusable across every unfold of the same instance.
    /// </remarks>
    public uint ConstLevelsId(ExprId e) => Field(e, ExprKind.Const).B;

    public ReadOnlySpan<LevelId> ConstLevels(ExprId e)
    {
        return LevelList((int)Field(e, ExprKind.Const).B);
    }

    public ExprId AppFn(ExprId e) => new(Field(e, ExprKind.App).A);

    public ExprId AppArg(ExprId e) => new(Field(e, ExprKind.App).B);

    /// <summary>The leftmost non-application of an application spine, or the term itself.</summary>
    internal ExprId AppHead(ExprId e)
    {
        ref readonly Node node = ref this[e];
        return node.Tag == ExprKind.App ? new ExprId(node.C) : e;
    }

    /// <summary>Binder type of a lambda or pi.</summary>
#if DIESIS_V5
    // The message is built in a helper the JIT knows never returns, which
    // leaves these two small enough to inline at every reducer site.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ExprId BindingDomain(ExprId e)
    {
        ref readonly Node n = ref this[e];
        if (n.Tag is not (ExprKind.Lam or ExprKind.ForallE)) ThrowNotBinder(n.Tag);
        return new ExprId(n.A);
    }

    /// <summary>Body of a lambda or pi, under the binder.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ExprId BindingBody(ExprId e)
    {
        ref readonly Node n = ref this[e];
        if (n.Tag is not (ExprKind.Lam or ExprKind.ForallE)) ThrowNotBinder(n.Tag);
        return new ExprId(n.B);
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotBinder(ExprKind tag)
        => throw new InvalidOperationException($"Expression of kind {tag} is not a binder.");
#else
    public ExprId BindingDomain(ExprId e)
    {
        ref readonly Node n = ref this[e];
        if (n.Tag is not (ExprKind.Lam or ExprKind.ForallE))
            throw new InvalidOperationException($"Expression of kind {n.Tag} is not a binder.");
        return new ExprId(n.A);
    }

    /// <summary>Body of a lambda or pi, under the binder.</summary>
    public ExprId BindingBody(ExprId e)
    {
        ref readonly Node n = ref this[e];
        if (n.Tag is not (ExprKind.Lam or ExprKind.ForallE))
            throw new InvalidOperationException($"Expression of kind {n.Tag} is not a binder.");
        return new ExprId(n.B);
    }
#endif

    public ExprId LetType(ExprId e) => new(Field(e, ExprKind.LetE).A);

    public ExprId LetValue(ExprId e) => new(Field(e, ExprKind.LetE).B);

    public ExprId LetBody(ExprId e) => new(Field(e, ExprKind.LetE).C);

    public NameId ProjStruct(ExprId e) => new((int)Field(e, ExprKind.Proj).A);

    public uint ProjIndex(ExprId e) => Field(e, ExprKind.Proj).B;

    public ExprId ProjExpr(ExprId e) => new(Field(e, ExprKind.Proj).C);

    public LiteralValue Literal(ExprId e)
    {
        int index = (int)Field(e, ExprKind.Lit).A;
        int own = index - _forkLiterals;
        return own < 0 ? _baseLiterals![index] : _literals[own];
    }

#if DIESIS_V5
    // The same in its place, for a reader that needs one word of it. Good until a literal is added.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref readonly LiteralValue LiteralInPlace(ExprId e)
    {
        int index = (int)Field(e, ExprKind.Lit).A;
        int own = index - _forkLiterals;
        return ref CollectionsMarshal.AsSpan(own < 0 ? _baseLiterals! : _literals)[own < 0 ? index : own];
    }

#endif
    /// <summary>
    /// The binder name recorded for this node, or anonymous if none was supplied.
    /// </summary>
    /// <remarks>
    /// Diagnostics only. Names are excluded from node identity, so when two structurally
    /// identical binders were created with different names, the hint recorded when the node
    /// was first created wins. An anonymous first creation therefore remains anonymous. That
    /// is correct: an expression's meaning does not depend on what its binders were called.
    /// </remarks>
    public NameId BinderName(ExprId e)
    {
        ref readonly Node n = ref this[e];
        if (IsNamedBinder(n.Tag)) return new NameId((int)n.C);
        if (n.Tag is not ExprKind.LetE)
            throw new InvalidOperationException($"Expression of kind {n.Tag} has no binder name.");
        return NameOfLet(_baseLetNames is not null && e.Value < (uint)_forkBase ? _baseLetNames : _letNames, e.Value);
    }

    private static NameId NameOfLet(List<LetName> names, uint term)
    {
        ReadOnlySpan<LetName> all = CollectionsMarshal.AsSpan(names);
        int low = 0, high = all.Length;
        while (low < high)
        {
            int middle = (int)(((uint)low + (uint)high) >> 1);
            if (all[middle].Term < term) low = middle + 1; else high = middle;
        }
        return low < all.Length && all[low].Term == term ? all[low].Name : NameId.Anonymous;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void AddLetName(uint term, NameId name)
    {
        System.Diagnostics.Debug.Assert(_letNames.Count == 0 || _letNames[^1].Term < term);
        _letNames.Add(new LetName(term, name));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly Node Field(ExprId e, ExprKind expected)
    {
        ref readonly Node n = ref this[e];
        if (n.Tag != expected)
            ThrowFieldKind(expected, n.Tag);
        return ref n;
    }

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
#else
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private static void ThrowFieldKind(ExprKind expected, ExprKind found)
        => throw new InvalidOperationException($"Expected {expected}, found {found}.");

    // ---- constructors ----------------------------------------------------

    // A term holds one more than its largest variable, so the largest number of all is not given to any.
    private const uint NoVariable = uint.MaxValue;

    /// <exception cref="ArgumentOutOfRangeException">The index is <see cref="uint.MaxValue"/>.</exception>
    public ExprId BVar(uint index)
    {
        if (index == NoVariable) ThrowNoVariable(index);
        return Mk(ExprKind.BVar, BinderInfo.Default, index, 0, 0);
    }

    /// <exception cref="ArgumentOutOfRangeException">The number is <see cref="uint.MaxValue"/>.</exception>
    public ExprId FVar(uint id)
    {
        if (id == NoVariable) ThrowNoVariable(id);
        return Mk(ExprKind.FVar, BinderInfo.Default, id, 0, 0);
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNoVariable(uint index)
        => throw new ArgumentOutOfRangeException(nameof(index), index, "No variable can have so large a number.");

    public ExprId MVar(uint id) => Mk(ExprKind.MVar, BinderInfo.Default, id, 0, 0);

    public ExprId Sort(LevelId level) => Mk(ExprKind.Sort, BinderInfo.Default, (uint)level.Value, 0, 0);

    public ExprId Const(NameId name, ReadOnlySpan<LevelId> levels)
        => Mk(ExprKind.Const, BinderInfo.Default, (uint)name.Value, InternLevelList(levels), 0);

    public ExprId App(ExprId fn, ExprId arg)
        => Mk(ExprKind.App, BinderInfo.Default, fn.Value, arg.Value, 0);

    public ExprId Lam(NameId name, ExprId domain, ExprId body, BinderInfo binder = BinderInfo.Default)
        => Mk(ExprKind.Lam, binder, domain.Value, body.Value, (uint)name.Value);

    public ExprId Forall(NameId name, ExprId domain, ExprId body, BinderInfo binder = BinderInfo.Default)
        => Mk(ExprKind.ForallE, binder, domain.Value, body.Value, (uint)name.Value);

    public ExprId Let(NameId name, ExprId type, ExprId value, ExprId body)
        => MkBinder(ExprKind.LetE, name, BinderInfo.Default, type.Value, value.Value, body.Value);

    /// <summary>
    /// A byte array literal, given what it stands for: <c>let _ : type := value; _</c>, marked so that
    /// it is another term than the same let written out.
    /// </summary>
    /// <remarks>
    /// Typing and reduction read it as the let it is. Where terms are compared as written, Lean
    /// tells a literal from the term it stands for, and the mark does. No file can write the mark,
    /// and no reduction or substitution rebuilds the term without it, because it is closed and has
    /// no universe parameter. Whoever copies terms into another arena has to copy the mark.
    /// </remarks>
    public ExprId ByteArrayLit(ExprId type, ExprId value)
        => MkBinder(ExprKind.LetE, NameId.Anonymous, LiteralMark, type.Value, value.Value, BVar(0).Value);

    /// <summary>Whether a let is a byte array literal.</summary>
    public bool IsByteArrayLit(ExprId e) => Field(e, ExprKind.LetE).Binder == LiteralMark;

    // A let has no annotation of its own, so any but the default can be the mark.
    private const BinderInfo LiteralMark = BinderInfo.Implicit;

    public ExprId Proj(NameId structName, uint fieldIndex, ExprId value)
        => Mk(ExprKind.Proj, BinderInfo.Default, (uint)structName.Value, fieldIndex, value.Value);

    public ExprId NatLit(ulong value) => LitFrom(LiteralValue.Nat(value));

    public ExprId NatLit(BigInteger value) => LitFrom(LiteralValue.Nat(value));

    public ExprId StrLit(string value) => LitFrom(LiteralValue.OfString(value));

    private ExprId LitFrom(LiteralValue v)
    {
        var key = new LiteralKey(in v);
        if (!(_baseLiteralIntern is not null && _baseLiteralIntern.TryGetValue(key, out uint idx))
            && !_literalIntern.TryGetValue(key, out idx))
        {
            RequireWritable();
            idx = (uint)LiteralCount;
            _literals.Add(v);
            _literalIntern.Add(key, idx);
        }
        return Mk(ExprKind.Lit, BinderInfo.Default, idx, 0, 0);
    }

    /// <summary>
    /// Whether a node of this kind keeps its binder name in its third operand.
    /// </summary>
    /// <remarks>
    /// A lambda and a forall use only two operands. Their name goes in the third, which the
    /// intern table neither hashes nor compares for these two kinds, so a name stays a hint and
    /// never part of identity: the name recorded is the one the term was first built with, as
    /// before. Until December 2026 every name lived in a dictionary keyed by node id, which
    /// held about 24 million entries for Mathlib (an estimated 458 MB), cost a lookup every
    /// time substitution rebuilt a binder, and an insertion and a removal for every binder a
    /// declaration created and rolled back. A let uses all three operands and keeps the
    /// dictionary; lets are rare.
    /// </remarks>
    private static bool IsNamedBinder(ExprKind tag) => tag is ExprKind.Lam or ExprKind.ForallE;

    /// <summary>The third operand as far as identity is concerned.</summary>
    private static uint KeyC(ExprKind tag, uint c) => tag is ExprKind.LetE or ExprKind.Proj ? c : 0u;

    private static uint HashOf(in Node n) => Hash(n.Tag, n.Binder, n.A, n.B, KeyC(n.Tag, n.C));

    private ExprId MkBinder(ExprKind kind, NameId name, BinderInfo binder, uint a, uint b, uint c)
    {
        ExprId id = Mk(kind, binder, a, b, c, out bool created);
        // Names are hints and are not part of identity. Record only the first creation: an
        // intern hit has no new side-table state to add.
        if (created && !name.IsAnonymous) AddLetName(id.Value, name);
        return id;
    }

    private ExprId Mk(ExprKind tag, BinderInfo binder, uint a, uint b, uint c)
        => Mk(tag, binder, a, b, c, out _);

    public bool IsBulkLoading => _bulkLoading;

#if DIESIS_V5
    // For each name, one more than the id of the first loaded constant that has it, or zero.
    // Written wherever a constant is added during a bulk load, and by nothing else. A rollback
    // that can take back a loaded term drops the table, after which nothing is claimed.
    private uint[] _firstConstants = [];
    private bool _firstConstantsKnown;
    // The loaded projections, known under the same condition. There are few of them.
    private uint[] _projections = [];
    private int _projectionCount;

    /// <summary>
    /// An id such that no term below it mentions the constant. Zero when nothing is known.
    /// </summary>
    /// <remarks>
    /// A loaded term is newer than its subterms, so one that mentions the constant is no older
    /// than the first node that is the constant. Terms made after the load are not covered.
    /// </remarks>
    internal uint MentionFloor(NameId name)
    {
        if (!_firstConstantsKnown || _bulkLoading) return 0;
        uint[] first = _firstConstants;
        uint raw = (uint)name.Value;
        uint found = raw < (uint)first.Length ? first[raw] : 0;
        return found == 0 ? _internOrigin : Math.Min(found - 1, _internOrigin);
    }

    /// <summary>Notes a constant added while loading. Each caller names the id it writes.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void NoteBulkConstant(uint name, uint id)
    {
        uint[] first = _firstConstants;
        if (name < (uint)first.Length)
        {
            ref uint slot = ref first[name];
            if (slot == 0) slot = id + 1;
        }
        else NoteBulkConstantSlow(name, id);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void NoteBulkConstantSlow(uint name, uint id)
    {
        if (!_firstConstantsKnown) return;
        int length = (int)Math.Min(Math.Max(1024L, 2L * name), Array.MaxLength);
        // A name past the largest array cannot be noted, so nothing may be claimed.
        if (name >= (uint)length) _firstConstantsKnown = false;
        else
        {
            Array.Resize(ref _firstConstants, length);
            _firstConstants[name] = id + 1;
        }
    }

    /// <summary>Notes a projection added while loading. Each caller names the id it writes.</summary>
    internal void NoteBulkProjection(uint id)
    {
        if (!_firstConstantsKnown) return;
        if (_projectionCount == _projections.Length) Array.Resize(ref _projections, Math.Max(256, 2 * _projectionCount));
        _projections[_projectionCount++] = id;
    }

    /// <summary>
    /// Which loaded terms name a constant themselves: by name, one more than the first constant
    /// with it, and every projection. Returns the first term that this does not cover, zero when
    /// nothing is known.
    /// </summary>
    internal uint NamingTerms(out ReadOnlySpan<uint> firstConstants, out ReadOnlySpan<uint> projections)
    {
        bool known = _firstConstantsKnown && !_bulkLoading;
        firstConstants = known ? _firstConstants : [];
        projections = known ? _projections.AsSpan(0, _projectionCount) : [];
        return known ? _internOrigin : 0;
    }

    /// <summary>What <see cref="NoteBulkConstant"/> writes, by name, for one that has room.</summary>
    internal uint[] BulkFirstConstants => _firstConstants;

    private void ForgetFirstConstants()
    {
        _firstConstants = [];
        _firstConstantsKnown = false;
        _projections = [];
        _projectionCount = 0;
    }

    // One number for each term of the loaded array, or none: see ShapeNumbers. Dropped with the
    // first loaded term that is taken back. Forks share it.
    private ushort[] _shapeNumbers = [];

    /// <summary>
    /// The numbers of the terms in <see cref="LoadedNodes"/>, or none. Any after those claim nothing.
    /// </summary>
    internal ushort[] LoadedShapes => _shapeNumbers;

    // The names of the far terms among those, which their numbers point to.
    private ShapeNumbers.WideNames _wideNames = ShapeNumbers.WideNames.None;

    internal ShapeNumbers.WideNames LoadedWideShapes => _wideNames;

    // Called wherever the count goes down. Other terms may be entered at the places above it, so
    // nobody may be naming those.
    private void StopFollower()
    {
        _follower?.Stop();
        _follower = null;
    }

    // Called by the reader once the loaded array is complete. A checker names the few terms of a
    // small file on demand, which costs less than the tables. It can do so for any file, so
    // without room for the numbers nothing is lost but time. A budgeted run never compacts its
    // blocks, so it is never charged for the numbers either.
    internal bool NumberLoadedTerms()
    {
        RequireWritable();
        RequireOwnMainTable();
        ShapeNumbers.Follower? follower = _follower;
        if (_bulkLoading) return false;
        _follower = null;
        if (!_compacted || LoadedCount < FewestNumbered || _shapeNumbers.Length != 0) return false;
        // As many slots as a follower has, or would have had: they decide where a search ends,
        // so the numbers are the same with one and without.
        int slots = Math.Max(ShapeNumbers.SlotsFor(_expectedTerms), 1);
        ushort[] numbers;
        try
        {
            if (slots >= LoadedCount && follower is not null)
            {
                numbers = follower.Finish(_loaded, out _wideNames);
            }
            else
            {
                if (slots < LoadedCount) slots = ShapeNumbers.SlotsFor(LoadedCount);
                if (!MayNumber(LoadedCount)) return false;
                numbers = ShapeNumbers.Number(_loaded, slots, out _wideNames);
            }
        }
        catch (OutOfMemoryException) { return false; }
        _shapeNumbers = numbers;
        return true;
    }

    /// <summary>
    /// Gives back the numbers of <see cref="ShapeNumbers"/>. They make a long check faster. A term
    /// without one is described on demand.
    /// </summary>
    internal void DropShapeNumbers()
    {
        RequireWritable();
        RequireOwnMainTable();
        if (_shapeNumbers.Length == 0 || _bulkLoading) return;
        _shapeNumbers = [];
        _wideNames = ShapeNumbers.WideNames.None;
    }

    // Numbers the terms on another thread while the reader enters them, as far as their final
    // storage is there already. The rest is left to NumberLoadedTerms.
    internal void NumberWhileLoading()
    {
        RequireWritable();
        if (!_bulkLoading || _count != 0 || _follower is not null || _bulkContiguous is not { } terms || !MayNumber(terms.Length / TermNodes.Step)) return;
        try { _follower = new ShapeNumbers.Follower(terms); }
        catch (Exception e) when (e is OutOfMemoryException or System.Threading.ThreadStartException) { }
    }

    private ShapeNumbers.Follower? _follower;

    // The length of the storage made before the first term was read.
    private int _expectedTerms;

    private const int FewestNumbered = 1 << 19;

    private static bool MayNumber(int terms)
        => ShapeNumbers.IsSupported && terms is >= FewestNumbered and <= ShapeNumbers.MostTerms
            && HasRoom(2 * ShapeNumbers.BytesFor(terms));
#endif

    /// <summary>What the process has not taken of its memory. With <c>true</c>, after a collection. A test can put another answer here.</summary>
    internal static Func<bool, long> FreeMemory { get; set; } = static afterCollection => GC.GetGCMemoryInfo().TotalAvailableMemoryBytes - GC.GetTotalMemory(afterCollection);

    // The first answer counts what is dead and not collected yet, so it depends on when the collector
    // ran last. Only where that seems too little is it worth a collection to know.
    private static bool HasRoom(long bytes) => bytes <= FreeMemory(false) || bytes <= FreeMemory(true);

    /// <summary>
    /// Enters non-interning bulk load mode on a fresh empty arena. Every term added until
    /// <see cref="EndBulkLoad"/> is appended directly without probing or populating the main
    /// intern table, which avoids ~1 GiB of intern-table memory and tens of seconds of probing
    /// when loading an already-deduplicated export.
    /// </summary>
    public void BeginBulkLoad()
    {
        RequireWritable();
        RequireOwnMainTable();
        if (_count != 0 || _internCount != 0 || _scratchFrom >= 0)
            throw new InvalidOperationException("Bulk load can only begin on an empty, unmarked arena.");
#if DIESIS_V5
        _bulkLevels = new BulkLevelEntry[2048];
        // A budget counts what the arena takes, so under one the table is not kept.
        _firstConstants = [];
        _firstConstantsKnown = _resourceBudget is null;
        _projections = [];
        _projectionCount = 0;
#endif
        _bulkLoading = true;
    }

#if DIESIS_V5
    /// <summary>
    /// Enters bulk load mode and, when the projected term count covers at least one full
    /// block in an unbudgeted shift-18 load, pre-allocates the contiguous loaded array so
    /// nodes are written directly into their final storage without a post-load copy.
    /// </summary>
    internal void BeginBulkLoad(long expectedNodes)
    {
        BeginBulkLoad();
        if (_resourceBudget is null && expectedNodes < LargePages.TermsThatMakeRoom) LargePages.EnsurePinnedRoom();
        if (_resourceBudget is not null || _blockShift != BulkBlockShift || expectedNodes < _blockSize / TermNodes.Step)
            return;

        // An export has about one name for every seventeen terms. Where that is too few, the
        // table grows.
        _firstConstants = LargePages.NewArray<uint>((int)Math.Min(expectedNodes / 16, 1 << 24));

        int maxBlocks = Math.Min(Array.MaxLength >> BulkBlockShift, MostBlocks);
        int preBlocks = (int)Math.Min(expectedNodes * TermNodes.Step >> BulkBlockShift, maxBlocks);
        if (preBlocks <= 0) return;

        int preLen = TermNodes.From((long)preBlocks << BulkBlockShift);
        if (!HasRoom(2L * preLen * TermNodes.UnitBytes)) return;

        TermUnit[] contig;
        try { contig = LargePages.AllocateUninitialized<TermUnit>(preLen); }
        catch (OutOfMemoryException) { return; }

        if (_blocks.Length <= preBlocks)
        {
            int newCap = _blocks.Length;
            while (newCap <= preBlocks) newCap <<= 1;
            Array.Resize(ref _blocks, newCap);
            Array.Resize(ref _maxFVarBlocks, newCap);
        }
        _bulkContiguous = contig;
        _expectedTerms = preLen / TermNodes.Step;
        _bulkContiguousBlocks = preBlocks;
        _bulkCurBlock = 0;
        _bulkCurNodes = null;
        BlocksAllocated += preBlocks;
    }
#endif

    /// <summary>
    /// Leaves bulk load mode. Terms created afterwards are interned normally in the main or
    /// scratch table starting from this point.
    /// </summary>
    public void EndBulkLoad()
    {
        if (!_bulkLoading)
            throw new InvalidOperationException("Bulk load is not active.");
#if DIESIS_V5
        // The storage that it reads is about to be moved.
        _follower?.Stop();
#endif
        _bulkLoading = false;
#if DIESIS_V5
        _bulkLevels = null;
        if (_bulkContiguous is { } contig)
        {
            _bulkContiguous = null;
            _bulkContiguousBlocks = 0;
            int fullBlocks = _count >> _blockShift;
            int fullLen = TermNodes.From((long)fullBlocks << _blockShift);
            if (fullLen >= contig.Length)
            {
                SetLoaded(contig);
            }
            else
            {
                if (fullLen > 0)
                {
                    TermUnit[] exact = LargePages.AllocateUninitialized<TermUnit>(fullLen);
                    LargePages.Move(contig, exact, 0, fullLen);
                    SetLoaded(exact);
                }
                int tail = _count - fullLen;
                if (tail > 0)
                {
                    TermUnit[] tailBlock = LargePages.Allocate<TermUnit>(_blockSize + TermNodes.Spill);
                    Array.Copy(contig, fullLen, tailBlock, fullLen - (fullBlocks << _blockShift), tail);
                    _blocks[fullBlocks] = tailBlock;
                }
                LargePages.DiscardRange(contig, fullLen, contig.Length - fullLen);
            }
        }
#endif
        _bulkCurBlock = -1;
        _bulkCurNodes = null;
        _internOrigin = (uint)_count;
    }

    // Called only after the reader has finished and dropped its temporary index tables.
    // A partial last block must stay writable. Never charge a budgeted run for a second
    // copy, and keep the original blocks if the runtime cannot fit the contiguous array.
    internal bool CompactLoadedBlocks()
    {
        RequireWritable();
        RequireOwnMainTable();
        int length = TermNodes.From(_count & ~(int)_blockMask);
#if DIESIS_V5
        if (_resourceBudget is not null || _bulkLoading || _internOrigin != (uint)_count
            || _compacted || length == 0 || length > Array.MaxLength)
            return false;
        if (_loaded.Length == length)
        {
            _compacted = true;
            return true;
        }
#else
        if (_resourceBudget is not null || _bulkLoading || _internOrigin != (uint)_count
            || _loaded.Length != 0 || length == 0 || length > Array.MaxLength)
            return false;
#endif
        if (!HasRoom((long)length * TermNodes.UnitBytes)) return false;

        TermUnit[] loaded;
#if DIESIS_V5
        // Every element is overwritten by the block copies below.
        try { loaded = LargePages.AllocateUninitialized<TermUnit>(length); }
#else
        try { loaded = LargePages.Allocate<TermUnit>(length); }
#endif
        catch (OutOfMemoryException) { return false; }

        int blocks = length >> _blockShift;
#if DIESIS_V5
        int already = _loaded.Length >> _blockShift;
        // Nothing below can fail, and no fork or reader of the old storage is left, so each
        // piece is given back once it is copied: the terms are never in memory twice.
        if (already > 0) LargePages.Move(_loaded, loaded, 0, _loaded.Length);
        for (int b = already; b < blocks; b++)
            MoveBlock(_blocks[b], loaded, b);
        SetLoaded(loaded);
        Array.Clear(_blocks, already, blocks - already);
        _compacted = true;
#else
        for (int b = 0; b < blocks; b++)
            MoveBlock(_blocks[b], loaded, b);
        SetLoaded(loaded);
        Array.Clear(_blocks, 0, blocks);
#endif
        return true;
    }

    // The numbers of the terms that begin in a block. Its first words can belong to the last term of the block before.
    private (int From, int To) NumbersIn(int block) => (TermNodes.From((long)block << _blockShift), TermNodes.From((long)(block + 1) << _blockShift));

    // How many blocks hold the terms before a number.
    private int BlocksFor(int end) => end == 0 ? 0 : ((end - TermNodes.Step) >> _blockShift) + 1;

    private void MoveBlock(TermUnit[] block, TermUnit[] loaded, int b)
    {
        (int from, int to) = NumbersIn(b);
        LargePages.Move(block, from - (b << _blockShift), loaded, from, to - from);
    }

    // Only an explicit mark can cut the loaded prefix. Prepare the surviving blocks
    // before changing the arena, so even an allocation failure leaves the prefix intact.
    private void RestoreLoadedBlocks(int keep)
    {
        int surviving = BlocksFor(keep);
        var restored = (TermUnit[][])_blocks.Clone();
        for (int b = 0; b < surviving; b++)
        {
            restored[b] = LargePages.Allocate<TermUnit>(_blockSize + TermNodes.Spill);
            (int from, int to) = NumbersIn(b);
            Array.Copy(_loaded, from, restored[b], from - (b << _blockShift), to - from);
        }
#if DIESIS_V5
        _shapeNumbers = [];
        _wideNames = ShapeNumbers.WideNames.None;
#endif
        _blocks = restored;
        BlocksAllocated += surviving;
    }

    /// <summary>
    /// 32-bit loose-bvar support mask: bit k (0..30) is set iff BVar(k) occurs loose in the
    /// subtree; bit 31 (<see cref="SupportWideBit"/>) is set if any later one does. It is
    /// conservative past the 63rd: such a variable keeps it set until the term is closed, and the
    /// other bits may miss it once binders have brought it near. Closed terms always return 0.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint SupportMask(ExprId e)
    {
        uint v = e.Value;
        if (v >= (uint)_count)
            throw new ArgumentOutOfRangeException(nameof(e), v, "ExprId is not in this arena.");
        return this[e].Support;
    }

    /// <summary>Whether <c>BVar(0)</c> may occur loose in <paramref name="e"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool UsesBVar0(ExprId e) => UsesBVar0(in this[e]);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool UsesBVar0(in Node node) => (node.Reads & (1 | Node.Far)) != 0;

    /// <summary>
    /// Specialized bulk-load constructors for <see cref="BeginBulkLoad"/>: bypasses interning,
    /// <c>DeriveMaxFVar</c> (exports contain no FVars), and <c>Mk</c> tag dispatch.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ExprId AppendAppBulk(ExprId fnId, ExprId argId)
    {
        uint a = fnId.Value;
        uint b = argId.Value;
        if (!_bulkLoading || _frozen || a >= (uint)_count || b >= (uint)_count || !TermNodes.Begins(a) || !TermNodes.Begins(b))
            return App(fnId, argId);

        int shift = _blockShift;
        uint mask = _blockMask;
#if DIESIS_V5
        TermUnit[]? contig = _bulkContiguous;
        ref readonly Node fn = ref (contig is not null && a < (uint)contig.Length
            ? ref TermNodes.At(contig, a) : ref TermNodes.At(_blocks[a >> shift], a & mask));
        ref readonly Node arg = ref (contig is not null && b < (uint)contig.Length
            ? ref TermNodes.At(contig, b) : ref TermNodes.At(_blocks[b >> shift], b & mask));
#else
        ref readonly Node fn = ref TermNodes.At(_blocks[a >> shift], a & mask);
        ref readonly Node arg = ref TermNodes.At(_blocks[b >> shift], b & mask);
#endif
        uint fnLoose = fn.LooseBVars;
        uint argLoose = arg.LooseBVars;
        uint loose = fnLoose >= argLoose ? fnLoose : argLoose;
        uint head = fn.Tag == ExprKind.App ? fn.C : a;
        var id = new ExprId((uint)_count);
        AppendBulk(new Node(ExprKind.App, BinderInfo.Default, fn.Flags | arg.Flags, loose, fn.Reads | arg.Reads, a, b, head));
        return id;
    }

#if DIESIS_V5
    /// <summary>
    /// The bulk cursor may write nodes directly only in a mutable, unbudgeted load.
    /// </summary>
    /// <remarks>
    /// Never after a variable whose <see cref="Node.LooseBVars"/> does not fit in 16 bits: whoever
    /// writes nodes directly need not know how such a count is kept.
    /// </remarks>
    internal bool CanAppendBulkLean => _bulkLoading && !_frozen && _resourceBudget is null && !_longLoose;

    private bool _longLoose;

    internal readonly struct BulkCursor(
        TermUnit[][]? blocks, TermUnit[]? contiguous, TermUnit[]? curNodes, uint blockBase, int blockEnd)
    {
        internal readonly TermUnit[][]? Blocks = blocks;
        internal readonly TermUnit[]? Contiguous = contiguous;
        internal readonly TermUnit[]? CurNodes = curNodes;
        internal readonly uint BlockBase = blockBase;
        internal readonly int BlockEnd = blockEnd;
    }

    /// <summary>
    /// Exposes the current bulk-load node storage for a tight run of nodes when
    /// the arena is bulk-loading, unfrozen, unbudgeted, uses block shift 18, and has allocated
    /// storage for the current block. The caller must call <see cref="CommitBulk"/> before calling
    /// any other arena method or returning control.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal BulkCursor GetBulkCursor()
    {
        if (CanAppendBulkLean && _blockShift == BulkBlockShift)
        {
            int block = _count >> BulkBlockShift;
            if (block >= MostBlocks) return default;
            uint blockBase = (uint)block << BulkBlockShift;
            // As a count of terms: those before the first that begins in the next block.
            int blockEnd = TermNodes.From((long)(block + 1) << BulkBlockShift) / TermNodes.Step;
            if (_bulkContiguous is { } contig && block < _bulkContiguousBlocks)
            {
                if (block != _bulkCurBlock)
                {
                    _follower?.Completed(TermNodes.From((long)block << BulkBlockShift));
                    _bulkCurBlock = block;
                    _bulkCurNodes = null;
                }
                return new BulkCursor(_blocks, contig, contig, 0u, blockEnd);
            }
            if (block == _bulkCurBlock && _bulkCurNodes is { } cur)
                return new BulkCursor(_blocks, _bulkContiguous, cur, blockBase, blockEnd);
            if ((uint)block < (uint)_blocks.Length && _blocks[block] is { } existing)
            {
                _bulkCurBlock = block;
                _bulkCurNodes = existing;
                return new BulkCursor(_blocks, _bulkContiguous, existing, blockBase, blockEnd);
            }
        }
        return default;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void CommitBulk(int count)
    {
        count *= TermNodes.Step;
#if DIESIS_V5
        if (count < _count) StopFollower();
#endif
        _count = count;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void RecordBulkLetName(uint id, NameId name)
    {
        if (!name.IsAnonymous) AddLetName(id, name);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprTraits BulkLevelFlags(LevelId level) => LevelTraitsOf(level);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ExprId AppendBinderBulk(ExprKind tag, BinderInfo binder, NameId name, ExprId domId, ExprId bodyId)
    {
        // The node is written with the tag given and with flags worked out as a binder's. Any
        // other tag would make a term whose flags are not its own: a free variable, say, that
        // nothing takes for one.
        if (tag is not (ExprKind.Lam or ExprKind.ForallE))
            throw new ArgumentOutOfRangeException(nameof(tag), tag, "Only a function or a function type is made here.");
        uint a = domId.Value;
        uint b = bodyId.Value;
        if (!_bulkLoading || _frozen || a >= (uint)_count || b >= (uint)_count || !TermNodes.Begins(a) || !TermNodes.Begins(b))
            return tag == ExprKind.Lam ? Lam(name, domId, bodyId, binder) : Forall(name, domId, bodyId, binder);

        int shift = _blockShift;
        uint mask = _blockMask;
#if DIESIS_V5
        TermUnit[]? contig = _bulkContiguous;
        ref readonly Node dom = ref (contig is not null && a < (uint)contig.Length
            ? ref TermNodes.At(contig, a) : ref TermNodes.At(_blocks[a >> shift], a & mask));
        ref readonly Node body = ref (contig is not null && b < (uint)contig.Length
            ? ref TermNodes.At(contig, b) : ref TermNodes.At(_blocks[b >> shift], b & mask));
#else
        ref readonly Node dom = ref TermNodes.At(_blocks[a >> shift], a & mask);
        ref readonly Node body = ref TermNodes.At(_blocks[b >> shift], b & mask);
#endif
        uint domLoose = dom.LooseBVars;
        uint bodyLoose = body.LooseBVars;
        uint bodyUnder = bodyLoose == 0 ? 0u : bodyLoose - 1u;
        uint loose = domLoose >= bodyUnder ? domLoose : bodyUnder;
        var id = new ExprId((uint)_count);
        AppendBulk(new Node(tag, binder, dom.Flags | body.Flags, loose, dom.Reads | body.ReadsUnder, a, b, (uint)name.Value));
        return id;
    }

#if DIESIS_V5
    internal struct BulkLevelEntry
    {
        internal LevelId First, Second, Third, Fourth;
        internal int Length;
        internal uint Id;
        internal ExprTraits Flags;
    }
    private BulkLevelEntry[]? _bulkLevels;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref readonly BulkLevelEntry BulkConstLevels1(LevelId first)
    {
        uint h = unchecked((uint)first.Value * 0x9E3779B1u ^ 1u);
        ref BulkLevelEntry entry = ref _bulkLevels![(h ^ (h >> 11)) & 2047u];
        if (entry.Length == 1 && entry.First == first) InternLevelListCalls++;
        else BulkConstLevels1Miss(ref entry, first);
        return ref entry;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void BulkConstLevels1Miss(ref BulkLevelEntry entry, LevelId first)
    {
        uint id = InternLevelList(new ReadOnlySpan<LevelId>(in first));
        ExprTraits f = LevelTraitsOf(first);
        entry = new BulkLevelEntry
        {
            First = first, Second = default, Third = default, Fourth = default,
            Length = 1, Id = id, Flags = f,
        };
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref readonly BulkLevelEntry BulkConstLevels2(LevelId first, LevelId second)
    {
        uint h = unchecked((uint)first.Value * 0x9E3779B1u ^ (uint)second.Value * 0x85EBCA77u ^ 2u);
        ref BulkLevelEntry entry = ref _bulkLevels![(h ^ (h >> 11)) & 2047u];
        if (entry.Length == 2 && entry.First == first && entry.Second == second) InternLevelListCalls++;
        else BulkConstLevels2Miss(ref entry, first, second);
        return ref entry;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void BulkConstLevels2Miss(ref BulkLevelEntry entry, LevelId first, LevelId second)
    {
        Span<LevelId> tmp = stackalloc LevelId[2];
        tmp[0] = first;
        tmp[1] = second;
        uint id = InternLevelList(tmp);
        ExprTraits f = LevelTraitsOf(first) | LevelTraitsOf(second);
        entry = new BulkLevelEntry
        {
            First = first, Second = second, Third = default, Fourth = default,
            Length = 2, Id = id, Flags = f,
        };
    }

    // Universe argument lists repeat across different constants in one export.
    // This table shortcuts exact hits on the list interner and caches level traits during bulk load.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint BulkConstLevels(ReadOnlySpan<LevelId> levels, out ExprTraits flags)
    {
        int len = levels.Length;
        if (len <= 4)
        {
            LevelId first = levels[0];
            LevelId second = len >= 2 ? levels[1] : default;
            LevelId third = len >= 3 ? levels[2] : default;
            LevelId fourth = len == 4 ? levels[3] : default;
            uint h = unchecked((uint)first.Value * 0x9E3779B1u ^ (uint)second.Value * 0x85EBCA77u
                ^ (uint)third.Value * 0xC2B2AE3Du ^ (uint)fourth.Value * 0x27D4EB2Fu ^ (uint)len);
            ref BulkLevelEntry entry = ref _bulkLevels![(h ^ (h >> 11)) & 2047u];
            if (entry.Length == len && entry.First == first && entry.Second == second
                && entry.Third == third && entry.Fourth == fourth)
            {
                InternLevelListCalls++;
                flags = entry.Flags;
                return entry.Id;
            }
            uint id = InternLevelList(levels);
            ExprTraits f = LevelTraitsOf(first);
            if (len >= 2) f |= LevelTraitsOf(second);
            if (len >= 3) f |= LevelTraitsOf(third);
            if (len == 4) f |= LevelTraitsOf(fourth);
            entry = new BulkLevelEntry
            {
                First = first, Second = second, Third = third, Fourth = fourth,
                Length = len, Id = id, Flags = f,
            };
            flags = f;
            return id;
        }
        return BulkConstLevelsSlow(levels, out flags);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint BulkConstLevelsSlow(ReadOnlySpan<LevelId> levels, out ExprTraits flags)
    {
        uint id = InternLevelList(levels);
        ExprTraits f = ExprTraits.None;
        for (int i = 0; i < levels.Length; i++)
            f |= LevelTraitsOf(levels[i]);
        flags = f;
        return id;
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ExprId AppendConstBulk(NameId name, ReadOnlySpan<LevelId> levels)
    {
        if (!_bulkLoading || _frozen)
            return Const(name, levels);

#if DIESIS_V5
        uint listId;
        ExprTraits flags;
        if (levels.IsEmpty)
        {
            listId = 0u;
            flags = ExprTraits.None;
        }
        else
        {
            listId = BulkConstLevels(levels, out flags);
        }
#else
        uint listId = levels.IsEmpty ? 0u : InternLevelList(levels);
        ExprTraits flags = ExprTraits.None;
        for (int i = 0; i < levels.Length; i++)
            flags |= LevelTraitsOf(levels[i]);
#endif
        var id = new ExprId((uint)_count);
#if DIESIS_V5
        NoteBulkConstant((uint)name.Value, id.Value);
#endif
        AppendBulk(new Node(ExprKind.Const, BinderInfo.Default, flags, 0, 0, (uint)name.Value, listId, id.Value));
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void AppendBulk(Node node)
    {
        int count = _count;
        int block = count >> _blockShift;
        uint offset = (uint)count & _blockMask;
        if (block != _bulkCurBlock)
        {
            AppendBulkBoundary(node);
            return;
        }

#if DIESIS_V5
        if (_bulkCurNodes is { } cur) TermNodes.At(cur, offset) = node;
        else TermNodes.At(_bulkContiguous!, (uint)count) = node;
#else
        TermNodes.At(_bulkCurNodes!, offset) = node;
#endif
        _count = count + TermNodes.Step;
        if (_resourceBudget is IResourceBudget budget && --_resourceCheckCountdown <= 0)
        {
            _resourceCheckCountdown = ResourceCheckInterval;
            budget.Check("arena", Count);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AppendBulkBoundary(Node node)
    {
        int block = _count >> _blockShift;
        Append(node, 0u);
#if DIESIS_V5
        _follower?.Completed(TermNodes.From((long)block << _blockShift));
#endif
        _bulkCurBlock = block;
        _bulkCurNodes = _blocks[block];
    }

    /// <summary>
    /// Whether two leaf nodes (BVar, FVar, MVar, Sort, Const, Lit) have identical identity.
    /// Returns false for compound nodes unless <paramref name="a"/> == <paramref name="b"/>.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool SameLeaf(ExprId a, ExprId b)
    {
        if (a == b) return true;
        ref readonly Node na = ref this[a];
        ref readonly Node nb = ref this[b];
        if (na.Tag != nb.Tag) return false;
        return na.Tag switch
        {
            ExprKind.BVar or ExprKind.FVar or ExprKind.MVar or ExprKind.Sort or ExprKind.Lit => na.A == nb.A,
            ExprKind.Const => na.A == nb.A && na.B == nb.B,
            _ => false,
        };
    }

    /// <summary>
    /// Exact syntactic alpha-equality including <see cref="BinderInfo"/> and excluding binder
    /// names. Equivalent to <c>a == b</c> when all terms are hash-consed, and still exact when
    /// terms were bulk-loaded without interning.
    /// </summary>
    public bool StructurallyEqual(ExprId a, ExprId b)
    {
        if (a == b) return true;
#if DIESIS_V5
        return StructurallyEqualWalk(a, b);
#else
        return StructurallyEqual(a, b, ignoreBinderInfo: false);
#endif
    }

#if !DIESIS_V5
    /// <summary>
    /// Alpha-equality that also ignores <see cref="BinderInfo"/>, as Lean's <c>==</c> on terms does.
    /// </summary>
    public bool StructurallyEqualIgnoringBinderInfo(ExprId a, ExprId b)
        => a == b || StructurallyEqual(a, b, ignoreBinderInfo: true);

    private bool StructurallyEqual(ExprId a, ExprId b, bool ignoreBinderInfo)
    {
        var stack = new Stack<(ExprId, ExprId)>();
        var visited = new HashSet<(uint, uint)>();
        stack.Push((a, b));
        while (stack.Count > 0)
        {
            (ExprId x, ExprId y) = stack.Pop();
            if (x == y) continue;
            if (!visited.Add((x.Value, y.Value))) continue;
            ref readonly Node nx = ref this[x];
            ref readonly Node ny = ref this[y];
            if (nx.Tag != ny.Tag || (nx.Binder != ny.Binder && !ignoreBinderInfo)) return false;
            switch (nx.Tag)
            {
                case ExprKind.BVar:
                case ExprKind.FVar:
                case ExprKind.MVar:
                case ExprKind.Sort:
                case ExprKind.Lit:
                    if (nx.A != ny.A) return false;
                    break;
                case ExprKind.Const:
                    if (nx.A != ny.A || nx.B != ny.B) return false;
                    break;
                case ExprKind.App:
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    stack.Push((new ExprId(nx.A), new ExprId(ny.A)));
                    stack.Push((new ExprId(nx.B), new ExprId(ny.B)));
                    break;
                case ExprKind.LetE:
                    if (nx.Binder != ny.Binder) return false;
                    stack.Push((new ExprId(nx.A), new ExprId(ny.A)));
                    stack.Push((new ExprId(nx.B), new ExprId(ny.B)));
                    stack.Push((new ExprId(nx.C), new ExprId(ny.C)));
                    break;
                case ExprKind.Proj:
                    if (nx.A != ny.A || nx.B != ny.B) return false;
                    stack.Push((new ExprId(nx.C), new ExprId(ny.C)));
                    break;
                default:
                    return false;
            }
        }
        return true;
    }
#endif

#if DIESIS_V5
    // One pair table and one stack per thread, kept between calls. A new
    // stamp empties the table without clearing it, so a pair remembered by
    // an earlier comparison, which may have stopped before expanding it,
    // never counts as visited in a later one. Only compound pairs are
    // remembered: comparing a leaf pair again costs less than looking it up.
    [ThreadStatic] private static ulong[]? t_equalStack;
    [ThreadStatic] private static ulong[]? t_equalPairs;
    [ThreadStatic] private static uint[]? t_equalStamps;
    [ThreadStatic] private static uint t_equalStamp;
    private const int EqualTableKeep = 1 << 16;

    internal enum StructuralMatch : byte
    {
        Exact = 0,
        IgnoringBinderInfo = 1,
        Different = 2,
    }

    /// <summary>
    /// Alpha-equality that also ignores <see cref="BinderInfo"/>. Neither the names nor the
    /// annotations of a binder take part in typing or reduction, so two terms that differ only
    /// there are definitionally equal.
    /// </summary>
    public bool StructurallyEqualIgnoringBinderInfo(ExprId a, ExprId b)
        => a == b || StructurallyEqualWalk(a, b, ignoreBinderInfo: true);

    /// <summary>
    /// Compares two terms in a single walk, distinguishing exact structural equality from
    /// equality up to <see cref="BinderInfo"/> annotations.
    /// </summary>
    internal StructuralMatch StructurallyEqualMatch(ExprId a, ExprId b)
    {
        if (a == b) return StructuralMatch.Exact;
        RequireTerm(a);
        RequireTerm(b);

        ulong[] stack = t_equalStack ??= new ulong[64];
        ulong[] pairs = t_equalPairs ??= new ulong[256];
        uint[] stamps = t_equalStamps ??= new uint[256];
        uint stamp = unchecked(++t_equalStamp);
        if (stamp == 0)
        {
            Array.Clear(stamps);
            stamp = t_equalStamp = 1;
        }

        TermUnit[] flat = _loaded.Length != 0 ? _loaded : (_bulkContiguous ?? _loaded);
        uint flatLen = (uint)flat.Length;
        ref TermUnit flatBase = ref MemoryMarshal.GetArrayDataReference(flat);
        TermUnit[][] blocks = _blocks;
        int blockShift = _blockShift;
        uint blockMask = _blockMask;

        ref ulong stackBase = ref MemoryMarshal.GetArrayDataReference(stack);
        ref ulong pairsBase = ref MemoryMarshal.GetArrayDataReference(pairs);
        ref uint stampsBase = ref MemoryMarshal.GetArrayDataReference(stamps);
        uint pairMask = (uint)pairs.Length - 1u;

        int remembered = 0;
        int top = 0;
        bool equal = true;
        bool binderDiff = false;
        // The pair in hand. The child that would be popped next is carried here rather than
        // pushed, so that walking down a chain does not go through the stack.
        ulong pair = PairKey(a, b);
        while (true)
        {
            uint xv = (uint)(pair >> 32);
            uint yv = (uint)pair;
            if (xv == yv) goto next;

            // Every part of a term is a term of the arena; a and b were tested at entry.
            ref readonly Node nx = ref (xv < flatLen
                ? ref TermNodes.At(ref flatBase, (nint)xv)
                : ref TermNodes.At(ref MemoryMarshal.GetArrayDataReference(blocks[xv >> blockShift]), (nint)(xv & blockMask)));
            ref readonly Node ny = ref (yv < flatLen
                ? ref TermNodes.At(ref flatBase, (nint)yv)
                : ref TermNodes.At(ref MemoryMarshal.GetArrayDataReference(blocks[yv >> blockShift]), (nint)(yv & blockMask)));

            if (nx.Tag != ny.Tag) { equal = false; goto done; }
            if (nx.Binder != ny.Binder) binderDiff = true;

            int children;
            switch (nx.Tag)
            {
                case ExprKind.BVar:
                case ExprKind.FVar:
                case ExprKind.MVar:
                case ExprKind.Sort:
                case ExprKind.Lit:
                    if (nx.A != ny.A) { equal = false; goto done; }
                    goto next;
                case ExprKind.Const:
                    if (nx.A != ny.A || nx.B != ny.B) { equal = false; goto done; }
                    goto next;
                case ExprKind.App:
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    children = 2;
                    break;
                case ExprKind.LetE:
                    if (nx.Binder != ny.Binder) { equal = false; goto done; }
                    children = 3;
                    break;
                case ExprKind.Proj:
                    if (nx.A != ny.A || nx.B != ny.B) { equal = false; goto done; }
                    children = 1;
                    break;
                default:
                    equal = false;
                    goto done;
            }

            uint slot = (uint)((pair * 0x9E3779B97F4A7C15UL) >> 32) & pairMask;
            bool alreadySeen = false;
            while (Unsafe.Add(ref stampsBase, (nint)slot) == stamp)
            {
                if (Unsafe.Add(ref pairsBase, (nint)slot) == pair) { alreadySeen = true; break; }
                slot = (slot + 1u) & pairMask;
            }
            if (alreadySeen) goto next;
            Unsafe.Add(ref pairsBase, (nint)slot) = pair;
            Unsafe.Add(ref stampsBase, (nint)slot) = stamp;
            if (++remembered * 2 > pairs.Length)
            {
                GrowPairs(ref pairs, ref stamps, stamp);
                pairsBase = ref MemoryMarshal.GetArrayDataReference(pairs);
                stampsBase = ref MemoryMarshal.GetArrayDataReference(stamps);
                pairMask = (uint)pairs.Length - 1u;
            }

            if (top + 3 > stack.Length)
            {
                Array.Resize(ref stack, stack.Length * 2);
                t_equalStack = stack;
                stackBase = ref MemoryMarshal.GetArrayDataReference(stack);
            }
            if (children == 1)
            {
                pair = ((ulong)nx.C << 32) | ny.C;
                continue;
            }
            Unsafe.Add(ref stackBase, top++) = ((ulong)nx.A << 32) | ny.A;
            if (children == 2)
            {
                pair = ((ulong)nx.B << 32) | ny.B;
                continue;
            }
            Unsafe.Add(ref stackBase, top++) = ((ulong)nx.B << 32) | ny.B;
            pair = ((ulong)nx.C << 32) | ny.C;
            continue;

        next:
            if (top == 0) break;
            pair = Unsafe.Add(ref stackBase, --top);
        }

    done:
        if (pairs.Length > EqualTableKeep)
        {
            t_equalPairs = null;
            t_equalStamps = null;
        }
        if (stack.Length > EqualTableKeep) t_equalStack = null;
        if (!equal) return StructuralMatch.Different;
        return binderDiff ? StructuralMatch.IgnoringBinderInfo : StructuralMatch.Exact;
    }

    private bool StructurallyEqualWalk(ExprId a, ExprId b, bool ignoreBinderInfo = false)
    {
        StructuralMatch match = StructurallyEqualMatch(a, b);
        return match == StructuralMatch.Exact || (ignoreBinderInfo && match == StructuralMatch.IgnoringBinderInfo);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong PairKey(ExprId x, ExprId y) => ((ulong)x.Value << 32) | y.Value;

    // ---- making a term beside one that may already be it ----
    //
    // Each method below makes exactly the term its arguments describe. `like` is only a place to
    // look first: when that node has this kind, this annotation and these very children, it is
    // the term, and its id is the answer. Otherwise the term is made as always. So `like` can
    // choose which of two ids of one term is given, and never which term. Names are hints, as
    // they are for the intern table. Any live id will do for `like`, whatever it holds.

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId AppLike(ExprId like, ExprId fn, ExprId arg)
    {
        ref readonly Node n = ref this[like];
        return n.Tag == ExprKind.App && n.A == fn.Value && n.B == arg.Value ? like : App(fn, arg);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId BinderLike(ExprId like, ExprKind kind, NameId name, ExprId domain, ExprId body, BinderInfo binder)
    {
        ref readonly Node n = ref this[like];
        if (n.Tag == kind && n.Binder == binder && n.A == domain.Value && n.B == body.Value) return like;
        return kind == ExprKind.Lam ? Lam(name, domain, body, binder) : Forall(name, domain, body, binder);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId BVarLike(ExprId like, uint index)
    {
        ref readonly Node n = ref this[like];
        return n.Tag == ExprKind.BVar && n.A == index ? like : BVar(index);
    }

    /// <summary><paramref name="leaf"/>, or <paramref name="like"/> when it is the same leaf.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId LeafLike(ExprId like, ExprId leaf) => SameLeaf(leaf, like) ? like : leaf;

    // The parts of `like`, for making the parts of a term beside them. A node of another kind
    // has no such part and is given itself: it then matches nothing it should not.

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId FnOfLike(ExprId like)
    {
        ref readonly Node n = ref this[like];
        return n.Tag == ExprKind.App ? new ExprId(n.A) : like;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId ArgOfLike(ExprId like)
    {
        ref readonly Node n = ref this[like];
        return n.Tag == ExprKind.App ? new ExprId(n.B) : like;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId DomainOfLike(ExprId like)
    {
        ref readonly Node n = ref this[like];
        return n.Tag is ExprKind.Lam or ExprKind.ForallE ? new ExprId(n.A) : like;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ExprId BodyOfLike(ExprId like)
    {
        ref readonly Node n = ref this[like];
        return n.Tag is ExprKind.Lam or ExprKind.ForallE ? new ExprId(n.B) : like;
    }

    /// <summary>
    /// <paramref name="fn"/> applied to <paramref name="count"/> consecutive variables, the last
    /// of which is <paramref name="last"/> and each one before it one higher.
    /// </summary>
    internal ExprId AppVarsLike(ExprId like, ExprId fn, int count, uint last)
    {
        ExprId at = like;
        int k = 0;
        for (; k < count; k++)
        {
            ref readonly Node n = ref this[at];
            if (n.Tag != ExprKind.App) break;
            ref readonly Node arg = ref this[new ExprId(n.B)];
            if (arg.Tag != ExprKind.BVar || arg.A != last + (uint)k) break;
            at = new ExprId(n.A);
        }
        if (k == count && at == fn) return like;

        for (k = count - 1; k >= 0; k--) fn = App(fn, BVar(last + (uint)k));
        return fn;
    }

    // Open addressing over a power-of-two table. Returns false when the
    // pair was already present under this stamp.
    private static bool RememberPair(ref ulong[] pairs, ref uint[] stamps, uint stamp, ref int remembered, ulong pair)
    {
        uint mask = (uint)pairs.Length - 1;
        uint slot = (uint)((pair * 0x9E3779B97F4A7C15UL) >> 32) & mask;
        while (stamps[slot] == stamp)
        {
            if (pairs[slot] == pair) return false;
            slot = (slot + 1) & mask;
        }
        pairs[slot] = pair;
        stamps[slot] = stamp;
        if (++remembered * 2 > pairs.Length) GrowPairs(ref pairs, ref stamps, stamp);
        return true;
    }

    private static void GrowPairs(ref ulong[] pairs, ref uint[] stamps, uint stamp)
    {
        var nextPairs = new ulong[pairs.Length * 2];
        var nextStamps = new uint[pairs.Length * 2];
        uint mask = (uint)nextPairs.Length - 1;
        for (int i = 0; i < pairs.Length; i++)
        {
            if (stamps[i] != stamp) continue;
            ulong pair = pairs[i];
            uint slot = (uint)((pair * 0x9E3779B97F4A7C15UL) >> 32) & mask;
            while (nextStamps[slot] == stamp) slot = (slot + 1) & mask;
            nextPairs[slot] = pair;
            nextStamps[slot] = stamp;
        }
        pairs = t_equalPairs = nextPairs;
        stamps = t_equalStamps = nextStamps;
    }
#endif

    private ExprId Mk(
        ExprKind tag,
        BinderInfo binder,
        uint a,
        uint b,
        uint c,
        out bool created)
    {
        if (_bulkLoading)
        {
            created = true;
            RequireWritable();
#if DIESIS_V5
            if (tag == ExprKind.Const) NoteBulkConstant(a, (uint)_count);
            else if (tag == ExprKind.Proj) NoteBulkProjection((uint)_count);
#endif
            return AppendNew(tag, binder, a, b, c);
        }

        uint keyC = KeyC(tag, c);
        uint hash = Hash(tag, binder, a, b, keyC);
        ProbeCalls++;

        // A term with a subterm made since the open mark was itself made since then, so it can
        // only be in the scratch table: every term in the main table is older than the mark,
        // and a term is always newer than its subterms. That spares the probe of the large
        // table, a likely cache miss, for most terms made while checking.
        uint slot = 0;
        bool found = false;
        if (_scratchFrom < 0 || (_internCount > 0 && !HasSubtermFrom(tag, a, b, c, (uint)_scratchFrom)))
        {
            slot = Probe(_internSlots, _internMask, _internOrigin, hash, tag, binder, a, b, keyC, out found);
            if (found)
            {
                created = false;
                return new ExprId(_internOrigin + (_internSlots[slot] & _internMask) * TermNodes.Step - TermNodes.Step);
            }
        }

        if (_scratchFrom >= 0)
        {
            if (_scratchSlots.Length == 0) RequireWritable();
            uint scratchSlot = Probe(_scratchSlots, _scratchMask, (uint)_scratchFrom,
                hash, tag, binder, a, b, keyC, out found);
            if (found)
            {
                created = false;
                return new ExprId((uint)_scratchFrom + (_scratchSlots[scratchSlot] & _scratchMask) * TermNodes.Step - TermNodes.Step);
            }

            created = true;
            RequireWritable();

            // The main table must be able to take every scratch entry, should a later mark
            // move them there, so the bound is on the two together.
            if (!InternHasRoom(_scratchCount, _scratchSlots.Length)
                || !InternHasRoom(_internCount + _scratchCount, _maxInternSlots))
                throw InternTableFull();

            ExprId made = AppendNew(tag, binder, a, b, c);
            _scratchSlots[scratchSlot] = Pack(made.Value - (uint)_scratchFrom, hash, _scratchMask);
            _scratchUsed.Add(scratchSlot);
            _scratchCount++;
            if (InternNeedsGrowth(_scratchCount, _scratchSlots.Length, _maxInternSlots))
                ResizeScratch(GrownInternSlots(_scratchSlots.Length));

            return made;
        }

        created = true;
        RequireWritable();
        RequireOwnMainTable();

        // Checked before anything is appended, so that a full table leaves the arena exactly as
        // it was: every id still names its term and every probe still ends.
        if (!InternHasRoom(_internCount, _internSlots.Length))
            throw InternTableFull();

        ExprId id = AppendNew(tag, binder, a, b, c);
        _internSlots[slot] = Pack(id.Value - _internOrigin, hash, _internMask);
        _internCount++;

        // Grow at 70% load; linear probing degrades sharply beyond that.
        if (InternNeedsGrowth(_internCount, _internSlots.Length, _maxInternSlots))
            GrowIntern();

        return id;
    }

    /// <summary>Whether an operand of a node of this kind is a subterm at or after an id.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool HasSubtermFrom(ExprKind tag, uint a, uint b, uint c, uint from) => tag switch
    {
        ExprKind.App or ExprKind.Lam or ExprKind.ForallE => a >= from || b >= from,
        ExprKind.LetE => a >= from || b >= from || c >= from,
        ExprKind.Proj => c >= from,
        _ => false,
    };

    private ExprId AppendNew(ExprKind tag, BinderInfo binder, uint a, uint b, uint c)
    {
        ExprTraits flags;
        uint loose;
        uint maxFVar;
        ulong reads;
        switch (tag)
        {
            case ExprKind.App:
            {
                ref readonly Node fn = ref At(a);
                ref readonly Node arg = ref At(b);
                c = fn.Tag == ExprKind.App ? fn.C : a;
                ExprTraits fnF = fn.Flags;
                ExprTraits argF = arg.Flags;
                flags = fnF | argF;
                loose = Math.Max(fn.LooseBVars, arg.LooseBVars);
                maxFVar = (flags & ExprTraits.HasFVar) == 0 ? 0u : Math.Max(MaxFVarAt(a), MaxFVarAt(b));
                reads = loose == 0u ? 0u : (fn.Reads | arg.Reads);
                break;
            }
            case ExprKind.Lam:
            case ExprKind.ForallE:
            {
                ref readonly Node dom = ref At(a);
                ref readonly Node body = ref At(b);
                ExprTraits domF = dom.Flags;
                ExprTraits bodyF = body.Flags;
                flags = domF | bodyF;
                uint bodyUnder = Under(body.LooseBVars);
                loose = Math.Max(dom.LooseBVars, bodyUnder);
                maxFVar = (flags & ExprTraits.HasFVar) == 0 ? 0u : Math.Max(MaxFVarAt(a), MaxFVarAt(b));
                reads = loose == 0u ? 0u
                    : (dom.Reads | body.ReadsUnder);
                break;
            }
            case ExprKind.LetE:
            {
                ref readonly Node ty = ref At(a);
                ref readonly Node val = ref At(b);
                ref readonly Node body = ref At(c);
                ExprTraits tyF = ty.Flags;
                ExprTraits valF = val.Flags;
                ExprTraits bodyF = body.Flags;
                flags = tyF | valF | bodyF;
                uint bodyUnder = Under(body.LooseBVars);
                loose = Math.Max(Math.Max(ty.LooseBVars, val.LooseBVars), bodyUnder);
                maxFVar = (flags & ExprTraits.HasFVar) == 0 ? 0u
                    : Math.Max(Math.Max(MaxFVarAt(a), MaxFVarAt(b)), MaxFVarAt(c));
                reads = loose == 0u ? 0u
                    : (ty.Reads | val.Reads | body.ReadsUnder);
                break;
            }
            case ExprKind.Proj:
            {
                ref readonly Node v = ref At(c);
                flags = v.Flags;
                loose = v.LooseBVars;
                maxFVar = (flags & ExprTraits.HasFVar) == 0 ? 0u : MaxFVarAt(c);
                reads = loose == 0u ? 0u : v.Reads;
                break;
            }
            case ExprKind.BVar:
                flags = ExprTraits.None;
                loose = a + 1u;
                maxFVar = 0u;
                reads = a < 63u ? 1UL << (int)a : Node.Far;
#if DIESIS_V5
                if (loose >= Node.Most) _longLoose = true;
#endif
                break;
            case ExprKind.FVar:
                flags = ExprTraits.HasFVar;
                loose = 0u;
                maxFVar = a + 1u;
                reads = 0u;
                break;
            case ExprKind.Const:
            {
                ExprTraits f = ExprTraits.None;
                foreach (LevelId level in LevelList((int)b))
                    f |= LevelTraitsOf(level);
                flags = f;
                loose = 0u;
                maxFVar = 0u;
                reads = 0u;
                break;
            }
            case ExprKind.Sort:
                flags = LevelTraitsOf(new LevelId((int)a));
                loose = 0u;
                maxFVar = 0u;
                reads = 0u;
                break;
            case ExprKind.MVar:
                flags = ExprTraits.HasMVar;
                loose = 0u;
                maxFVar = 0u;
                reads = 0u;
                break;
            case ExprKind.Lit:
                flags = ExprTraits.None;
                loose = 0u;
                maxFVar = 0u;
                reads = 0u;
                break;
            default:
                throw new InvalidOperationException($"Unhandled expression kind {tag}.");
        }

        var id = new ExprId((uint)_count);
        // A leaf holds its own number where an application holds its head.
        if (tag <= ExprKind.Const) c = id.Value;
        Append(new Node(tag, binder, flags, loose, reads, a, b, c), maxFVar);
        return id;
    }

    /// <summary>
    /// Finds the slot for a node in one table, either its existing one or the empty slot it
    /// belongs in.
    /// </summary>
#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#endif
    private uint Probe(
        uint[] slots, uint mask, uint origin, uint hash, ExprKind tag, BinderInfo binder, uint a, uint b, uint keyC,
        out bool found)
    {
        uint i = hash & mask;
        ref uint slotsBase = ref MemoryMarshal.GetArrayDataReference(slots);
        uint tagBits = hash & ~mask;
        while (true)
        {
            // Steps, not calls. A call count says how often the table is consulted; a step count
            // says how much work each consultation does, and every step past the first reads a
            // node through two indirections at a random address. Deterministic, so it is immune
            // to the machine noise that makes timing here unusable.
            ProbeSteps++;

            // mask == (uint)slots.Length - 1 (power of two), so i < slots.Length always holds.
            uint entry = Unsafe.Add(ref slotsBase, (nint)i);
            if (entry == 0) { found = false; return i; }

            // Different high bits exclude a match without fetching a node at a random
            // address. Equal bits prove nothing. Only the entire key can give a hit.
            if ((entry & ~mask) == tagBits)
            {
                ref readonly Node n = ref At(origin + (entry & mask) * TermNodes.Step - TermNodes.Step);
                if (n.Tag == tag && n.Binder == binder && n.A == a && n.B == b && KeyC(tag, n.C) == keyC)
                {
                    found = true;
                    return i;
                }
            }

            i = (i + 1) & mask;
        }
    }

    // A table of 2^k slots holds at most 2^k - 1 consecutive ids. They start at zero in
    // the main table and at _scratchFrom in scratch (including on a fork). Thus offset + 1
    // fits in the low k bits and is never zero. Use the other bits for the part of the
    // hash that did not select the home slot. Changing the table size re-packs every entry.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Pack(uint offset, uint hash, uint mask) => (TermNodes.Before(offset) + 1) | (hash & ~mask);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash(ExprKind tag, BinderInfo binder, uint a, uint b, uint c)
    {
#if DIESIS_V5
        // Key equality is still checked in full on every matching fingerprint.
        uint seed = (byte)tag | ((uint)binder << 8);
        return BitOperations.Crc32C(BitOperations.Crc32C(seed, ((ulong)a << 32) | b), c);
#else
        // FNV-1a over the five key fields. Cheap, and the avalanche is good enough that
        // linear probing stays short on the highly repetitive shapes real proof terms have.
        const ulong Prime = 1099511628211UL;
        ulong h = 14695981039346656037UL;
        h = (h ^ (byte)tag) * Prime;
        h = (h ^ (byte)binder) * Prime;
        h = (h ^ a) * Prime;
        h = (h ^ b) * Prime;
        h = (h ^ c) * Prime;
        return (uint)(h ^ (h >> 32));
#endif
    }

    /// <summary>
    /// Rebuilds the intern table containing only the nodes below <paramref name="keep"/>.
    /// </summary>
    /// <remarks>
    /// One pass over the table and one reinsertion per surviving node, independent of how much
    /// scratch is being discarded. The alternative — deleting each scratch entry with a probe and
    /// a backward shift — is cheaper for small scratch and much worse for large.
    /// </remarks>
    private void RebuildInternFrom(int keep)
    {
        RequireOwnMainTable();
        uint start = Math.Min((uint)keep, _internOrigin);
        int keptInterned = (keep - (int)start) / TermNodes.Step;
        int targetSlots = InternSlotsFor(keptInterned);
        if (_internSlots.Length > (long)targetSlots * 4)
        {
            _internSlots = LargePages.Allocate<uint>(targetSlots);
            _internMask = (uint)targetSlots - 1;
            InternResizes++;
        }
        else
        {
            Array.Clear(_internSlots);
        }
        _internCount = 0;

        for (uint id = start; id < (uint)keep; id += TermNodes.Step)
        {
            ref readonly Node n = ref At(id);
            uint hash = HashOf(in n);
            uint j = hash & _internMask;
            while (_internSlots[j] != 0) j = (j + 1) & _internMask;
            _internSlots[j] = Pack(id - _internOrigin, hash, _internMask);
            _internCount++;
        }
    }

    /// <summary>
    /// How many terms the hash-consing table holds, the ones made since an open mark not
    /// counted.
    /// </summary>
    public int InternedTerms => _internCount;

    /// <summary>
    /// The number of terms at which the hash-consing table next grows, or
    /// <see cref="int.MaxValue"/> when it is as large as it can be.
    /// </summary>
    public int InternGrowthPoint
        => _internSlots.Length >= _maxInternSlots
            ? int.MaxValue
            : (int)(((long)_internSlots.Length * 7 + 9) / 10);

    /// <summary>
    /// Makes the hash-consing table large enough for this many terms now, if it is not already.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Left to itself the table doubles each time it is 70% full, and each doubling reads every
    /// term it holds and writes its slot again, both at addresses memory cannot predict; over a
    /// load that is as many slot writes again as the terms themselves cost, and the table is
    /// near its fullest, where probes are longest, for much of the time. A caller that can say
    /// how many terms are coming, as the export reader can from the length of its file, spares
    /// most of that. Reading all of Mathlib took 212 s with doubling and 195 s sized this way:
    /// the table was rebuilt twice instead of sixteen times, and the probe steps fell from
    /// 311 million to 227 million.
    /// </para>
    /// <para>
    /// This changes how large the table is and nothing else: which terms exist and which id
    /// each has do not depend on it. A number that turns out too small costs a later doubling;
    /// one too large costs slots that stay empty.
    /// </para>
    /// </remarks>
    public void ExpectTerms(long terms)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(terms);
        RequireWritable();
        RequireOwnMainTable();

        // The smallest table that holds this many terms without having reached the point at
        // which it would grow: the same rule as InternNeedsGrowth, asked ahead of time.
        int slots = _internSlots.Length;
        while (slots < _maxInternSlots && terms >= ((long)slots * 7 + 9) / 10)
            slots = GrownInternSlots(slots);
        if (slots == _internSlots.Length) return;

        _internSlots = Rehashed(_internSlots, slots, _internOrigin);
        _internMask = (uint)slots - 1;
        InternResizes++;
    }

    private void GrowIntern()
    {
        RequireOwnMainTable();
        _internSlots = Rehashed(_internSlots, GrownInternSlots(_internSlots.Length), _internOrigin);
        _internMask = (uint)_internSlots.Length - 1;
        InternResizes++;
    }

    /// <summary>The entries of a table, placed in a new one of the given size.</summary>
    private uint[] Rehashed(uint[] old, int slots, uint origin = 0)
    {
        uint[] grown = LargePages.Allocate<uint>(slots);
        uint mask = (uint)slots - 1;
        uint oldMask = (uint)old.Length - 1;
        ref uint oldBase = ref MemoryMarshal.GetArrayDataReference(old);
        ref uint grownBase = ref MemoryMarshal.GetArrayDataReference(grown);
        for (int i = 0; i < old.Length; i++)
        {
            uint entry = Unsafe.Add(ref oldBase, i);
            if (entry == 0) continue;

            uint offset = (entry & oldMask) * TermNodes.Step - TermNodes.Step;
            uint hash = HashOf(in At(origin + offset));
            uint j = hash & mask;
            while (Unsafe.Add(ref grownBase, (nint)j) != 0) j = (j + 1) & mask;
            Unsafe.Add(ref grownBase, (nint)j) = Pack(offset, hash, mask);
        }

        return grown;
    }

    /// <summary>
    /// Moves the scratch table's entries into the main table, so that the terms made since the
    /// open mark outlive the next one.
    /// </summary>
    /// <remarks>
    /// Only reached when a mark is taken while another is open and has not been rolled back:
    /// the checker takes one mark per declaration and rolls back to it, and an inductive
    /// declaration, whose terms persist, is checked with no mark open. Room for every entry is
    /// checked before any is moved, so a full table leaves both as they were.
    /// </remarks>
    private void SealScratch()
    {
        RequireOwnMainTable();
        if ((long)_internCount + _scratchCount >= _maxInternSlots - 1)
            throw InternTableFull();

#if DIESIS_V5
        // Size the main table for the whole batch before inserting it. On the
        // first such transfer after an unbudgeted bulk load, allow for generated
        // terms proportional to the export (one per 32 nodes). Delay this estimate
        // until a transfer so read-only consumers pay nothing.
        long expected = _internCount + _scratchCount;
        if (_resourceBudget is null && _internSlots.Length == MinInternSlots)
            expected = Math.Max(expected, _internOrigin / (32 * TermNodes.Step));
        ExpectTerms(expected);
#endif
        uint[] slots = _internSlots;
        uint mask = _internMask;
        ref uint slotsBase = ref MemoryMarshal.GetArrayDataReference(slots);
        uint origin = _internOrigin;
        int internCount = _internCount;
        for (uint id = (uint)_scratchFrom; id < (uint)_count; id += TermNodes.Step)
        {
            ref readonly Node n = ref At(id);
            uint hash = HashOf(in n);
            uint j = hash & mask;
            while (Unsafe.Add(ref slotsBase, (nint)j) != 0) j = (j + 1) & mask;
            Unsafe.Add(ref slotsBase, (nint)j) = Pack(id - origin, hash, mask);
            internCount++;
#if !DIESIS_V5
            if (InternNeedsGrowth(internCount, slots.Length, _maxInternSlots))
            {
                _internCount = internCount;
                GrowIntern();
                slots = _internSlots;
                mask = _internMask;
                slotsBase = ref MemoryMarshal.GetArrayDataReference(slots);
            }
#endif
        }
        _internCount = internCount;

        EmptyScratch();
        // Freeze can seal without opening another mark. Lookups and rollbacks must
        // now treat all the terms just moved as members of the main table.
        _scratchFrom = _count;
    }

    /// <summary>
    /// Forgets every scratch entry, in time proportional to the entries: only the slots in use
    /// are cleared, so a table that one large declaration grew costs the small ones after it
    /// nothing. A rollback that discards more than a quarter of the arena gives the table up,
    /// as it gives up the node blocks.
    /// </summary>
    private void EmptyScratch(bool release = false)
    {
        if (release)
        {
            _scratchSlots = new uint[MinInternSlots];
            _scratchMask = MinInternSlots - 1;
            _scratchUsed.Clear();
            _scratchUsed.TrimExcess();
        }
        else
        {
            foreach (uint used in _scratchUsed) _scratchSlots[used] = 0;
            _scratchUsed.Clear();
        }

        _scratchCount = 0;
    }

    /// <summary>Moves the scratch entries into a table of the given size.</summary>
    private void ResizeScratch(int slots)
    {
        _scratchSlots = Rehashed(_scratchSlots, slots, (uint)_scratchFrom);
        _scratchMask = (uint)slots - 1;
        InternResizes++;
        _scratchUsed.Clear();
        for (int i = 0; i < _scratchSlots.Length; i++)
            if (_scratchSlots[i] != 0) _scratchUsed.Add((uint)i);
    }

    /// <summary>
    /// Computes cached flags and the loose-bvar range in O(1) from already-built children.
    /// </summary>
    /// <summary>
    /// One past the largest free-variable id in a subtree, or zero when it holds none.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Kept in a parallel array rather than in <see cref="Node"/>, deliberately. Node is exactly
    /// twenty-four bytes and pointer-free, which is the property the whole arena design rests on and
    /// which a test asserts; a fourth <c>uint</c> would break it. Four bytes a node alongside is
    /// about 25 MB at this scale.
    /// </para>
    /// <para>
    /// It exists for abstraction. The skip test there was <c>!HasFVar</c>, which cannot tell
    /// <i>which</i> variables a subterm holds, so a term mentioning any free variable was walked
    /// in full even when it mentioned none of the targets. Measured over the corpus that walk was
    /// 6,909,480,938 nodes for 2,028,281 rewrites — **0.03% productive**. Free variables are
    /// numbered in the order binders are entered and abstraction always targets the most recently
    /// pushed ones, so "the largest id in here is older than the oldest target" rejects almost
    /// every subtree outright.
    /// </para>
    /// </remarks>
    public uint MaxFVarPlus1(ExprId e)
    {
        uint v = e.Value;
        if (v >= (uint)_count)
            throw new ArgumentOutOfRangeException(nameof(e), v, "ExprId is not in this arena.");
        return MaxFVarAt(v);
    }

    private uint DeriveMaxFVar(ExprKind tag, uint a, uint b, uint c) => tag switch
    {
        ExprKind.FVar => a + 1,
        ExprKind.App => Math.Max(MaxFVarAt(a), MaxFVarAt(b)),
        ExprKind.Lam or ExprKind.ForallE => Math.Max(MaxFVarAt(a), MaxFVarAt(b)),
        ExprKind.LetE => Math.Max(Math.Max(MaxFVarAt(a), MaxFVarAt(b)), MaxFVarAt(c)),
        ExprKind.Proj => MaxFVarAt(c),
        _ => 0u,
    };

    private (ExprTraits Flags, uint Loose) Derive(ExprKind tag, uint a, uint b, ref uint c)
    {
        switch (tag)
        {
            case ExprKind.BVar:
                return (ExprTraits.None, a + 1);

            case ExprKind.FVar:
                return (ExprTraits.HasFVar, 0);

            case ExprKind.MVar:
                return (ExprTraits.HasMVar, 0);

            case ExprKind.Lit:
                return (ExprTraits.None, 0);

            case ExprKind.Sort:
                return (LevelTraitsOf(new LevelId((int)a)), 0);

            case ExprKind.Const:
            {
                ExprTraits f = ExprTraits.None;
                foreach (LevelId level in LevelList((int)b))
                    f |= LevelTraitsOf(level);
                return (f, 0);
            }

            case ExprKind.App:
            {
                ref readonly Node fn = ref At(a);
                ref readonly Node arg = ref At(b);
                c = fn.Tag == ExprKind.App ? fn.C : a;
                return (fn.Flags | arg.Flags, Math.Max(fn.LooseBVars, arg.LooseBVars));
            }

            case ExprKind.Lam:
            case ExprKind.ForallE:
            {
                ref readonly Node dom = ref At(a);
                ref readonly Node body = ref At(b);
                return (dom.Flags | body.Flags, Math.Max(dom.LooseBVars, Under(body.LooseBVars)));
            }

            case ExprKind.LetE:
            {
                ref readonly Node ty = ref At(a);
                ref readonly Node val = ref At(b);
                ref readonly Node body = ref At(c);
                uint loose = Math.Max(Math.Max(ty.LooseBVars, val.LooseBVars), Under(body.LooseBVars));
                return (ty.Flags | val.Flags | body.Flags, loose);
            }

            case ExprKind.Proj:
            {
                ref readonly Node v = ref At(c);
                return (v.Flags, v.LooseBVars);
            }

            default:
                throw new InvalidOperationException($"Unhandled expression kind {tag}.");
        }
    }

    /// <summary>Entering a binder discharges de Bruijn index 0.</summary>
    private static uint Under(uint loose) => loose == 0 ? 0 : loose - 1;

    private ExprTraits LevelTraitsOf(LevelId l)
    {
        LevelTraits lf = _levels.Flags(l);
        ExprTraits f = ExprTraits.None;
        if ((lf & LevelTraits.HasParam) != 0) f |= ExprTraits.HasLevelParam;
        if ((lf & LevelTraits.HasMVar) != 0) f |= ExprTraits.HasLevelMVar;
        return f;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly Node At(uint raw)
    {
        if (raw >= (uint)_count || !TermNodes.Begins(raw))
            throw new ArgumentOutOfRangeException(nameof(raw), raw, "Child ExprId is not in this arena.");
        return ref this[new ExprId(raw)];
    }

    private uint MaxFVarAt(uint raw)
    {
        uint[]? block = _maxFVarBlocks[raw >> _blockShift];
        return block is null ? 0u : block[raw & _blockMask];
    }

    // Every number and the one after it stay below 2^31: the bit above marks terms in several tables.
    private const int LastNumber = int.MaxValue - TermNodes.Spill;

    /// <summary>How many blocks an arena and its forks may fill. Tests set a small number.</summary>
    internal int MostBlocks { get; set; }

    private ArenaCapacityException NumbersUsedUp()
        => new(
            $"The term arena holds {Count:N0} terms and has no numbers left for more.",
            (long)_count * TermNodes.UnitBytes,
            ((long)MostBlocks << _blockShift) * TermNodes.UnitBytes);

    private int ActiveBlockCount()
    {
        int blocks = BlocksFor(_count);
        int loaded = _loaded.Length >> _blockShift;
#if DIESIS_V5
        if (_bulkContiguous is not null)
        {
            int contigActive = Math.Min(blocks, _bulkContiguousBlocks);
            int total = contigActive;
            for (int i = contigActive; i < blocks; i++)
                if (_blocks[i] is not null) total++;
            return total;
        }
#endif
        int active = loaded;
        for (int i = loaded; i < blocks; i++)
            if (_blocks[i] is not null) active++;
        return active;
    }

    private int ActiveMaxFVarBlockCount()
    {
        int blocks = BlocksFor(_count);
        int active = 0;
        for (int i = 0; i < blocks; i++)
            if (_maxFVarBlocks[i] is not null) active++;
        return active;
    }

    private static long EstimateDictionaryBytes(int capacity, int entryBytes)
        => checked((long)capacity * (entryBytes + DictionaryBucketBytes));

    private const int MinInternSlots = 1 << 12;

    /// <summary>
    /// The most slots the intern table can have: a real bound of the runtime, not a choice.
    /// </summary>
    /// <remarks>
    /// The table is one array addressed through a power-of-two mask, so its size is a power of
    /// two, and the largest power of two that is a legal .NET array length is 2^30
    /// (<see cref="Array.MaxLength"/> is 2^31 - 57). One slot always stays empty, so the arena
    /// holds at most 2^30 - 1 distinct terms; beyond 70% of this size the table keeps filling
    /// rather than growing. Going further would take a table that is not one power-of-two
    /// array, at a cost on the hottest path in the kernel.
    /// </remarks>
    internal static int MaxInternSlots { get; } = 1 << BitOperations.Log2((uint)Array.MaxLength);

    /// <summary>
    /// Whether a table of <paramref name="slots"/> holding <paramref name="count"/> entries must
    /// double. Never for the largest table, which can only fill.
    /// </summary>
    /// <remarks>
    /// In 64-bit arithmetic. The rule was once computed in <c>int</c>, where <c>count * 10</c>
    /// overflows past 214,748,364 entries: a table of 2^29 slots then never reached its growth
    /// point and filled until a probe found no empty slot and never returned.
    /// </remarks>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool InternNeedsGrowth(int count, int slots, int maxSlots)
        => slots < maxSlots && (long)count * 10 >= (long)slots * 7;

    /// <summary>The next size of a table that <see cref="InternNeedsGrowth"/> says must grow.</summary>
    internal static int GrownInternSlots(int slots) => checked(slots * 2);

    /// <summary>
    /// Whether one more entry fits in a table of <paramref name="slots"/> holding
    /// <paramref name="count"/>: it must leave a slot empty, or a probe for a term the table
    /// does not hold would never end.
    /// </summary>
    internal static bool InternHasRoom(int count, int slots) => count < slots - 1;

    internal bool HasInternRoom => InternHasRoom(_internCount + _scratchCount, _maxInternSlots);

    internal ArenaCapacityException CreateArenaCapacityException() => InternTableFull();

    private ArenaCapacityException InternTableFull()
        => new(
            $"The term arena holds {_internCount:N0} distinct terms and its hash-consing table cannot grow past " +
            $"{_internSlots.Length:N0} slots, the largest power-of-two array the runtime allows.",
            (long)_internSlots.Length * UIntBytes,
            (long)_maxInternSlots * UIntBytes);

    private int InternSlotsFor(int nodes)
    {
        long wanted = Math.Max(MinInternSlots, (long)Math.Ceiling(nodes / 0.7) + 1);
        int slots = MinInternSlots;
        while (slots < wanted && slots < _maxInternSlots) slots <<= 1;
        return slots;
    }

    // ---- checkpoint and rollback -----------------------------------------

    /// <summary>A position in every append-only structure the arena owns.</summary>
    public readonly record struct ArenaMark(int Nodes, int Literals, int LevelLists, int LevelPool);

    /// <summary>Records the current position, for a later <see cref="RollbackTo"/>.</summary>
    /// <remarks>
    /// Opens the scratch table from here, first moving into the main table whatever an earlier
    /// mark left in it.
    /// </remarks>
    public ArenaMark Mark()
    {
        RequireWritable();
        if (_bulkLoading)
            throw new InvalidOperationException("Cannot take a mark while bulk loading is active.");
        if (_scratchFrom >= 0 && _scratchCount > 0)
        {
            if (_isBranch) return new(Count, LiteralCount, LevelListCount, LevelPoolCount);
            SealScratch();
        }
        _scratchFrom = _count;
        return new(Count, LiteralCount, LevelListCount, LevelPoolCount);
    }

    /// <summary>Records the current position for work that ends with a rollback to it.</summary>
    /// <remarks>
    /// Like <see cref="Mark"/>, but a fork that has made terms can take one too. It has no main table
    /// of its own to move them into, so they stay in the scratch table, and the rollback takes the
    /// later entries out one by one.
    /// </remarks>
    internal ArenaMark MarkForARollback()
    {
        if (_forkBase < 0 || _scratchCount == 0) return Mark();
        RequireWritable();
        return new(Count, LiteralCount, LevelListCount, LevelPoolCount);
    }

    /// <summary>Where each rollback so far cut the arena back to.</summary>
    /// <remarks>
    /// One int per rollback — 232 KB across all of `Init` — kept so that a
    /// <see cref="TermRef"/> can answer whether the term it names survived. Nothing else needs
    /// it, and it is never consulted on a hot path.
    /// </remarks>
    private readonly List<int> _rollbackMarks = [];

    /// <summary>How many rollbacks this arena has performed.</summary>
    /// <remarks>
    /// The unit a <see cref="TermRef"/> records at capture. It is not a version of the arena's
    /// contents — appending nodes does not change it — because appending cannot invalidate an
    /// existing id. Only rollback can.
    /// </remarks>
    public int Epoch => _rollbackMarks.Count;

    /// <summary>
    /// Whether an id captured at <paramref name="epoch"/> still names the term it named then.
    /// </summary>
    /// <remarks>
    /// A rollback discards ids at or above its mark. So the id is live unless some rollback
    /// performed since the capture cut back to at or below it. The scan is over rollbacks since
    /// the capture, which is unbounded in principle and irrelevant in practice: a TermRef is read
    /// by diagnostics, not by reduction, and the whole of `Init` is 58,000 int comparisons.
    ///
    /// Checking <see cref="Count"/> alone would not do. It catches an id past the end — the way
    /// this bug announced itself the one time it was lucky — but says nothing about an id that
    /// was rolled back and has since been overwritten by an unrelated term, which is the case
    /// that matters and the case that is silent.
    /// </remarks>
    /// <summary>
    /// Whether a term was made since the open mark, and so goes when the arena rolls back to it.
    /// </summary>
    public bool IsScratch(ExprId id) => _scratchFrom >= 0 && id.Value >= (uint)_scratchFrom;

    /// <summary>Where the open mark is: the first id that is scratch. Negative when no mark is open.</summary>
    public int ScratchStart => _scratchFrom;

    /// <summary>
    /// The first id that some rollback since <paramref name="epoch"/> discarded. Every smaller
    /// id still names the term it named then, exactly as <see cref="IsLive"/> answers for it.
    /// </summary>
    public int LiveBelow(int epoch)
    {
        if (epoch < 0 || epoch > _rollbackMarks.Count)
            throw new ArgumentOutOfRangeException(nameof(epoch), "Epoch is not one this arena issued.");

        int limit = _count;
        for (int e = epoch; e < _rollbackMarks.Count; e++)
            if (_rollbackMarks[e] < limit) limit = _rollbackMarks[e];

        return limit;
    }

    public bool IsLive(ExprId id, int epoch)
    {
        if (id.Value >= (uint)_count) return false;
        if (epoch < 0 || epoch > _rollbackMarks.Count)
            throw new ArgumentOutOfRangeException(nameof(epoch), "Epoch is not one this arena issued.");

        for (int e = epoch; e < _rollbackMarks.Count; e++)
            if ((uint)_rollbackMarks[e] <= id.Value) return false;

        return true;
    }

    /// <summary>
    /// Discards everything created since a mark.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Checking a declaration creates terms that are garbage the moment it is accepted — every
    /// intermediate step of every reduction. On `Init` that is 337 million of the arena's 344
    /// million nodes, a 55x growth over what was loaded, and it is why peak memory is 10.7 GB.
    /// </para>
    /// <para>
    /// <b>The caller is responsible for there being no surviving references.</b> An
    /// <see cref="ExprId"/> held past a rollback does not dangle into empty space — the ids are
    /// reused, so it silently becomes a different term. Any cache keyed by or storing ExprIds
    /// must be cleared in the same breath, and anything created since the mark that must
    /// survive — a generated recursor type — has to be rebuilt after it rather than kept.
    /// </para>
    /// <para>
    /// Anything that deliberately outlives a declaration, such as a diagnostic, should hold a
    /// <see cref="TermRef"/> rather than an <see cref="ExprId"/>. That moves the obligation from
    /// this method's callers, who have to remember, to the reference itself, which cannot forget.
    /// </para>
    /// </remarks>
    public void RollbackTo(ArenaMark mark)
    {
        if ((uint)mark.Nodes > (uint)Count || mark.Literals > LiteralCount
            || mark.LevelLists > LevelListCount || mark.LevelPool > LevelPoolCount)
            throw new ArgumentOutOfRangeException(nameof(mark), "Mark is ahead of the arena.");
        int keep = mark.Nodes * TermNodes.Step;
        RequireWritable();
        if (keep < _forkBase || mark.Literals < _forkLiterals || mark.LevelLists < _forkLevelLists
            || mark.LevelPool < _forkLevelPool)
            throw new ArgumentOutOfRangeException(nameof(mark),
                "A forked arena cannot roll back into the arena it was forked from.");

#if DIESIS_V5
        if (_bulkLevels is not null && mark.LevelLists < LevelListCount)
            Array.Clear(_bulkLevels);
        // A loaded term may go, and another take its id with a constant that was first seen later.
        if (_bulkLoading || (uint)keep < _internOrigin) ForgetFirstConstants();
        StopFollower();
#endif
        if (keep < _loaded.Length) RestoreLoadedBlocks(keep);

        // Intern entries first, while the nodes they describe can still be read. Hash-consing
        // guarantees each node owns exactly one slot: a term structurally equal to an earlier
        // one was never appended in the first place.
        //
        // Two ways to do it, and which is cheaper depends on the declaration. Deleting entry by
        // entry costs a probe and a backward shift per scratch node, so it wins when the scratch
        // is small — which is the common case at a few thousand nodes. Rebuilding the table from
        // the surviving prefix costs one pass over the whole table regardless, so it wins when a
        // declaration produced scratch on the order of the library itself. A profiler put
        // RollbackTo at 15% of real work, nearly all of it in the heavy declarations, which is
        // what the second path is for.
        //
        // The terms made since the open mark are in the scratch table, and emptying it discards
        // them all at once. Only terms below the open mark, which a rollback to an older mark
        // also discards, are in the main table and need the two ways above.
        int scratch = _count - keep;
        bool largeRollback = scratch > keep / 4;
        int scratchFrom = _scratchFrom;
        int mainEnd = scratchFrom >= 0 ? scratchFrom : _count;

        if (scratchFrom >= 0)
        {
            if (keep <= scratchFrom)
            {
                EmptyScratch(release: largeRollback);
            }
            else
            {
                for (uint id = (uint)keep; id < (uint)_count; id += TermNodes.Step)
                    if (RemoveEntry(_scratchSlots, _scratchMask, id, (uint)scratchFrom)) _scratchCount--;
                ResizeScratch(_scratchSlots.Length);
            }
        }

        int mainDiscarded = mainEnd - keep;
        if (keep <= (int)_internOrigin)
        {
            if (_internCount > 0)
            {
                Array.Clear(_internSlots);
                _internCount = 0;
            }
            _internOrigin = (uint)keep;
        }
        else if (mainDiscarded > (keep - (int)_internOrigin) / 4)
        {
            RebuildInternFrom(keep);
        }
        else
        {
            for (uint id = (uint)keep; id < (uint)mainEnd; id += TermNodes.Step)
                if (RemoveEntry(_internSlots, _internMask, id, _internOrigin)) _internCount--;
        }

        while (_letNames.Count > 0 && _letNames[^1].Term >= (uint)keep) _letNames.RemoveAt(_letNames.Count - 1);

        if (scratchFrom >= 0) _scratchFrom = Math.Min(scratchFrom, keep);

        _rollbackMarks.Add(keep);

        int oldCount = _count;
        _count = keep;
        if (_count < _loaded.Length)
        {
            SetLoaded([]);
#if DIESIS_V5
            _compacted = false;
#endif
        }

        // Take out whole blocks that are now entirely past the mark, and keep them in reserve
        // for the nodes made next. Most declarations do not fill a block, so this is usually a
        // no-op.
        //
        // How many are kept: as many as this rollback took out, or three quarters of what was
        // allowed before if that is more. A run of declarations fills a few blocks and the
        // next run fills about as many, so what one rollback takes out the following period
        // puts back in; keeping a single block, as was done before, had a Mathlib check
        // allocate 535 blocks of 5 MB that it then dropped, garbage that waited for a full
        // collection, where it now allocates none after the first few. And a declaration that
        // fills hundreds of blocks does not leave them in reserve for good: with each later
        // rollback that takes blocks out a quarter of the allowance goes, down to what those
        // rollbacks need.
        int liveBlocks = BlocksFor(_count);
        int hadBlocks = BlocksFor(oldCount);
        if (_bulkLoading)
        {
            _bulkCurBlock = -1;
            _bulkCurNodes = null;
        }
        int released = 0;
        for (int b = liveBlocks; b < hadBlocks && b < _blocks.Length; b++)
        {
            TermUnit[]? nodes = _blocks[b];
            uint[]? maxFVar = _maxFVarBlocks[b];
            _blocks[b] = null!;
            _maxFVarBlocks[b] = null;
            if (nodes is null) continue; // Discarded part of the contiguous prefix.
            _spareNodes.Push(nodes);
            if (maxFVar is not null) _spareMaxFVar.Push(maxFVar);
            released++;
        }

        if (released > 0)
        {
            _spareAllowance = Math.Max(released, _spareAllowance - _spareAllowance / 4);
            while (_spareNodes.Count > _spareAllowance) _spareNodes.Pop();
            while (_spareMaxFVar.Count > _spareAllowance) _spareMaxFVar.Pop();
        }

        // Indices into this arena's own tables: for a fork, the mark counts from what it
        // started with, which the test above keeps it from going below.
        int keptLiterals = mark.Literals - _forkLiterals;
        for (int i = keptLiterals; i < _literals.Count; i++)
        {
            LiteralValue v = _literals[i];
            _literalIntern.Remove(new LiteralKey(in v));
        }
        _literals.RemoveRange(keptLiterals, _literals.Count - keptLiterals);

        int keptLevelLists = mark.LevelLists - _forkLevelLists;
        int keptLevelPool = mark.LevelPool - _forkLevelPool;
        for (int i = _levelListsUsed - 1; i >= keptLevelLists; i--) ForgetLevelList(i);
        _levelListsUsed = keptLevelLists;
        _levelPoolUsed = keptLevelPool;
        SyncLowLevelLists();

        if (largeRollback)
        {
            TrimSideTables();
            SyncLowLevelLists();
        }
    }

    /// <summary>
    /// Returns append-only side tables to a bounded capacity after a large rollback.
    /// </summary>
    /// <remarks>
    /// <see cref="List{T}.TrimExcess"/> and dictionary trimming are deliberately skipped for
    /// small declarations: the normal path keeps its existing capacity and allocation profile.
    /// A four-times hysteresis threshold prevents repeated grow/trim churn when a workload
    /// oscillates near one high-water mark.
    /// </remarks>
    private void TrimSideTables()
    {
        if (IsOversized(_levelPool.Length, _levelPoolUsed)) Array.Resize(ref _levelPool, _levelPoolUsed);
        if (IsOversized(_levelLists.Length, _levelListsUsed)) Array.Resize(ref _levelLists, _levelListsUsed);
        if (IsOversized(_literals.Capacity, _literals.Count)) _literals.TrimExcess();
        if (IsOversized(_letNames.Capacity, _letNames.Count)) _letNames.TrimExcess();
        // The table is at least twice as long as the lists are many, so it gets twice the margin.
        if (IsOversized(_levelListSlots.Length / 2, Math.Max(128, _levelListsUsed)))
            _levelListSlots = LevelListTable((int)BitOperations.RoundUpToPowerOf2(2u * (uint)Math.Max(128, _levelListsUsed)));
        if (IsOversized(_literalIntern.EnsureCapacity(0), _literalIntern.Count)) _literalIntern.TrimExcess();
    }

    private static bool IsOversized(int capacity, int count)
        => capacity > Math.Max(16, count > int.MaxValue / 4 ? int.MaxValue : count * 4);

    /// <summary>
    /// Removes one entry from the open-addressed table, closing the gap behind it.
    /// </summary>
    /// <remarks>
    /// Knuth 6.4 algorithm R. Linear probing cannot simply blank a slot: any entry that probed
    /// past it would become unreachable, and the arena would then mint a second node for a term
    /// it already holds — which breaks the invariant the whole design rests on, that physical
    /// equality is alpha-equality. Tombstones would avoid that but accumulate forever, and this
    /// runs once per scratch node.
    /// </remarks>
    private void DeleteSlot(uint[] slots, uint mask, uint slot, uint origin)
    {
        slots[slot] = 0;

        uint i = slot;
        uint j = slot;
        while (true)
        {
            j = (j + 1) & mask;
            uint entry = slots[j];
            if (entry == 0) return;

            ref readonly Node n = ref At(origin + (entry & mask) * TermNodes.Step - TermNodes.Step);
            uint k = HashOf(in n) & mask;

            // Leave the entry alone when its home position lies cyclically in (i, j]: moving it
            // back to i would put it before its own hash slot, where no probe would find it.
            bool inRange = i < j ? (i < k && k <= j) : (i < k || k <= j);
            if (inRange) continue;

            slots[i] = entry;
            slots[j] = 0;
            i = j;
        }
    }

    /// <summary>Deletes the entry for one node from one table; false when it holds none.</summary>
    /// <remarks>
    /// The low bits identify the node within this table. A content probe
    /// would also read every node it passes, each at a random address.
    /// </remarks>
    private bool RemoveEntry(uint[] slots, uint mask, uint id, uint origin = 0)
    {
        uint slot = HashOf(in At(id)) & mask;
        uint entry;
        while (((entry = slots[slot]) & mask) != TermNodes.Before(id - origin) + 1 && entry != 0)
            slot = (slot + 1) & mask;
        if (entry == 0) return false;

        DeleteSlot(slots, mask, slot, origin);
        return true;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#endif
    private void Append(Node node, uint maxFVar)
    {
#if DIESIS_V5
        // Nearly every node made while checking goes into a block that exists and needs no
        // entry in the side array: it holds no free variable. Outside a bulk load there is no
        // contiguous storage.
        int count = _count;
        int target = count >> _blockShift;
        TermUnit[][] blocks = _blocks;
        if (!_bulkLoading && maxFVar == 0
            && (uint)target < (uint)blocks.Length && blocks[target] is { } nodes)
        {
            uint at = (uint)count & _blockMask;
            TermNodes.At(nodes, at) = node;
            if (_maxFVarBlocks[target] is { } bounds) bounds[at] = 0u;
            _count = count + TermNodes.Step;
            if (_resourceBudget is not null) CheckArenaBudget();
            return;
        }

        AppendSlow(node, maxFVar);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AppendSlow(Node node, uint maxFVar)
    {
#endif
        // No block is made past MostBlocks, so _count stays below 2^31 and neither the count nor
        // the doubling of the block directory can overflow.
        int block = _count >> _blockShift;
        if (block >= _blocks.Length)
        {
            Array.Resize(ref _blocks, _blocks.Length * 2);
            Array.Resize(ref _maxFVarBlocks, _maxFVarBlocks.Length * 2);
        }

        // Counted: rollback releases blocks past the mark, so a workload that repeatedly crosses
        // a block boundary and rolls back would reallocate a 1.3 MB array each time.
#if DIESIS_V5
        bool inContig = _bulkContiguous is not null && block < _bulkContiguousBlocks;
        if (!inContig && _blocks[block] is null)
#else
        if (_blocks[block] is null)
#endif
        {
            if (block >= MostBlocks) throw NumbersUsedUp();
            if (_spareNodes.TryPop(out TermUnit[]? spare))
            {
                _blocks[block] = spare;
                BlocksReused++;
            }
            else
            {
                BlocksAllocated++;
#if DIESIS_V5
                _blocks[block] = LargePages.AllocateUninitialized<TermUnit>(_blockSize + TermNodes.Spill);
#else
                _blocks[block] = LargePages.Allocate<TermUnit>(_blockSize + TermNodes.Spill);
#endif
            }
        }

        // A block without a free-variable array reads zero for every node, so a node with none
        // needs nothing written. The first node with one gives the block its array, which must
        // then read zero for the nodes already in it: a reused array still holds the values of
        // the terms rolled back from it, so the part below this node is cleared. The part from
        // here on is written as nodes are appended.
        uint[]? maxFVars = _maxFVarBlocks[block];
        if (maxFVars is null && maxFVar != 0)
        {
            if (_spareMaxFVar.TryPop(out uint[]? spareBounds))
            {
                maxFVars = spareBounds;
                Array.Clear(maxFVars, 0, (int)((uint)_count & _blockMask));
            }
            else
            {
                maxFVars = new uint[_blockSize];
            }

            _maxFVarBlocks[block] = maxFVars;
        }

        uint offset = (uint)_count & _blockMask;
#if DIESIS_V5
        if (inContig) TermNodes.At(_bulkContiguous!, (uint)_count) = node;
        else TermNodes.At(_blocks[block], offset) = node;
#else
        TermNodes.At(_blocks[block], offset) = node;
#endif
        if (maxFVars is not null) maxFVars[offset] = maxFVar;
        _count += TermNodes.Step;

        if (_resourceBudget is not null) CheckArenaBudget();
    }

    // Asked of a caller's budget once every ResourceCheckInterval appended nodes.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckArenaBudget()
    {
        if (--_resourceCheckCountdown <= 0)
        {
            _resourceCheckCountdown = ResourceCheckInterval;
            _resourceBudget!.Check("arena", Count);
        }
    }

    // ---- level lists -----------------------------------------------------

    // The table of level lists. A slot is zero when free, and otherwise the hash of its list in
    // the high half and one more than the list's index in this arena in the low half. Probing is
    // linear and at most half the slots are taken. A hash only picks where to look: a list is
    // found by comparing its universes.
    //
    // Lists are entered in the order of their index, and entered again in that order when the
    // table grows. So the slot of the newest list is one that no other list was led past, and
    // taking back the newest lists, newest first, leaves the table as it was before them.
    private static readonly ulong[] NoLevelListSlots = new ulong[1];

    private static uint HashLevelList(ReadOnlySpan<LevelId> levels)
    {
        uint h = (uint)levels.Length;
        for (int i = 0; i < levels.Length; i++)
            h = unchecked((BitOperations.RotateLeft(h, 5) ^ (uint)levels[i].Value) * 0x9E3779B1u);
        return h ^ (h >> 15);
    }

    private static bool TryFindLevelList(
        ulong[] slots, ulong[] lists, LevelId[] pool, ReadOnlySpan<LevelId> levels, uint hash, out uint index)
    {
        uint mask = (uint)slots.Length - 1u;
        for (uint at = hash & mask; ; at = (at + 1u) & mask)
        {
            ulong slot = slots[at];
            if (slot == 0)
            {
                index = 0;
                return false;
            }
            if ((uint)(slot >> 32) != hash) continue;
            index = (uint)slot - 1u;
            ulong range = lists[index];
            if ((int)(range >> 32) != levels.Length) continue;
            var found = new ReadOnlySpan<LevelId>(pool, (int)(uint)range, levels.Length);
            int i = 0;
            while (i < levels.Length && found[i] == levels[i]) i++;
            if (i == levels.Length) return true;
        }
    }

    private static void EnterLevelList(ulong[] slots, uint hash, int index)
    {
        uint mask = (uint)slots.Length - 1u;
        uint at = hash & mask;
        while (slots[at] != 0) at = (at + 1u) & mask;
        slots[at] = ((ulong)hash << 32) | ((uint)index + 1u);
    }

    /// <summary>Takes back the newest level list of this arena, which is still in the pool.</summary>
    private void ForgetLevelList(int index)
    {
        ulong range = _levelLists[index];
        uint hash = HashLevelList(new ReadOnlySpan<LevelId>(_levelPool, (int)(uint)range, (int)(range >> 32)));
        ulong[] slots = _levelListSlots;
        uint mask = (uint)slots.Length - 1u;
        ulong entry = ((ulong)hash << 32) | ((uint)index + 1u);
        // The empty list is in no slot.
        for (uint at = hash & mask; slots[at] != 0; at = (at + 1u) & mask)
        {
            if (slots[at] != entry) continue;
            slots[at] = 0;
            return;
        }
    }

    /// <summary>A table of the given size with the level lists of this arena, in order.</summary>
    private ulong[] LevelListTable(int size)
    {
        var slots = new ulong[size];
        for (int i = 0; i < _levelListsUsed; i++)
        {
            ulong range = _levelLists[i];
            if (range >> 32 == 0) continue;
            EnterLevelList(slots,
                HashLevelList(new ReadOnlySpan<LevelId>(_levelPool, (int)(uint)range, (int)(range >> 32))), i);
        }
        return slots;
    }

    private void GrowLevelListTable()
    {
        const int Largest = 1 << 30;
        int size = _levelListSlots.Length;
        if (size < Largest) _levelListSlots = LevelListTable(size == 1 ? 256 : size < 4096 ? size * 4 : size * 2);
        else if (_levelListsUsed >= size - 1)
            throw new ArenaCapacityException(
                $"The term arena's table of universe lists holds {_levelListsUsed:N0} entries and cannot take more.",
                (long)size * sizeof(ulong),
                (long)Largest * sizeof(ulong));
    }

    [MethodImpl(NativeCode.Inline)]
    private uint InternLevelList(ReadOnlySpan<LevelId> levels)
    {
        if (levels.Length == 0) return 0;

        // Counted so diagnostics can distinguish the universe-level path from monomorphic
        // constants. Hits compare the caller's span directly and allocate nothing.
        InternLevelListCalls++;

        uint hash = HashLevelList(levels);
        if (_baseLevelListSlots is not null
            && TryFindLevelList(_baseLevelListSlots, _baseLevelLists!, _baseLevelPool!, levels, hash, out uint shared))
            return shared;
        if (TryFindLevelList(_levelListSlots, _levelLists, _levelPool, levels, hash, out uint existing))
            return (uint)_forkLevelLists + existing;

        RequireWritable();

        // The pool is an array, which holds at most Array.MaxLength elements: a bound of the runtime.
        // Checked here so that reaching it is a declined declaration, not an exception from the copy.
        if (levels.Length > Array.MaxLength - _levelPoolUsed)
            throw new ArenaCapacityException(
                $"The term arena's pool of universe arguments holds {_levelPoolUsed:N0} entries and cannot take " +
                $"{levels.Length} more: a .NET array holds at most {Array.MaxLength:N0}.",
                (long)_levelPoolUsed * sizeof(int),
                (long)Array.MaxLength * sizeof(int));

        // Everything that can fail comes before the list is entered.
        if (2L * _levelListsUsed + 2 > _levelListSlots.Length) GrowLevelListTable();
        var idx = (uint)LevelListCount;
        AppendLevelList(levels);
        EnterLevelList(_levelListSlots, hash, _levelListsUsed - 1);
        return idx;
    }

    private void AppendLevelList(ReadOnlySpan<LevelId> levels)
    {
        int start = _levelPoolUsed;
        int end = start + levels.Length;
        if (end > _levelPool.Length) Array.Resize(ref _levelPool, Grown(_levelPool.Length, end));
        if (_levelListsUsed == _levelLists.Length)
            Array.Resize(ref _levelLists, Grown(_levelLists.Length, _levelListsUsed + 1));
        levels.CopyWords(_levelPool.AsSpan(start));
        _levelLists[_levelListsUsed++] = (uint)start | ((ulong)levels.Length << 32);
        _levelPoolUsed = end;
        SyncLowLevelLists();
    }

    // The next size of a side array: double, from four, and at least what is asked for.
    private static int Grown(int length, int needed)
        => (int)Math.Max(needed, Math.Min(Array.MaxLength, length == 0 ? 4L : 2L * length));
}
