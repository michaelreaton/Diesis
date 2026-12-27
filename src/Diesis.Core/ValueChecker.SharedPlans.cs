// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;

namespace Diesis;

internal sealed partial class ValueChecker
{
    /// <summary>What the checkers of one file compile from its loaded terms.</summary>
    private sealed class SharedCode(TermUnit[] terms)
    {
        private static readonly ConditionalWeakTable<TermUnit[], SharedCode> Files = new();

        internal static SharedCode For(TermUnit[] terms) => Files.GetValue(terms, static t => new SharedCode(t));

        internal TermUnit[] Terms { get; } = terms;
        internal CodeStore<TeleOp> Plans { get; } = new(terms.Length / TermNodes.Step);
        internal CodeStore<TelePatNode> Patterns { get; } = new(terms.Length / TermNodes.Step);
    }

    /// <summary>
    /// Compiled code of the loaded terms of one file, for all checkers of that file.
    /// </summary>
    /// <remarks>
    /// <para>
    /// A plan or a pattern is a function of the syntax below its root and of nothing else: not of
    /// the checker that compiles it, the declaration it checks, its scope or its universe
    /// parameters. The terms of a loaded array are never written again, and all below a loaded
    /// term are loaded. So each worker would compile the same code. The first one leaves it here,
    /// a refusal included, and the others copy it into tables of their own.
    /// </para>
    /// <para>
    /// The store belongs to one array, not to an arena, and only forks use it. The parent of a fork
    /// is frozen, and a fork takes back none of its terms. An arena that does take back a loaded
    /// term drops the array for good, and a checker looks here only for terms of the array that
    /// its arena has at that moment.
    /// </para>
    /// <para>
    /// Writers take turns. An entry of the index is published after the code it names has been
    /// written, and neither changes after that, so a reader needs no lock: it finds complete
    /// code or none. A term without room in the index or the store is compiled as before.
    /// </para>
    /// </remarks>
    private sealed class CodeStore<T> where T : unmanaged
    {
        private const int ChunkBits = 14;
        private const int ChunkSize = 1 << ChunkBits;
        private const int Probes = 4;
        private const uint Refused = uint.MaxValue;

        // The term in the low half, one more than the position of its code in the high half.
        // Zero is empty. An entry is never replaced.
        private readonly ulong[] _index;
        private readonly int _shift;

        // The code of a term lies within one chunk, its length in the cell before it. Chunks never move.
        private readonly object _gate = new();
        private T[]?[] _chunks = new T[]?[16];
        private int _used = ChunkSize;
        private int _chunkCount;
        private readonly int _mostChunks;

        internal CodeStore(int terms)
        {
            int slots = (int)BitOperations.RoundUpToPowerOf2((uint)Math.Clamp(terms / 64, 1 << 10, 1 << 20));
            _index = LargePages.NewArray<ulong>(slots);
            _shift = 32 - BitOperations.Log2((uint)slots);
            // No more than a small part of what the terms themselves take, whatever they are.
            _mostChunks = Math.Min(terms / (4 * ChunkSize) + 1, (int)(Refused >> ChunkBits));
        }

        /// <summary>
        /// Whether the outcome for a term is known. The code is empty if the term was refused.
        /// </summary>
        internal bool TryFind(uint expr, out ReadOnlySpan<T> code)
        {
            ulong[] index = _index;
            uint at = (expr * 0x9E3779B1u) >> _shift;
            for (int i = 0; i < Probes; i++)
            {
                ulong entry = Volatile.Read(ref index[(at + (uint)i) & (uint)(index.Length - 1)]);
                if ((uint)entry == expr && entry != 0)
                {
                    uint position = (uint)(entry >> 32);
                    code = default;
                    if (position == Refused) return true;
                    position--;
                    // The chunk was entered before the code was published.
                    T[] chunk = Volatile.Read(ref _chunks)[position >> ChunkBits]!;
                    int start = (int)(position & (ChunkSize - 1));
                    code = chunk.AsSpan(start + 1, MemoryMarshal.Read<int>(MemoryMarshal.AsBytes(chunk.AsSpan(start, 1))));
                    return true;
                }
                if (entry == 0) break;
            }
            code = default;
            return false;
        }

        internal void Refuse(uint expr)
        {
            lock (_gate) Publish(expr, Refused);
        }

        /// <summary>
        /// Room for the code of a term, to be filled before the caller leaves the lock it holds,
        /// or none. Nobody finds it before <see cref="Publish"/>.
        /// </summary>
        internal object Gate => _gate;

        internal Span<T> Reserve(int length)
        {
            if (_used + 1 + length > ChunkSize && !TryAddChunk()) return default;
            T[] chunk = _chunks[_chunkCount - 1]!;
            MemoryMarshal.Write(MemoryMarshal.AsBytes(chunk.AsSpan(_used, 1)), in length);
            return chunk.AsSpan(_used + 1, length);
        }

        /// <summary>Publishes the code just written to the room given last.</summary>
        internal void PublishReserved(uint expr, int length)
        {
            // Without a place in the index the room goes to the next code.
            if (Publish(expr, (((uint)(_chunkCount - 1) << ChunkBits) | (uint)_used) + 1)) _used += 1 + length;
        }

        private bool TryAddChunk()
        {
            if (_chunkCount == _mostChunks) return false;
            var chunk = LargePages.NewArray<T>(ChunkSize);
            T[]?[] chunks = _chunks;
            if (_chunkCount == chunks.Length) Array.Resize(ref chunks, chunks.Length * 2);
            chunks[_chunkCount] = chunk;
            Volatile.Write(ref _chunks, chunks);
            _chunkCount++;
            _used = 0;
            return true;
        }

        private bool Publish(uint expr, uint position)
        {
            ulong[] index = _index;
            uint at = (expr * 0x9E3779B1u) >> _shift;
            for (int i = 0; i < Probes; i++)
            {
                ref ulong slot = ref index[(at + (uint)i) & (uint)(index.Length - 1)];
                // Another worker may have compiled the same term at the same time.
                if ((uint)slot == expr && slot != 0) return false;
                if (slot != 0) continue;
                Volatile.Write(ref slot, expr | ((ulong)position << 32));
                return true;
            }
            return false;
        }
    }

    private SharedCode? _sharedCode;

    // The store for a loaded term of a fork, or null for any other. An arena on its own has nobody
    // to share with, and what it compiles before the first fork is little.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private SharedCode? SharedCodeFor(ExprId expr)
    {
        if (!_a.IsFork) return null;
        TermUnit[] terms = _a.LoadedNodes;
        if (expr.Value >= (uint)terms.Length) return null;
        if (_sharedCode is not { } shared || !ReferenceEquals(shared.Terms, terms))
            _sharedCode = shared = SharedCode.For(terms);
        return shared;
    }

    // ---- plans: a header, the operations and, if some are wide, cells that say which and their argument bytes ----

    private static int ArgumentCells(int bytes) => (bytes + Unsafe.SizeOf<TeleOp>() - 1) / Unsafe.SizeOf<TeleOp>();

    // Keeps a finished plan. Its wide operations name their arguments from the first byte given on.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void SharePlan(CodeStore<TeleOp> store, uint expr, int planId, int argumentStart)
    {
        TelePlan plan = _telePlans[planId];
        ReadOnlySpan<TeleOp> ops = _teleOps.AsSpan(plan.OpStart, plan.OpCount);
        ReadOnlySpan<byte> arguments = _teleArgOps.AsSpan(argumentStart, _teleArgOpCount - argumentStart);
        int marks = arguments.Length != 0 ? MarkCells(ops.Length) : 0;
        int length = 1 + ops.Length + marks + ArgumentCells(arguments.Length);
        lock (store.Gate)
        {
            Span<TeleOp> room = store.Reserve(length);
            if (room.IsEmpty) return;
            room[0] = new TeleOp(default, 0, 0, 0,
                (uint)ops.Length | ((uint)arguments.Length << 16), plan.MinRegs | ((uint)plan.ResultSlot << 8));
            Span<TeleOp> kept = room.Slice(1, ops.Length);
            ops.CopyTo(kept);
            if (arguments.Length != 0)
            {
                for (int m = 0; m < marks; m++)
                {
                    Span<TeleOp> marked = MarkedBy(kept, m);
                    ulong which = WideOperations(marked);
                    MoveArguments(marked, which, -argumentStart);
                    room[1 + ops.Length + m] = new TeleOp(default, 0, 0, 0, (uint)which, (uint)(which >> 32));
                }
                arguments.CopyTo(MemoryMarshal.AsBytes(room[(1 + ops.Length + marks)..]));
            }
            store.PublishReserved(expr, length);
        }
    }

    // Each cell of marks speaks for this many operations.
    private const int MarkBits = 64;

    private static int MarkCells(int ops) => (ops + MarkBits - 1) / MarkBits;

    private static Span<TeleOp> MarkedBy(Span<TeleOp> ops, int cell)
        => ops.Slice(cell * MarkBits, Math.Min(MarkBits, ops.Length - cell * MarkBits));

    // One bit for each operation that names its arguments by position, for at most MarkBits of them.
    private static ulong WideOperations(ReadOnlySpan<TeleOp> ops)
    {
        ulong which = 0;
        for (int i = 0; i < ops.Length; i++)
            if ((ops[i].Kind & TeleOpKind.Without) is TeleOpKind.AppConstN or TeleOpKind.AppValN) which |= 1UL << i;
        return which;
    }

    private static void MoveArguments(Span<TeleOp> ops, ulong which, int by)
    {
        for (; which != 0; which &= which - 1)
        {
            ref TeleOp op = ref ops[BitOperations.TrailingZeroCount(which)];
            op = new TeleOp(op.Kind, op.Dst, op.ArityOrFlags, op.Arg0, op.A, (uint)((int)op.B + by));
        }
    }

    // Copies a shared plan into the tables of this checker, as if it had just been compiled.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AdoptPlan(ReadOnlySpan<TeleOp> plan)
    {
        if (plan.IsEmpty) return -1;
        ref readonly TeleOp header = ref plan[0];
        int count = (int)(header.A & 0xFFFF), bytes = (int)(header.A >> 16);
        if (_teleOps.Length - _teleOpCount < MaxPlanOps)
            RetireThen(ref _teleOps, _teleOps.Length * 2);
        Span<TeleOp> ops = _teleOps.AsSpan(_teleOpCount, count);
        plan.Slice(1, count).CopyTo(ops);
        if (bytes != 0)
        {
            int marks = MarkCells(count);
            int start = AppendTeleArgOps(MemoryMarshal.AsBytes(plan[(1 + count + marks)..])[..bytes]);
            for (int m = 0; m < marks; m++)
            {
                ref readonly TeleOp wide = ref plan[1 + count + m];
                MoveArguments(MarkedBy(ops, m), wide.A | ((ulong)wide.B << 32), start);
            }
        }
        return AddPlan(count, (byte)header.B, (byte)(header.B >> 8));
    }

    [MethodImpl(NativeCode.Inline)]
    private int AddPlan(int count, byte registers, byte resultSlot)
    {
        if (_telePlanCount + 1 == _telePlans.Length)
            RetireThen(ref _telePlans, _telePlans.Length * 2);
        int planId = ++_telePlanCount;
        ref TeleOp last = ref _teleOps[_teleOpCount + count - 1];
        last = last.AsLast();
        _telePlans[planId] = new TelePlan(_teleOpCount, (byte)count, registers, resultSlot);
        _teleOpCount += count;
        return planId;
    }

    // ---- patterns: the nodes, the root first ----

    // A node names its children by position.
    private static void MoveChildren(Span<TelePatNode> nodes, int by)
    {
        for (int i = 0; i < nodes.Length; i++)
        {
            TelePatNode n = nodes[i];
            switch (n.Kind)
            {
                case TelePatKind.AppConst or TelePatKind.AppBVar:
                    nodes[i] = new TelePatNode(n.Kind, n.Aux, n.Extra, n.A, (uint)((int)n.B + by), n.C);
                    break;
                case TelePatKind.Arrow:
                    nodes[i] = new TelePatNode(n.Kind, n.Aux, n.Extra, (uint)((int)n.A + by), (uint)((int)n.B + by), n.C);
                    break;
                case TelePatKind.Proj:
                    nodes[i] = new TelePatNode(n.Kind, n.Aux, n.Extra, n.A, n.B, (uint)((int)n.C + by));
                    break;
            }
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void SharePattern(CodeStore<TelePatNode> store, uint expr, int start)
    {
        ReadOnlySpan<TelePatNode> nodes = _telePats.AsSpan(start, _telePatCount - start);
        lock (store.Gate)
        {
            Span<TelePatNode> room = store.Reserve(nodes.Length);
            if (room.IsEmpty) return;
            nodes.CopyTo(room);
            MoveChildren(room, -start);
            store.PublishReserved(expr, nodes.Length);
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AdoptPattern(ReadOnlySpan<TelePatNode> pattern)
    {
        if (pattern.IsEmpty) return -1;
        int start = AllocPatSlots(pattern.Length);
        Span<TelePatNode> nodes = _telePats.AsSpan(start, pattern.Length);
        pattern.CopyTo(nodes);
        MoveChildren(nodes, start);
        return start;
    }
}
#endif
