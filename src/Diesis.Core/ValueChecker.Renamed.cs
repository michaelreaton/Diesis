// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

// An application that was checked under some variables is checked under others too when one
// is the other with its variables renamed. No rule looks at which variable it meets, only at
// its type and at whether two of them are the same one. So a permutation of variables that
// keeps every type turns a judgment into a judgment. The closures of one shape differ only in
// their captured values. The code below finds the permutation from these values, and refuses
// unless it leaves alone every type and every value it does not itself replace.
internal sealed partial class ValueChecker
{
    // A small check costs no more than the comparison, so only those that made this many
    // closures are worth remembering.
    private const int RememberedClosures = 3;
    private const int ShapeChecks = 1 << 14;
    private const int RenamedVisits = 24;
    private const int RenamedPending = 256;
    private const int RenamedArguments = 48;

    private struct ShapeCheck
    {
        internal uint Shape;
        internal int Closure;
    }

    // The last closure of a shape that passed. All that counts is read from the graph again,
    // so an entry of an earlier session is only a candidate that is refused or a sound one.
    private readonly ShapeCheck[] _shapeChecks = LargePages.NewArray<ShapeCheck>(ShapeChecks);
    private readonly uint[] _renamedPending = new uint[RenamedPending];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref ShapeCheck ShapeCheckSlot(uint shape)
        => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeChecks), (nint)(shape & (ShapeChecks - 1)));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void RememberShapeCheck(int closure)
        => RememberShapeCheck(closure, in Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), closure));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void RememberShapeCheck(int closure, ref readonly ValueStore.Closure entry)
    {
        if (_store.GraphCount - closure < RememberedClosures) return;
        if ((entry.Env & ValueStore.CaptureTag) == 0) return;
        uint shape = entry.Expr;
        ShapeCheckSlot(shape) = new ShapeCheck { Shape = shape, Closure = closure };
    }

    // Whether an application of this shape is remembered. Most are not.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool MayBeCheckedUnderOthers(ref readonly ValueStore.Closure entry)
    {
        uint shape = entry.Expr;
        return ShapeCheckSlot(shape).Shape == shape;
    }

    /// <summary>
    /// The type of an application that has no judgment yet, when it is a remembered one with its
    /// variables renamed. <see cref="ValueStore.DummyVal"/> when it must be checked.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint CheckedUnderOthers(ExprId expr, in Node node, uint envId, int closure, ref readonly ValueStore.Closure entry, bool demand)
    {
        uint shape = entry.Expr;
        ref ShapeCheck slot = ref ShapeCheckSlot(shape);
        return slot.Shape == shape ? CheckedUnderOthers(expr, in node, envId, closure, demand, slot.Closure) : ValueStore.DummyVal;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint CheckedUnderOthers(ExprId expr, in Node node, uint envId, int closure, bool demand, int candidate)
    {
        if (!CanStageCheck || (uint)(candidate - 1) >= (uint)_store.GraphCount) return ValueStore.DummyVal;
        ref ValueStore.Closure graph = ref MemoryMarshal.GetArrayDataReference(_store.Graph);
        ref ValueStore.Closure entry = ref Unsafe.Add(ref graph, closure);
        ref ValueStore.Closure known = ref Unsafe.Add(ref graph, candidate);
        // The highest constant is that of the term, which both closures share.
        if (known.CheckedType == 0 || known.Expr != entry.Expr || known.MaxOrder >= _visibleBelow
            || (known.Env & entry.Env & ValueStore.CaptureTag) == 0
            || (known.Sub == ValueStore.CaptureTag) != (entry.Sub == ValueStore.CaptureTag))
            return ValueStore.DummyVal;

        uint oldest;
        if (entry.Sub == ValueStore.CaptureTag)
        {
            oldest = OldestRenamed(ref _store.CapturedValues(entry.Env), ref _store.CapturedValues(known.Env), CapturedCount(expr));
        }
        else
        {
            CapturedPair now = default, then = default;
            now[0] = entry.Env & ~ValueStore.CaptureTag;
            now[1] = entry.Sub;
            then[0] = known.Env & ~ValueStore.CaptureTag;
            then[1] = known.Sub;
            oldest = OldestRenamed(ref now[0], ref then[0], 2);
        }
        if (oldest == 0 || !(UParamSetIsSubset(known.Parameters, _currentUParamSetId) || LevelsDeclared(expr)))
            return ValueStore.DummyVal;

        if (known.MaxOrder > _subtreeMaxOrder) _subtreeMaxOrder = known.MaxOrder;
        // A type that is older than every renamed variable names none of them.
        uint type = known.CheckedType;
        if (type < oldest || !_store.Nodes[type].IsOpen) return type;
        return InferAppFrom<TypeOnlyMode>(expr, in node, envId, ValueStore.EmptySub, demand && entry.ValuePlusOne == 0 ? closure : 0);
    }

    // How many values the key of a closure of the term holds, or 0 when that is not known.
    private int CapturedCount(ExprId expr)
    {
        ulong number = ShapeNumber(expr.Value);
        if ((long)number >= 0) return BitOperations.PopCount(number >> 32);
        ref readonly ShapeMemo memo = ref ShapeMemoSlot(expr.Value);
        if (memo.Expr == expr.Value && memo.Support != 0) return BitOperations.PopCount(memo.Support);
        return _a[expr].LooseBVars > 64 ? CountPlaces(GetWideSupport(expr)) : 0;
    }

    [InlineArray(2)]
    private struct CapturedPair { private uint _first; }

    /// <summary>
    /// The oldest variable that a renaming of <paramref name="then"/> into <paramref name="now"/>
    /// replaces or puts in, or 0 when the values do not differ by a renaming alone.
    /// </summary>
    private uint OldestRenamed(ref uint now, ref uint then, int count)
    {
        ref ValNode nodes = ref MemoryMarshal.GetArrayDataReference(_store.Nodes);
        uint oldest = uint.MaxValue, newest = 0;
        for (int i = 0; i < count; i++)
        {
            uint a = Unsafe.Add(ref now, i), b = Unsafe.Add(ref then, i);
            ref readonly ValNode x = ref Unsafe.Add(ref nodes, (nint)a);
            uint kept = a;
            if (a != b)
            {
                ref readonly ValNode y = ref Unsafe.Add(ref nodes, (nint)b);
                if (x.B != y.B || x.Kind != ValKind.NeuLocal || y.Kind != ValKind.NeuLocal) return 0;
                uint older = a < b ? a : b;
                if (older < oldest) oldest = older;
            }
            if (x.Kind == ValKind.NeuLocal)
            {
                // Of the variable itself only its type has to stay as it is.
                kept = x.B;
                if (kept == ValueStore.DummyVal) return 0;
                // One variable for one variable. Before the first renamed one all pairs are equal.
                if (oldest != uint.MaxValue)
                {
                    for (int j = 0; j < i; j++)
                        if ((Unsafe.Add(ref now, j) == a) != (Unsafe.Add(ref then, j) == b)) return 0;
                }
            }
            if (kept > newest && Unsafe.Add(ref nodes, (nint)kept).IsOpen) newest = kept;
        }
        if (oldest == uint.MaxValue) return 0;
        // Values are only ever added, so a value is newer than all that it is made of.
        return newest < oldest || !MayNameRenamed(ref nodes, ref now, ref then, count, oldest) ? oldest : 0;
    }

    /// <summary>
    /// Whether a value or type that stays as it is may name a renamed variable, itself or in the
    /// type of a variable in it. Also true when that takes too long to find out.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool MayNameRenamed(ref ValNode nodes, ref uint now, ref uint then, int count, uint oldest)
    {
        uint[] pending = _renamedPending;
        int visits = RenamedVisits;
        for (int i = 0; i < count; i++)
        {
            uint value = Unsafe.Add(ref now, i);
            ref readonly ValNode captured = ref Unsafe.Add(ref nodes, (nint)value);
            pending[0] = captured.Kind == ValKind.NeuLocal ? captured.B : value;
            for (int top = 1; top > 0;)
            {
                value = pending[--top];
                if (value < oldest) continue;
                ref readonly ValNode n = ref Unsafe.Add(ref nodes, (nint)value);
                if (!n.IsOpen) continue;
                if (--visits < 0 || top + RenamedArguments + 2 > RenamedPending) return true;
                uint env;
                switch (n.Kind)
                {
                    case ValKind.NeuLocal:
                        if (n.B == ValueStore.DummyVal) return true;
                        for (int j = 0; j < count; j++)
                        {
                            uint a = Unsafe.Add(ref now, j), b = Unsafe.Add(ref then, j);
                            if (a != b && (a == value || b == value)) return true;
                        }
                        pending[top++] = n.B;
                        continue;
                    case ValKind.NeuApp:
                        if (n.C > RenamedArguments) return true;
                        pending[top++] = n.A;
                        for (uint j = 0; j < n.C; j++) pending[top++] = _store.SpinePool[n.B + j];
                        continue;
                    case ValKind.NeuProj:
                        pending[top++] = n.C;
                        continue;
                    case ValKind.ForallConst:
                        pending[top++] = n.A;
                        pending[top++] = n.B;
                        continue;
                    case ValKind.Lam:
                        env = n.B;
                        break;
                    case ValKind.Forall or ValKind.ForallLam:
                        pending[top++] = _store.BinderWord(value);
                        env = n.B;
                        break;
                    default:
                        return true;
                }
                for (; ; )
                {
                    ref readonly EnvNode e = ref _store.Envs[env];
                    if (!e.IsOpen) break;
                    if (--visits < 0 || top + RenamedArguments + 1 > RenamedPending) return true;
                    if (!e.IsFrame)
                    {
                        pending[top++] = e.B;
                        env = e.A;
                        continue;
                    }
                    if (e.B > RenamedArguments) return true;
                    for (uint j = 0; j < e.B; j++) pending[top++] = _store.EnvPool[e.IsSparse ? e.A + 2 * j + 1 : e.A + j];
                    break;
                }
            }
        }
        return false;
    }
}
#endif
