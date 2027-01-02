// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary><c>double</c> and <c>float</c> as bits, and as whole numbers.</summary>
/// <remarks>
/// A value that is no number has one of many patterns. Which one a calculation gives, and whether a copy keeps it, depends on the processor and on the code that .NET makes. So nobody knows these bits, and each time they can be others.
/// All other values have one pattern each.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private void WriteReal(MemoryState state, ModelValue on, ModelValue cell, ModelValue offset, ModelValue value)
    {
        bool isLong = value.Type == ModelType.Double;
        state.Memory = BitsOf(value) is { } bits ? Of(isLong ? "write64" : "write32", state.Memory, on, cell, offset, bits) : Of(isLong ? "writeDouble" : "writeSingle", state.Memory, on, cell, offset, value);
    }

    /// <summary>The bits of a number that the code names. Null for any other, and for one that is no number.</summary>
    private ModelValue? BitsOf(ModelValue value)
    {
        if (value.Operation != ModelOperation.Real) return null;
        UInt128 bits = value.Arguments[0].Literal;
        bool isLong = value.Type == ModelType.Double;
        return (isLong ? double.IsNaN(BitConverter.UInt64BitsToDouble((ulong)bits)) : float.IsNaN(BitConverter.UInt32BitsToSingle((uint)bits))) ? null : _values.Literal(isLong ? 64 : 32, bits);
    }

    /// <summary>A real number as a whole one with the same bits.</summary>
    private ModelValue BitsNow(ModelValue value, MemoryState state)
    {
        if (BitsOf(value) is { } bits) return bits;
        bits = Of(value.Type == ModelType.Double ? "bitsOfDouble" : "bitsOfSingle", state.Memory, value);
        state.Memory = Of("ask", state.Memory);
        return bits;
    }

    private ModelValue RealOfBits(ModelType type, ModelValue bits) => _values.Calculate(RealFunction.Of(type, "ofBits"), bits);

    /// <summary>The methods of <c>BitConverter</c> that take a number for its bits, or the other way round.</summary>
    private static Meaning? MeaningOfBits(CilMethod called, int count) => count != 1 ? null : called.Name switch
    {
        "DoubleToInt64Bits" or "DoubleToUInt64Bits" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int64, t.BitsNow(c.Given[0].Single, s)),
        "SingleToInt32Bits" or "SingleToUInt32Bits" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t.BitsNow(c.Given[0].Single, s)),
        "Int64BitsToDouble" or "UInt64BitsToDouble" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Real, t.RealOfBits(ModelType.Double, c.Given[0].Single)),
        "Int32BitsToSingle" or "UInt32BitsToSingle" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Real, t.RealOfBits(ModelType.Single, c.Given[0].Single)),
        _ => null,
    };

    /// <summary><c>Unsafe.BitCast</c>: the same bytes as a value of another type.</summary>
    private static void SameBytesAs(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout from = t.LayoutOf(call.Method.TypeArguments[0], call.Instruction), to = t.LayoutOf(call.Method.TypeArguments[1], call.Instruction);
        ModelValue?[] leaves = t.Narrow(call.Given[0], from, call.Instruction);
        // Of the other type nobody has kept a value there.
        ValueSource? source = call.Given[0].Source is { } own && own != ValueSource.Own ? own with { Slot = null } : call.Given[0].Source;
        bool isAlike = MemoryLayouts.StandAlike(from, to);
        // .NET takes only values of one size for each other, and no objects.
        if (from.IsObject || to.IsObject || !isAlike && t.SizeOf(call.Method.TypeArguments[0], call.Instruction) != t.SizeOf(call.Method.TypeArguments[1], call.Instruction))
        {
            t.Raise("System.NotSupportedException", state, at!);
            at = null;
            return;
        }
        if (from.IsBytes && to.IsBytes ? from.Leaves.Select(static l => (l.Kind, l.Width, l.Offset)).SequenceEqual(to.Leaves.Select(static l => (l.Kind, l.Width, l.Offset))) : isAlike)
        {
            // Whoever gets the value reads at such a place what the other type says.
            if (from.HasReferences && !from.PlaceTypes.Zip(to.PlaceTypes).All(p => t.LeadToOne(p.First, p.Second, call.Instruction))) throw t.Refuse("a reference to a place as one of another type", call.Instruction);
            // An object of another class would be taken for what it is not.
            if (!from.ObjectTypes.Select(static o => o.Text).SequenceEqual(to.ObjectTypes.Select(static o => o.Text)) && !t.AskForTypes(leaves, to, call.Instruction, state, ref at)) return;
            Push(state, t.OnStack(to, leaves, call.Instruction) with { Source = source });
            return;
        }
        if (!from.IsBytes || !to.IsBytes || from.Size > 16 || !from.Gaps.IsEmpty || leaves.Contains(null)) throw t.Refuse("the bytes of a value as one of another type", call.Instruction);
        // With one part, nothing has to be put together.
        int width = 8 * from.Size;
        ModelValue? all = null;
        for (int i = 0; i < leaves.Length; i++)
        {
            ModelValue bits = from.Leaves[i].Kind == LeafKind.Real ? t.BitsNow(leaves[i]!, state) : leaves[i]!;
            if (bits.Type.Width < width) bits = t._values.Resize(bits, width, signed: false);
            if (from.Leaves[i].Offset > 0) bits = t._values.Shift(ModelOperation.ShiftLeft, bits, t._values.Literal(32, (ulong)(8 * from.Leaves[i].Offset)));
            all = all is null ? bits : t._values.Binary(ModelOperation.Or, all, bits);
        }
        var parts = new ModelValue?[to.Leaves.Length];
        for (int i = 0; i < parts.Length; i++)
        {
            parts[i] = t.PartOf(all!, to.Leaves[i], to.Leaves[i].Offset);
        }
        Push(state, t.OnStack(to, parts, call.Instruction) with { Source = source });
    }

    /// <summary>Whether the same stands at two places, whatever their types say: the types are one, or both are nothing but bytes, and as many.</summary>
    private bool LeadToOne(CilType one, CilType other, CilInstruction instruction)
        => CodeLibrary.IsOne(one, other)
            || (one.Element is { } a && other.Element is { } b && LayoutOf(a, instruction) is { IsBytes: true } x && LayoutOf(b, instruction) is { IsBytes: true } y && x.Size == y.Size);

    /// <summary>Some bytes of a number as a part of a value.</summary>
    /// <param name="all">The number.</param>
    /// <param name="leaf">What the part is.</param>
    /// <param name="offset">How many bytes of the number stand below it.</param>
    private ModelValue PartOf(ModelValue all, MemoryLeaf leaf, int offset)
    {
        ModelValue bits = offset == 0 ? all : _values.Shift(ModelOperation.UnsignedShiftRight, all, _values.Literal(32, (ulong)(8 * offset)));
        if (leaf.Width < all.Type.Width) bits = _values.Resize(bits, leaf.Width, signed: false);
        return leaf.Kind == LeafKind.Real ? RealOfBits(leaf.Type, bits) : bits;
    }

    /// <summary>The parts of a field of a struct whose fields lie over each other. The struct is some numbers, and the field is made of their bits.</summary>
    private ModelValue?[] PartsOf(MemorySlot value, MemoryLayout layout, MemoryField field, CilInstruction instruction)
        => [.. field.Layout.Leaves.Select(leaf =>
        {
            (int cell, int begins) = (field.Cell + leaf.Cell, field.Offset + leaf.Offset);
            for (int i = 0; i < layout.Leaves.Length; i++)
            {
                MemoryLeaf own = layout.Leaves[i];
                if (own.Cell != cell) continue;
                if (own.Kind is not (LeafKind.Number or LeafKind.Real) || own == leaf with { Cell = cell, Offset = begins, Name = own.Name }) return value.Leaves[i];
                if (own.Kind == LeafKind.Number && own.Offset <= begins && begins + leaf.Bytes <= own.Offset + own.Bytes) return value.Leaves[i] is { } number ? PartOf(number, leaf, begins - own.Offset) : null;
            }
            throw Refuse("a field of a struct with fields over each other", instruction);
        })];

    // ---- as whole numbers -----------------------------------------------------------------

    /// <summary>What a conversion makes of a <c>double</c> or a <c>float</c>.</summary>
    /// <remarks>
    /// To 32 and 64 bits, a number outside of the type gives the nearest one there is, and what is no number gives zero: so it is from .NET 9 on. To 8 and 16 bits nobody promises what it is then. The checked ones throw. They look at the
    /// number without its fraction, so -0.5 is a <c>uint</c>.
    /// </remarks>
    private void FromReal(ModelValue real, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ILOpCode operation = instruction.Operation;
        switch (operation)
        {
            case ILOpCode.Conv_i4:
                Push(state, StackKind.Int32, Whole(real, "toInt32"));
                return;
            case ILOpCode.Conv_i8 or ILOpCode.Conv_i:
                Push(state, operation == ILOpCode.Conv_i ? StackKind.Native : StackKind.Int64, Whole(real, "toInt64"));
                return;
            case ILOpCode.Conv_u4:
            {
                ModelValue whole = Whole(real, "toInt64");
                ModelValue isAbove = Less(ModelOperation.SignedLess, _values.Literal(64, uint.MaxValue), whole);
                Push(state, StackKind.Int32, _values.Select(IsNegative(whole), _values.Literal(32, 0), _values.Select(isAbove, _values.Literal(32, uint.MaxValue), _values.Resize(whole, 32, signed: false))));
                return;
            }
            case ILOpCode.Conv_u8 or ILOpCode.Conv_u:
            {
                ModelValue whole = UnsignedOf(real), low = Whole(real, "toInt64");
                ModelValue isNone = _values.Or(IsNoNumber(real), IsNegative(low));
                Push(state, operation == ILOpCode.Conv_u ? StackKind.Native : StackKind.Int64, _values.Select(isNone, _values.Literal(64, 0), whole));
                return;
            }
        }
        (int width, bool signed, bool isChecked) = operation switch
        {
            ILOpCode.Conv_i1 => (8, true, false),
            ILOpCode.Conv_u1 => (8, false, false),
            ILOpCode.Conv_i2 => (16, true, false),
            ILOpCode.Conv_u2 => (16, false, false),
            ILOpCode.Conv_ovf_i1 => (8, true, true),
            ILOpCode.Conv_ovf_u1 => (8, false, true),
            ILOpCode.Conv_ovf_i2 => (16, true, true),
            ILOpCode.Conv_ovf_u2 => (16, false, true),
            ILOpCode.Conv_ovf_i4 => (32, true, true),
            ILOpCode.Conv_ovf_u4 => (32, false, true),
            ILOpCode.Conv_ovf_i8 or ILOpCode.Conv_ovf_i => (64, true, true),
            ILOpCode.Conv_ovf_u8 or ILOpCode.Conv_ovf_u => (64, false, true),
            _ => throw Refuse($"the instruction {instruction.Name} with a double", instruction),
        };
        if (width == 64)
        {
            // -2^63 is the first number that fits, and 2^63 or 2^64 the first one that does not.
            ModelValue fits = signed ? _values.And(IsBelowPower(real, 63), _values.Not(_values.Calculate(RealFunction.Of(real.Type, "lt"), real, Power(real.Type, 63, isNegative: true))))
                : _values.And(IsBelowPower(real, 64), _values.Not(IsNegative(Whole(real, "toInt64"))));
            if (!Fails(_values.Not(fits), "System.OverflowException", state, ref at)) return;
            Push(state, operation is ILOpCode.Conv_ovf_i or ILOpCode.Conv_ovf_u ? StackKind.Native : StackKind.Int64, signed ? Whole(real, "toInt64") : UnsignedOf(real));
            return;
        }
        ModelValue number = Whole(real, "toInt64"), narrow = _values.Resize(number, width, signed: false);
        ModelValue isIn = _values.And(_values.Not(IsNoNumber(real)), _values.Equal(_values.Resize(narrow, 64, signed), number));
        if (isChecked)
        {
            if (Fails(_values.Not(isIn), "System.OverflowException", state, ref at)) Push(state, StackKind.Int32, width == 32 ? narrow : Widen(narrow, signed));
            return;
        }
        Tell(real, state);
        ModelValue other = _values.Resize(Answer($"what {instruction.Name} leaves of a number that is outside of its type", state), width, signed: false);
        Push(state, StackKind.Int32, Widen(_values.Select(isIn, narrow, other), signed));
    }

    private ModelValue Whole(ModelValue real, string name)
    {
        ModelValue whole = _values.Calculate(RealFunction.Of(real.Type, name), real);
        return IsClosed(whole) ? _values.Literal(whole.Type.Width, (UInt128)ModelRunner.OfConstant(whole)) : whole;
    }

    private ModelValue IsNoNumber(ModelValue real) => Real("unordered", real, real);

    /// <summary>A power of two as a real number.</summary>
    private ModelValue Power(ModelType type, int power, bool isNegative = false)
    {
        double value = Math.ScaleB(isNegative ? -1 : 1, power);
        return type == ModelType.Double ? _values.Real(type, BitConverter.DoubleToUInt64Bits(value)) : _values.Real(type, BitConverter.SingleToUInt32Bits((float)value));
    }

    private ModelValue IsBelowPower(ModelValue real, int power) => _values.Calculate(RealFunction.Of(real.Type, "lt"), real, Power(real.Type, power));

    /// <summary>A number that is not negative, with 64 bits. From 2^63 on, 2^63 is taken away and put back: both numbers are multiples of 2^11, so nothing is rounded.</summary>
    private ModelValue UnsignedOf(ModelValue real)
    {
        ModelValue rest = _values.Calculate(RealFunction.Of(real.Type, "sub"), real, Power(real.Type, 63));
        return _values.Select(IsBelowPower(real, 63), Whole(real, "toInt64"), Plus(_values.Calculate(RealFunction.Of(real.Type, "toInt64"), rest), Number(1UL << 63)));
    }
}
