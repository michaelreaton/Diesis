// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// The constants the kernel special-cases for <c>Nat</c>, as far as they have been admitted as
/// the built-ins (see <see cref="TypeChecker.ReserveBuiltins"/>).
/// </summary>
/// <remarks>
/// Every accelerated operation stands in for a definition the kernel would otherwise unfold, so
/// each one is trusted code and must agree with the unary interpretation exactly. An operation
/// whose declaration has not passed its check is <see cref="NameId.None"/> here, and is never matched.
/// </remarks>
internal sealed class NatOps
{
    public NameId Zero { get; init; } = NameId.None;
    public NameId Succ { get; init; } = NameId.None;
    public NameId Add { get; init; } = NameId.None;
    public NameId Sub { get; init; } = NameId.None;
    public NameId Mul { get; init; } = NameId.None;
    public NameId Div { get; init; } = NameId.None;
    public NameId Mod { get; init; } = NameId.None;
    public NameId Pow { get; init; } = NameId.None;
    public NameId Gcd { get; init; } = NameId.None;
    public NameId Beq { get; init; } = NameId.None;
    public NameId Ble { get; init; } = NameId.None;
    public NameId Land { get; init; } = NameId.None;
    public NameId Lor { get; init; } = NameId.None;
    public NameId Xor { get; init; } = NameId.None;
    public NameId ShiftLeft { get; init; } = NameId.None;
    public NameId ShiftRight { get; init; } = NameId.None;
    public NameId BoolTrue { get; init; } = NameId.None;
    public NameId BoolFalse { get; init; } = NameId.None;
}

internal sealed partial class TypeChecker
{
    /// <summary>Null until <c>Nat</c> itself has been admitted as the built-in.</summary>
    private NatOps? _nat;

    /// <summary>
    /// Rewrites a <c>Nat</c> literal one constructor deep.
    /// </summary>
    /// <remarks>
    /// Literals and constructor applications denote the same numbers, so a checker that
    /// cannot move between them will fail to see that <c>2</c> and <c>Nat.succ 1</c> are the
    /// same. Expanding one step at a time — rather than all the way down — keeps this linear
    /// in the depth actually inspected instead of in the value.
    /// </remarks>
    private bool TryExpandNatLit(ExprId e, out ExprId result)
    {
        result = default;
        if (_nat is null || _a.Kind(e) != ExprKind.Lit) return false;

        LiteralValue lit = _a.Literal(e);
        if (lit.Kind != LiteralKind.Nat) return false;

        BigInteger v = lit.AsBigInteger();
        // Machine-word path first. `v - 1` on a BigInteger allocates, and this is the step a
        // unary walk repeats millions of times — the walks are where half of the run's 156 GB
        // of allocation comes from. Every numeral that a walk of any feasible length can reach
        // fits in a ulong, so the BigInteger path is for literals nothing will ever unfold.
        ExprId succ = _a.Const(_nat.Succ, ReadOnlySpan<LevelId>.Empty);
        if (!lit.IsBig)
        {
            ulong small = lit.Small;
            result = small == 0
                ? _a.Const(_nat.Zero, ReadOnlySpan<LevelId>.Empty)
                : _a.App(succ, _a.NatLit(small - 1));
            return true;
        }

        result = v.IsZero
            ? _a.Const(_nat.Zero, ReadOnlySpan<LevelId>.Empty)
            : _a.App(succ, _a.NatLit(v - 1));

        return true;
    }

    /// <summary>The value of a numeral in normal form: a literal, or <c>Nat.zero</c>.</summary>
    /// <remarks>
    /// <c>Nat.succ n</c> is not listed because it is not a normal form when <c>n</c> is a
    /// numeral: <see cref="Whnf"/> turns it into a literal.
    /// </remarks>
    private bool TryNatValue(ExprId e, out BigInteger value)
    {
        value = default;

        if (_a.Kind(e) == ExprKind.Lit)
        {
            LiteralValue lit = _a.Literal(e);
            if (lit.Kind != LiteralKind.Nat) return false;
            value = lit.AsBigInteger();
            return true;
        }

        if (IsConstant(e, _nat!.Zero))
        {
            value = BigInteger.Zero;
            return true;
        }

        return false;
    }

    /// <summary>
    /// Computes an accelerated <c>Nat</c> operation on literal arguments.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Unary arithmetic is unusable at scale, so these stand in for the real definitions.
    /// That makes them trusted code: a disagreement with the unfolded definition is an
    /// unsoundness, not a performance bug, which is why each is differential-tested against
    /// the unary interpretation.
    /// </para>
    /// <para>
    /// This method is a frame of the recursion <c>Whnf</c> → operands → <c>Whnf</c>, which is
    /// as deep as a numeral computed by repeated <c>+ 1</c> is large. It therefore only
    /// normalises the operands; the arithmetic is in <see cref="ComputeNatOp"/>, so that its
    /// temporaries do not enlarge every frame of that recursion.
    /// </para>
    /// </remarks>
    private bool TryNatOp(ExprId e, out ExprId result)
    {
        result = default;
        if (_nat is null || _a.Kind(e) != ExprKind.App) return false;

        ExprId fn = _a.AppFn(e);

        // `Nat.succ n` for a numeral `n` is the numeral after it. This is what turns a
        // number written with constructors back into a literal, one successor at a time.
        if (_a.Kind(fn) == ExprKind.Const)
        {
            if (_a.ConstName(fn) != _nat.Succ) return false;
            if (!TryNatValue(Whnf(_a.AppArg(e)), out BigInteger n)) return false;
            result = _a.NatLit(SizedNat(n + 1));
            return true;
        }

        if (_a.Kind(fn) != ExprKind.App) return false;
        ExprId head = _a.AppFn(fn);
        if (_a.Kind(head) != ExprKind.Const || !IsAcceleratedNatOp(_a.ConstName(head))) return false;

        if (!TryNatValue(Whnf(_a.AppArg(fn)), out BigInteger x)) return false;
        if (!TryNatValue(Whnf(_a.AppArg(e)), out BigInteger y)) return false;

        result = ComputeNatOp(_a.ConstName(head), x, y);
        return true;
    }

    /// <summary>One accelerated binary operation on two numerals.</summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ExprId ComputeNatOp(NameId op, BigInteger x, BigInteger y)
    {
        // Addition, subtraction and multiplication can build up large numerals inside a
        // recursor loop, so their results are held to the size rule. The other operations
        // never return more than their operands hold.
        if (op == _nat!.Add) return _a.NatLit(SizedNat(LargeNat.Add(x, y)));
        if (op == _nat.Mul) return _a.NatLit(SizedNat(MultiplyNat(x, y)));

        // Nat subtraction is truncated, not signed.
        if (op == _nat.Sub) return _a.NatLit(x > y ? LargeNat.Subtract(x, y) : BigInteger.Zero);

        // Division and modulus by zero are total in Lean and yield zero.
        if (op == _nat.Div) return _a.NatLit(y.IsZero ? BigInteger.Zero : x / y);
        if (op == _nat.Mod) return _a.NatLit(y.IsZero ? x : x % y);

        if (op == _nat.Gcd) return _a.NatLit(BigInteger.GreatestCommonDivisor(x, y));

        if (op == _nat.Pow) return _a.NatLit(PowNat(x, y));

        if (op == _nat.Beq) return Boolean(x == y);
        if (op == _nat.Ble) return Boolean(x <= y);

        // Both operands are non-negative, so the two's-complement operators of BigInteger
        // agree with the bitwise operations on natural numbers.
        if (op == _nat.Land) return _a.NatLit(LargeNat.And(x, y));
        if (op == _nat.Lor) return _a.NatLit(LargeNat.Or(x, y));
        if (op == _nat.Xor) return _a.NatLit(LargeNat.Xor(x, y));

        if (op == _nat.ShiftLeft) return _a.NatLit(ShiftLeftNat(x, y));
        if (op == _nat.ShiftRight) return _a.NatLit(ShiftRightNat(x, y));

        throw new InvalidOperationException("Not an accelerated Nat operation.");
    }

    /// <summary>
    /// The largest numeral, in bytes, that arithmetic may produce.
    /// </summary>
    /// <remarks>
    /// The same rule and the same default as Lean's kernel, which refuses a numeral larger than
    /// 128 MB (its <c>LEAN_NAT_MAX_SIZE</c>). A declaration that needs a larger one gets no
    /// verdict here: the refusal says nothing about whether the declaration is valid.
    /// </remarks>
    public long MaxNatBytes { get; set; } = DefaultMaxNatBytes;

    /// <summary>The default for <see cref="MaxNatBytes"/>, taken from Lean's kernel.</summary>
    public const long DefaultMaxNatBytes = 128L * 1024 * 1024;

    /// <summary>The size of a numeral as Lean counts it: whole words of eight bytes, at least one.</summary>
    internal static long NatBytes(BigInteger value) => (value.GetByteCount(isUnsigned: true) + 7L) / 8 * 8;

    private BigInteger SizedNat(BigInteger value)
    {
        RequireNatSize(NatBytes(value));
        return value;
    }

    private void RequireNatSize(long bytes)
    {
        if (bytes > MaxNatBytes)
            throw new BudgetExceededException(
                $"A numeral of {bytes:N0} bytes exceeds the largest the kernel computes ({MaxNatBytes:N0} bytes).");
    }

    private BigInteger MultiplyNat(BigInteger x, BigInteger y)
    {
        // Checked before multiplying: the product has at most as many bytes as the operands
        // together, and BigInteger has a ceiling of its own that must not be reached first.
        if (!x.IsZero && !y.IsZero)
        {
            long bytes = (long)x.GetByteCount(isUnsigned: true) + y.GetByteCount(isUnsigned: true);
            RequireNatSize(bytes - 1);
        }

        // Most large products have a power of two as one factor.
        if (y.IsPowerOfTwo) return x << checked((int)(y.GetBitLength() - 1));
        if (x.IsPowerOfTwo) return y << checked((int)(x.GetBitLength() - 1));
        return LargeNat.Multiply(x, y);
    }

    /// <summary>
    /// The count argument of <c>Nat.pow</c> or <c>Nat.shiftLeft</c>, which Lean's kernel
    /// requires to fit an unsigned 32-bit integer.
    /// </summary>
    private static long CountArgument(BigInteger count, string operation)
    {
        if (count > uint.MaxValue)
            throw new BudgetExceededException(
                $"The second argument of {operation} does not fit an unsigned 32-bit integer.");
        return (long)count;
    }

    private BigInteger PowNat(BigInteger x, BigInteger y)
    {
        long k = CountArgument(y, "Nat.pow");
        if (k == 0) return BigInteger.One;
        if (x.IsZero || x.IsOne) return x;

        // `x ^ k` has at most `size(x) * k` bytes.
        long size = NatBytes(x);
        if (size > MaxNatBytes / k)
            throw new BudgetExceededException(
                $"Nat.pow with a base of {size:N0} bytes and exponent {k:N0} would exceed the " +
                $"largest numeral the kernel computes ({MaxNatBytes:N0} bytes).");

        // Squaring its way up to a power of two takes most of the time this
        // kernel spends on large numerals. The result is a single bit.
        if (x.IsPowerOfTwo)
        {
            long shift = (x.GetBitLength() - 1) * k;
            if (shift <= int.MaxValue) return BigInteger.One << (int)shift;
        }
        return BigInteger.Pow(x, checked((int)k));
    }

    private BigInteger ShiftLeftNat(BigInteger x, BigInteger shift)
    {
        if (x.IsZero) return x;

        // `x <<< k` has about `size(x) + k / 8` bytes.
        long k = CountArgument(shift, "Nat.shiftLeft");
        RequireNatSize(NatBytes(x) + k / 8 + 1);
        return x << checked((int)k);
    }

    private static BigInteger ShiftRightNat(BigInteger x, BigInteger shift)
    {
        // Shifting out every bit leaves zero, however large the count.
        if (shift >= x.GetBitLength()) return BigInteger.Zero;
        return x >> (int)shift;
    }

    private bool IsAcceleratedNatOp(NameId op)
        => _nat is not null
        && (op == _nat.Add || op == _nat.Sub || op == _nat.Mul || op == _nat.Div
         || op == _nat.Mod || op == _nat.Pow || op == _nat.Gcd
         || op == _nat.Beq || op == _nat.Ble
         || op == _nat.Land || op == _nat.Lor || op == _nat.Xor
         || op == _nat.ShiftLeft || op == _nat.ShiftRight);

    private ExprId Boolean(bool b)
        => _a.Const(b ? _nat!.BoolTrue : _nat!.BoolFalse, ReadOnlySpan<LevelId>.Empty);

    /// <summary>
    /// Any two inhabitants of a structure whose constructor has no fields are equal.
    /// </summary>
    /// <remarks>
    /// This is structure eta in the degenerate case, and it needs its own rule because eta as
    /// written above has to be triggered by a constructor application on one side. For a
    /// zero-field structure there is nothing to project and nothing to trigger on: in
    /// <c>Unit.ext (a b : Unit) : a = b</c> both sides are opaque variables, so no rule fires
    /// and the kernel reports two obviously equal terms as different.
    ///
    /// Sound because eta gives <c>t = S.mk</c> for every <c>t : S</c>, with no fields to
    /// differ in — the type has exactly one inhabitant up to definitional equality. Both
    /// sides must be checked to inhabit it, which is what makes this narrower than proof
    /// irrelevance: <c>Unit</c> is data, not a proposition.
    /// </remarks>
    private bool IsDefEqUnitLike(ExprId x, ExprId y)
    {
        ExprId xType;
        try { xType = Whnf(InferOnly(x)); }
        catch (TypeCheckException) { return false; }

        if (LeanProfile.Renovated)
            return UnitLike(xType, []) && IsDefEq(xType, InferOnly(y));

        using Spine spine = SpineOf(xType);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const) return false;

        // The eta subset holds only nonrecursive single-constructor families without indices,
        // which is exactly the restriction this rule needs: indexed families can have different
        // inhabitant types, while recursive singleton inductives do not have definitional eta.
        if (!TryEtaStructureConstructor(_a.ConstName(head), out NameId sole)) return false;

        ConstructorMeta? meta = FindConstructor(sole);
        if (meta is null || meta.NumFields != 0) return false;

        ExprId yType;
        try { yType = InferOnly(y); }
        catch (TypeCheckException) { return false; }

        return IsDefEq(xType, yType);
    }
}
