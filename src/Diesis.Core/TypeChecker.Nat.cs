using System;
using System.Collections.Generic;
using System.Numerics;

namespace Diesis;

/// <summary>
/// The constants the kernel special-cases for <c>Nat</c>.
/// </summary>
/// <remarks>
/// Supplied by the caller because the kernel carries no name table. Every accelerated
/// operation stands in for a definition the kernel would otherwise unfold, so each one is
/// trusted code and must agree with the unary interpretation exactly.
/// </remarks>
public sealed class NatOps
{
    public NameId Zero { get; init; }
    public NameId Succ { get; init; }
    public NameId Add { get; init; }
    public NameId Sub { get; init; }
    public NameId Mul { get; init; }
    public NameId Div { get; init; }
    public NameId Mod { get; init; }
    public NameId Pow { get; init; }
    public NameId Gcd { get; init; }
    public NameId Beq { get; init; }
    public NameId Ble { get; init; }
    public NameId Land { get; init; }
    public NameId Lor { get; init; }
    public NameId Xor { get; init; }
    public NameId ShiftLeft { get; init; }
    public NameId ShiftRight { get; init; }
    public NameId BoolTrue { get; init; }
    public NameId BoolFalse { get; init; }
}

public sealed partial class TypeChecker
{
    private const int MinNatAddLiteralTailShortcut = 4_096;

    private NatOps? _nat;

    public void SetNatOps(NatOps ops) => _nat = ops;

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

        // Past the budget, decline to rewrite and leave the term where it is. This is NOT the
        // same as raising exhaustion, and the difference is the whole experiment: a stuck term is
        // still a term, so the comparison carries on and congruence can still match two sides
        // that are structurally identical. Raising here would abandon a comparison that may well
        // have succeeded without ever needing the numeral reduced.
        //
        // Refusing to reduce is always sound — it underapproximates definitional equality — but
        // it is not free: a pair that only *becomes* equal after this reduction is now reported
        // unequal rather than undecided, which is the EXHAUSTED-versus-FALSE conflation §1 exists
        // to prevent. That is why the failure count is the number to watch here, not the budget
        // count.
        if (NatExpansionsThisDeclaration >= MaxNatExpansions)
        {
            ReductionsDeclinedThisDeclaration++;
            return false;
        }

        BigInteger v = lit.AsBigInteger();
        NatExpansionsThisDeclaration++;

        // Expanding `n` to `Nat.succ (n-1)` is only useful when something will consume a handful
        // of successors. Starting that walk on a numeral the size of `Int32.size` cannot end in
        // anything but exhaustion: the four declarations that time out on `Init` begin here, at
        // 2147483648, and spend their entire fifty-million-step budget an increment at a time.
        //
        // Declining is sound — refusing to reduce is always an underapproximation — but it must
        // be reported as exhaustion rather than as inequality. Returning false here would make
        // the comparison fail and the declaration be *rejected*, which is the EXHAUSTED-versus-
        // FALSE conflation the conformance protocol exists to prevent. The verdict is unchanged
        // from before the guard; only the time taken to reach it is.
        if (MaxUnaryExpansion is { } cap && v > cap)
            throw new BudgetExceededException(
                $"Refusing to expand the numeral {v} one constructor at a time; " +
                $"the limit is {cap}.");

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

    /// <summary>
    /// The largest numeral this kernel will rewrite one constructor deep. Unbounded by default.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Kept, and disabled, because the measurement is worth more than the code. The reasoning was
    /// that no real proof unfolds a large numeral, so refusing above a threshold would cut the
    /// four pathological declarations' cost without changing any verdict. **That is false.** At a
    /// threshold of ten million, `Init` went from 57,335 checked and 4 exhausted to 53,304 checked
    /// and 230 exhausted: 226 declarations legitimately walk more than ten million successors and
    /// previously completed inside their fifty-million-step budget.
    /// </para>
    /// <para>
    /// So the corpus does large unary walks as ordinary business, and there is no obvious
    /// threshold separating "pathological" from "merely expensive" — the four start at
    /// 2,147,483,648 and the legitimate cases reach at least ten million, but the distribution
    /// between those points is unmeasured. Finding it out is the prerequisite for using this.
    /// </para>
    /// </remarks>
    /// <para>
    /// Null means unbounded, and it must be null rather than a very large number. A first attempt
    /// at "disabled" used 2^64, which `Init` still exceeds — it has `UInt64` and `BitVec` literals
    /// above that — so the guard went on quietly firing and cost twelve more declarations.
    /// </para>
    public BigInteger? MaxUnaryExpansion { get; set; }

    /// <summary>
    /// How many successors in a row may be walked before reporting exhaustion.
    /// </summary>
    /// <remarks>
    /// <para>
    /// This is <see cref="MaxUnaryExpansion"/> done on the right quantity, and it is why that one
    /// is still null. Expanding a numeral one constructor deep is a single cheap step whatever
    /// its value; the cost is in doing it again to the result. `Int64.toBitVec_maxValue` is an
    /// accepted declaration that expands <b>27,670,116,110,564,327,423</b> — bigger than 2^64 —
    /// and then resolves at once. A cap on the value rejects it for nothing, which is exactly how
    /// a cap guessed at ten million once broke 4,031 declarations.
    /// </para>
    /// <para>
    /// Set from the measured distribution, and the first value was dead code. The longest run any
    /// <i>accepted</i> declaration on `Init` walks is <b>32,768</b>, in `Int16.instRxcHasSize_eq`,
    /// and the four that exhaust are its `Int32` and `Int64` siblings needing 2^31 and 2^63 — the
    /// same shape at three widths, one feasible and two not. But the failing runs never reach
    /// 2^31 either: fuel stops them at <b>961,505</b>. A cap of 2^20 therefore sat above
    /// everything that ever happens and changed nothing — fuel burned, traversal steps and the
    /// longest chain all came back byte-identical.
    /// </para>
    /// <para>
    /// So the window is (32,768, 961,505], and 2^18 is chosen inside it: 8x above anything that
    /// works, and low enough to actually fire. The gap is wide because it is structural rather
    /// than accidental — the declarations come in integer widths, so the next shape above Int16's
    /// 2^15 is Int32's 2^31, and there is nothing in between to get wrong.
    /// </para>
    /// <para>
    /// It does not rescue those four. Nothing does, at a chain of 2^31 — measured by giving one
    /// of them 40x the fuel, which grew the chain 7.5x and still exhausted. What it changes is
    /// that they stop spending an entire 50-million-step budget to discover it. The verdict is
    /// unchanged and stays EXHAUSTED, which is the sound answer: declining to reduce is an
    /// underapproximation, and reporting FALSE here would be a false rejection.
    /// </para>
    /// </remarks>
    public long MaxNatChain { get; set; } = 1L << 18;

    /// <summary>
    /// How many numerals a single declaration may rewrite one constructor deep.
    /// </summary>
    /// <remarks>
    /// The expansion direction, and the one that actually drives the declarations that never
    /// finish: iota meets a numeral major premise, rewrites it to <c>succ (n-1)</c>, reduces, and
    /// meets the next one. Doing that to 2,147,482,624 takes 2^31 rewrites.
    ///
    /// Two populations use this budget, and they want opposite things. A declaration doing real
    /// arithmetic needs a genuine, bounded number of rewrites, and cutting below it turns an
    /// undecided pair into a reported FALSE. The `Int32`/`Int64` `HasSize_eq` family never
    /// finishes its walk at all — it succeeds because both sides are the same term once the walk
    /// stops — so for those every rewrite before the stop is pure waste.
    ///
    /// The original sweep on <c>Init</c> located that corpus's boundary:
    ///
    ///     16 -> 18,197    64 -> 14,575    256 -> 4,637    1,024 -> 61    4,096 -> 0
    ///
    /// Mathlib adds a real third population. <c>Char.all._proof_1</c> needs exactly 57,371
    /// expansions, with a 57,344-link <c>Nat.add</c> chain: 57,370 rejects and 57,371 accepts.
    /// Therefore 2^14 is incomplete outside Init. 2^16 is the smallest power of two above the
    /// measured Mathlib requirement and remains four times below the old 2^18 setting that cost
    /// 150.2s of CPU on Init versus 107.0s at 2^14.
    ///
    /// Exceeding it leaves the term stuck rather than raising, so a comparison that never needed
    /// the numeral reduced still succeeds. See the note at the guard itself.
    /// </remarks>
    /// <summary>The corpus-calibrated default for <see cref="MaxNatExpansions"/>.</summary>
    public const long DefaultMaxNatExpansions = 1L << 16;

    public long MaxNatExpansions { get; set; } = DefaultMaxNatExpansions;

    /// <summary>Collapses a constructor application back into a literal, when it is one.</summary>
    /// <remarks>
    /// Iterative, and that is not a matter of taste. Written as one recursive call per
    /// <c>Nat.succ</c>, this walks the successor chain on the CLR stack, so folding a unary
    /// numeral costs a stack frame per unit of its value. On the `Init` corpus it overflowed a
    /// 512 MB stack with 3,355,227 frames of itself and killed the process — and
    /// StackOverflowException cannot be caught, so there was no verdict to report, only a
    /// missing one. The loop below is bounded by the same fuel as everything else, which turns
    /// an uncatchable crash into an ordinary EXHAUSTED.
    /// </remarks>
    private bool TryFoldNatLit(ExprId e, out BigInteger value)
    {
        value = default;
        if (_nat is null) return false;

        // A machine word, not a BigInteger. The chain cannot outrun the step budget, so it
        // cannot overflow a long — and `succs += BigInteger.One` allocates on every successor,
        // which on a million-link walk is a million allocations for a counter.
        long succs = 0;
        long chain = 0;
        NameId under = NameId.Anonymous;
        ExprKind underKind = default;
        ExprId underTerm = default;

        try
        {
            while (true)
            {
                Burn();

                if (_a.Kind(e) == ExprKind.Lit)
                {
                    LiteralValue lit = _a.Literal(e);
                    if (lit.Kind != LiteralKind.Nat) return false;
                    value = lit.AsBigInteger() + succs;
                    return true;
                }

                // No argument list. This loop runs once per successor, so on the chains that
                // matter it ran nearly a million times for a single fold — and the only argument
                // it ever wants is the one under a `Nat.succ`, which is the spine's own argument.
                ExprId head = SpineHead(e, out int argCount);
                if (_a.Kind(head) != ExprKind.Const) return false;

                if (_a.ConstName(head) == _nat.Zero && argCount == 0)
                {
                    value = succs;
                    return true;
                }

                if (_a.ConstName(head) == _nat.Succ && argCount == 1)
                {
                    ExprId inner = _a.AppArg(e);
                    succs++;
                    chain++;

                    // Decline, rather than raise. Failing to fold a run into a numeral leaves the
                    // run where it is, and a stuck term is still a term the comparison can match
                    // structurally. Raising here would throw away a comparison that never needed
                    // the fold — which, measured, is most of them.
                    if (chain > MaxNatChain)
                    {
                        ReductionsDeclinedThisDeclaration++;
                        return false;
                    }

                    // Which constant keeps producing successors. Sampled exactly once, on
                    // crossing into pathological length: this is a hot path, and the *last*
                    // link is useless because a chain that terminates ends at a literal.
                    // What is wanted is whatever is still generating successors in the middle.
                    if (chain == 1024)
                    {
                        under = HeadConstOf(inner);
                        underKind = _a.Kind(inner);
                        underTerm = inner;
                    }

                    e = Whnf(inner);
                    continue;
                }

                return false;
            }
        }
        finally
        {
            // Recorded in a finally so that exhaustion — the case worth diagnosing — reports
            // too. BudgetExceededException passes straight through here.
            if (chain > LongestNatChainThisDeclaration) LongestNatChainThisDeclaration = chain;

            if (chain > LongestNatChain)
            {
                LongestNatChain = chain;
                LongestNatChainUnder = under;
                LongestNatChainKind = underKind;
                LongestNatChainTerm = TermRef.Capture(_a, underTerm);
            }
        }
    }

    /// <summary>The longest <c>Nat.succ</c> chain folded so far, and what was producing it.</summary>
    /// <remarks>
    /// A unary chain of any real length means some definition is being unfolded one successor
    /// at a time instead of computed, which is the difference between a kernel that checks a
    /// declaration and one that reports EXHAUSTED on it. Naming the constant turns that from a
    /// symptom into an address.
    /// </remarks>
    public long LongestNatChain { get; private set; }

    /// <inheritdoc cref="LongestNatChain"/>
    public NameId LongestNatChainUnder { get; private set; }

    /// <summary>
    /// The kind of the term producing the successors, when it is not a constant application.
    /// </summary>
    /// <remarks>
    /// Recorded because the first attribution came back with no name and guessing why would
    /// have been the fourth wrong guess of this milestone. A literal here would mean the
    /// kernel's own one-deep numeral expansion is feeding the chain it then walks back.
    /// </remarks>
    public ExprKind LongestNatChainKind { get; private set; }

    /// <summary>The term that was producing successors, for the caller to print.</summary>
    /// <remarks>
    /// The kernel carries no name table and cannot render this itself. Handing back the term is
    /// what lets the driver say what the thing actually is — the alternative, twice now, was
    /// to reason about what it probably was and be wrong.
    ///
    /// A <see cref="TermRef"/> rather than an <see cref="ExprId"/> because it is held across
    /// declarations by design, and a rollback between the record and the read would otherwise
    /// leave it naming whatever term inherited the index. It was previously an id paired with a
    /// hand-maintained validity flag, cleared from the rollback site. That flag was also being
    /// *set* from the chain length, which is a statement about how interesting the term is and
    /// not about whether it exists; the two questions had been run together.
    /// </remarks>
    public TermRef LongestNatChainTerm { get; private set; }

    /// <summary>The constant at the head of an application spine, without allocating.</summary>
    private NameId HeadConstOf(ExprId e)
    {
        while (_a.Kind(e) == ExprKind.App) e = _a.AppFn(e);
        return _a.Kind(e) == ExprKind.Const ? _a.ConstName(e) : NameId.Anonymous;
    }

    /// <summary>
    /// Computes an accelerated <c>Nat</c> operation on literal arguments.
    /// </summary>
    /// <remarks>
    /// Unary arithmetic is unusable at scale, so these stand in for the real definitions.
    /// That makes them trusted code: a disagreement with the unfolded definition is an
    /// unsoundness, not a performance bug, which is why each is differential-tested against
    /// the unary interpretation.
    /// </remarks>
    private bool TryNatOp(ExprId e, out ExprId result)
    {
        result = default;
        if (_nat is null) return false;

        using Spine spine = SpineOf(e);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const) return false;

        NameId op = _a.ConstName(head);
        if (spine.Count != 2) return false;
        if (!IsAcceleratedNatOp(op)) return false;

        if (!TryFoldNatLit(Whnf(spine[0]), out BigInteger x)) return false;
        if (!TryFoldNatLit(Whnf(spine[1]), out BigInteger y)) return false;

        // Addition, subtraction and multiplication can build up large numerals inside a
        // recursor loop, so their results are held to the size rule. The other operations
        // never return more than their operands hold.
        if (op == _nat.Add) { result = _a.NatLit(SizedNat(x + y)); return true; }
        if (op == _nat.Mul) { result = _a.NatLit(SizedNat(MultiplyNat(x, y))); return true; }

        // Nat subtraction is truncated, not signed.
        if (op == _nat.Sub) { result = _a.NatLit(x > y ? x - y : BigInteger.Zero); return true; }

        // Division and modulus by zero are total in Lean and yield zero.
        if (op == _nat.Div) { result = _a.NatLit(y.IsZero ? BigInteger.Zero : x / y); return true; }
        if (op == _nat.Mod) { result = _a.NatLit(y.IsZero ? x : x % y); return true; }

        if (op == _nat.Gcd) { result = _a.NatLit(BigInteger.GreatestCommonDivisor(x, y)); return true; }

        if (op == _nat.Pow) { result = _a.NatLit(PowNat(x, y)); return true; }

        if (op == _nat.Beq) { result = Boolean(x == y); return true; }
        if (op == _nat.Ble) { result = Boolean(x <= y); return true; }

        // Both operands are non-negative, so the two's-complement operators of BigInteger
        // agree with the bitwise operations on natural numbers.
        if (op == _nat.Land) { result = _a.NatLit(x & y); return true; }
        if (op == _nat.Lor) { result = _a.NatLit(x | y); return true; }
        if (op == _nat.Xor) { result = _a.NatLit(x ^ y); return true; }

        if (op == _nat.ShiftLeft) { result = _a.NatLit(ShiftLeftNat(x, y)); return true; }
        if (op == _nat.ShiftRight) { result = _a.NatLit(ShiftRightNat(x, y)); return true; }

        return false;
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

    private BigInteger SizedNat(BigInteger value)
    {
        RequireNatSize(value.GetByteCount(isUnsigned: true));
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

        return x * y;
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
        long size = x.GetByteCount(isUnsigned: true);
        if (size > MaxNatBytes / k)
            throw new BudgetExceededException(
                $"Nat.pow with a base of {size:N0} bytes and exponent {k:N0} would exceed the " +
                $"largest numeral the kernel computes ({MaxNatBytes:N0} bytes).");

        return BigInteger.Pow(x, checked((int)k));
    }

    private BigInteger ShiftLeftNat(BigInteger x, BigInteger shift)
    {
        if (x.IsZero) return x;

        // `x <<< k` has about `size(x) + k / 8` bytes.
        long k = CountArgument(shift, "Nat.shiftLeft");
        RequireNatSize(x.GetByteCount(isUnsigned: true) + k / 8 + 1);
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

    /// <summary>
    /// Proves equality between symbolic <c>Nat.add</c> expressions whose right-hand tails are
    /// numerals, without expanding those numerals into successor chains.
    /// </summary>
    /// <remarks>
    /// Lean's <c>Nat.add</c> recurses on its second argument, so
    /// <c>(x + a) + b</c> is definitionally equal to <c>x + (a + b)</c> when <c>a</c> and
    /// <c>b</c> are numerals. This is intentionally a positive-only shortcut: unequal tails or
    /// any unsupported shape fall through to the ordinary equality procedure.
    /// </remarks>
    private bool TryDefEqNatAddLiteralTails(ExprId x, ExprId y)
    {
        if (_nat is null) return false;
        if (!MayHaveComparableNatAddLiteralTails(x, y)) return false;

        CanonicalNatAddLiteralTail(x, out ExprId baseX, out BigInteger tailX, out bool addX);
        CanonicalNatAddLiteralTail(y, out ExprId baseY, out BigInteger tailY, out bool addY);

        if (!addX && !addY) return false;
        if (tailX != tailY) return false;
        return IsDefEq(baseX, baseY);
    }

    /// <summary>
    /// Cheaply rejects the overwhelmingly common non-arithmetic equality before any delta work.
    /// </summary>
    private bool MayHaveComparableNatAddLiteralTails(ExprId x, ExprId y)
    {
        bool largeX = LastArgumentContainsNatLiteral(x, MinNatAddLiteralTailShortcut);
        bool largeY = LastArgumentContainsNatLiteral(y, MinNatAddLiteralTailShortcut);
        if (!largeX && !largeY)
            return false;

        ExprId hx = SpineHead(x, out _);
        ExprId hy = SpineHead(y, out _);
        bool directX = _a.Kind(hx) == ExprKind.Const && _a.ConstName(hx) == _nat!.Add;
        bool directY = _a.Kind(hy) == ExprKind.Const && _a.ConstName(hy) == _nat!.Add;

        if (directX || directY)
            return true;

        // Notation-expanded additions initially have the same transparent HAdd/Add method at
        // their heads. Requiring that agreement and a numeral somewhere in each final argument
        // keeps this hook away from unrelated delta reduction.
        if (_a.Kind(hx) != ExprKind.Const
            || _a.Kind(hy) != ExprKind.Const
            || _a.ConstName(hx) != _a.ConstName(hy))
            return false;

        return LastArgumentContainsNatLiteral(x) && LastArgumentContainsNatLiteral(y);
    }

    private bool LastArgumentContainsNatLiteral(
        ExprId term,
        BigInteger minimum = default)
    {
        if (_a.Kind(term) != ExprKind.App) return false;

        // `OfNat.ofNat Nat 57345 inst` is itself the last argument of `HAdd.hAdd`.
        // Search only that application spine, not the expression tree.
        ExprId candidate = _a.AppArg(term);
        for (int steps = 0; steps < 16; steps++)
        {
            if (_a.Kind(candidate) == ExprKind.Lit)
            {
                LiteralValue literal = _a.Literal(candidate);
                return literal.Kind == LiteralKind.Nat
                    && literal.AsBigInteger() >= minimum;
            }
            if (_a.Kind(candidate) != ExprKind.App)
                return false;

            ExprId arg = _a.AppArg(candidate);
            if (_a.Kind(arg) == ExprKind.Lit)
            {
                LiteralValue literal = _a.Literal(arg);
                if (literal.Kind == LiteralKind.Nat
                    && literal.AsBigInteger() >= minimum)
                    return true;
            }
            candidate = _a.AppFn(candidate);
        }

        return false;
    }

    /// <summary>
    /// Flattens only the right-literal tail of a symbolic <c>Nat.add</c> chain.
    /// </summary>
    private void CanonicalNatAddLiteralTail(
        ExprId term,
        out ExprId baseTerm,
        out BigInteger tail,
        out bool hadAdd)
    {
        baseTerm = term;
        tail = BigInteger.Zero;
        hadAdd = false;

        // Transparent notation/typeclass wrappers are shallow. Keep the bound defensive: a
        // wrapper that needs more delta steps simply declines this optimization.
        for (int steps = 0; steps < 64; steps++)
        {
            if (!TryExposeNatAdd(baseTerm, out ExprId left, out ExprId right, out baseTerm))
                return;
            if (!TryFoldWrappedNatLiteral(right, out BigInteger literalTail))
                return;

            tail += literalTail;
            baseTerm = left;
            hadAdd = true;
        }
    }

    private bool TryExposeNatAdd(
        ExprId term,
        out ExprId left,
        out ExprId right,
        out ExprId exposed)
    {
        left = default;
        right = default;
        exposed = term;

        for (int steps = 0; steps < 64; steps++)
        {
            exposed = WhnfCore(exposed);
            using Spine spine = SpineOf(exposed);
            ExprId head = spine.Head;
            if (_a.Kind(head) == ExprKind.Const
                && _a.ConstName(head) == _nat!.Add
                && spine.Count == 2)
            {
                left = spine[0];
                right = spine[1];
                return true;
            }

            // Expose HAdd/typeclass notation and other transparent wrappers, but never unfold
            // Nat.add itself: its unary recursion is precisely the work this shortcut avoids.
            if (_a.Kind(head) != ExprKind.Const
                || _a.ConstName(head) == _nat!.Add
                || !TryUnfoldHead(exposed, out ExprId unfolded))
                return false;

            exposed = unfolded;
        }

        return false;
    }

    private bool TryFoldWrappedNatLiteral(ExprId term, out BigInteger value)
    {
        value = default;

        for (int steps = 0; steps < 64; steps++)
        {
            term = WhnfCore(term);
            if (TryFoldNatLit(term, out value))
                return true;

            using Spine spine = SpineOf(term);
            ExprId head = spine.Head;
            if (_a.Kind(head) != ExprKind.Const
                || _a.ConstName(head) == _nat!.Add
                || !TryUnfoldHead(term, out ExprId unfolded))
                return false;

            term = unfolded;
        }

        return false;
    }

    private ExprId Boolean(bool b)
        => _a.Const(b ? _nat!.BoolTrue : _nat!.BoolFalse, ReadOnlySpan<LevelId>.Empty);

    /// <summary>
    /// Structure eta: a value of a single-constructor type equals its own reassembly.
    /// </summary>
    /// <remarks>
    /// <c>s</c> and <c>mk s.1 … s.n</c> denote the same thing, but they are not structurally
    /// equal and neither reduces to the other, so this has to be a rule of definitional
    /// equality rather than of reduction.
    /// </remarks>
    private bool TryStructEta(ExprId ctorApp, ExprId other, out ExprId expanded)
    {
        expanded = default;

        using Spine ctorSpine = SpineOf(ctorApp);
        ExprId head = ctorSpine.Head;
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstructorMeta? meta = FindConstructor(_a.ConstName(head));
        if (meta is null) return false;
        if (ctorSpine.Count != meta.NumParams + meta.NumFields) return false;
        if (!TryEtaStructureConstructor(meta.InductiveName, out NameId sole) || sole != meta.Name)
            return false;

        // Never eta-expand against another application of the same constructor: the two are
        // already comparable field by field, and rebuilding one of them would just hand the
        // spine comparison a longer version of the same question.
        using Spine otherSpine = SpineOf(other);
        ExprId otherHead = otherSpine.Head;
        if (_a.Kind(otherHead) == ExprKind.Const && _a.ConstName(otherHead) == meta.Name)
            return false;

        // The other side must actually inhabit the same structure, or reassembling it is
        // meaningless.
        ExprId otherType;
        try { otherType = Whnf(Infer(other)); }
        catch (TypeCheckException) { return false; }

        using Spine typeSpine = SpineOf(otherType);
        ExprId typeHead = typeSpine.Head;
        if (_a.Kind(typeHead) != ExprKind.Const || _a.ConstName(typeHead) != meta.InductiveName)
            return false;

        // Proofs are compared by proof irrelevance and never by their parts: projecting a
        // field out of a proof is only allowed when the field is itself a proof.
        if (IsProp(otherType)) return false;

        ExprId rebuilt = head;
        for (int i = 0; i < meta.NumParams; i++) rebuilt = _a.App(rebuilt, ctorSpine[i]);
        for (uint i = 0; i < meta.NumFields; i++)
            rebuilt = _a.App(rebuilt, _a.Proj(meta.InductiveName, i, other));

        expanded = rebuilt;
        return true;
    }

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
        try { xType = Whnf(Infer(x)); }
        catch (TypeCheckException) { return false; }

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
        try { yType = Infer(y); }
        catch (TypeCheckException) { return false; }

        return IsDefEq(xType, yType);
    }
}
