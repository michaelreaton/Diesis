using System;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The arithmetic the kernel computes directly on numerals, against the values Lean's
/// definitions give.
/// </summary>
public class NatArithmeticTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena);
            Tc.MotiveUniverse = Names.FromParts("u");

            Tc.AddInductive(
                new InductiveDecl(N("Nat"), [], Arena.Sort(Levels.Literal(1)), 0, 0,
                [
                    new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
                    new ConstructorDecl(Sub("Nat", "succ"),
                        Arena.Forall(N("_"), C("Nat"), C("Nat"))),
                ]),
                Sub("Nat", "rec"));

            // Each operation is a constant with no definition, so a result can only come
            // from the kernel's own arithmetic.
            ExprId binary = Arena.Forall(N("_"), C("Nat"), Arena.Forall(N("_"), C("Nat"), C("Nat")));
            foreach (string op in Operations)
                Tc.AddDeclaration(ConstantKind.Axiom, Sub("Nat", op), [], binary, null);

            Tc.SetNatOps(new NatOps
            {
                Zero = Sub("Nat", "zero"),
                Succ = Sub("Nat", "succ"),
                Add = Sub("Nat", "add"),
                Sub = Sub("Nat", "sub"),
                Mul = Sub("Nat", "mul"),
                Div = Sub("Nat", "div"),
                Mod = Sub("Nat", "mod"),
                Pow = Sub("Nat", "pow"),
                Gcd = Sub("Nat", "gcd"),
                Land = Sub("Nat", "land"),
                Lor = Sub("Nat", "lor"),
                Xor = Sub("Nat", "xor"),
                ShiftLeft = Sub("Nat", "shiftLeft"),
                ShiftRight = Sub("Nat", "shiftRight"),
                BoolTrue = N("Bool.true"),
                BoolFalse = N("Bool.false"),
            });
            Tc.SetLiteralTypes(N("Nat"), N("String"));
        }

        public static readonly string[] Operations =
        [
            "add", "sub", "mul", "div", "mod", "pow", "gcd",
            "land", "lor", "xor", "shiftLeft", "shiftRight",
        ];

        public ExprId Apply(string op, BigInteger a, BigInteger b)
            => Arena.App(Arena.App(C(Sub("Nat", op)), Arena.NatLit(a)), Arena.NatLit(b));

        public BigInteger? Value(ExprId e)
        {
            ExprId r = Tc.Whnf(e);
            if (Arena.Kind(r) != ExprKind.Lit) return null;
            return Arena.Literal(r).AsBigInteger();
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
    }

    private static readonly BigInteger TwoTo64 = BigInteger.Pow(2, 64);

    [Theory]
    [InlineData("land", "12", "10", "8")]
    [InlineData("lor", "12", "10", "14")]
    [InlineData("xor", "12", "10", "6")]
    [InlineData("land", "340282366920938463463374607431768211455", "18446744073709551616", "18446744073709551616")]
    [InlineData("xor", "18446744073709551616", "18446744073709551616", "0")]
    [InlineData("lor", "18446744073709551616", "1", "18446744073709551617")]
    [InlineData("shiftLeft", "5", "3", "40")]
    [InlineData("shiftLeft", "1", "64", "18446744073709551616")]
    [InlineData("shiftRight", "40", "3", "5")]
    [InlineData("shiftRight", "18446744073709551616", "64", "1")]
    [InlineData("shiftRight", "18446744073709551616", "65", "0")]
    [InlineData("shiftRight", "0", "7", "0")]
    [InlineData("pow", "0", "0", "1")]
    [InlineData("pow", "0", "5", "0")]
    [InlineData("pow", "1", "4294967295", "1")]
    [InlineData("pow", "2", "64", "18446744073709551616")]
    [InlineData("sub", "3", "5", "0")]
    [InlineData("div", "7", "0", "0")]
    [InlineData("mod", "7", "0", "7")]
    public void An_operation_on_two_numerals_is_computed(string op, string a, string b, string expected)
    {
        var f = new Fixture();

        BigInteger? value = f.Value(f.Apply(op, BigInteger.Parse(a), BigInteger.Parse(b)));

        Assert.Equal(BigInteger.Parse(expected), value);
    }

    /// <summary>The bitwise operations agree with their definition, bit by bit.</summary>
    [Fact]
    public void Bitwise_operations_agree_with_the_bits_of_their_operands()
    {
        var f = new Fixture();
        var random = new Random(20261210);

        for (int round = 0; round < 200; round++)
        {
            BigInteger a = RandomNat(random, random.Next(0, 200));
            BigInteger b = RandomNat(random, random.Next(0, 200));
            int bits = (int)Math.Max((long)a.GetBitLength(), (long)b.GetBitLength());

            BigInteger and = 0, or = 0, xor = 0;
            for (int i = 0; i < bits; i++)
            {
                bool x = !((a >> i) & 1).IsZero;
                bool y = !((b >> i) & 1).IsZero;
                if (x && y) and += BigInteger.One << i;
                if (x || y) or += BigInteger.One << i;
                if (x != y) xor += BigInteger.One << i;
            }

            Assert.Equal(and, f.Value(f.Apply("land", a, b)));
            Assert.Equal(or, f.Value(f.Apply("lor", a, b)));
            Assert.Equal(xor, f.Value(f.Apply("xor", a, b)));

            int k = random.Next(0, 90);
            Assert.Equal(a * BigInteger.Pow(2, k), f.Value(f.Apply("shiftLeft", a, k)));
            Assert.Equal(a / BigInteger.Pow(2, k), f.Value(f.Apply("shiftRight", a, k)));
        }
    }

    /// <summary>A shift count beyond a machine word still has a value when nothing is built.</summary>
    /// <remarks>
    /// <c>42 >>> 2^64</c> and <c>0 &lt;&lt;&lt; 2^64</c> are both zero. A kernel that narrows the
    /// count to 64 bits, or computes <c>2^count</c> first, gets neither.
    /// </remarks>
    [Fact]
    public void A_shift_by_more_than_a_machine_word_is_zero_when_no_bits_remain()
    {
        var f = new Fixture();

        Assert.Equal(BigInteger.Zero, f.Value(f.Apply("shiftRight", 42, TwoTo64)));
        Assert.Equal(BigInteger.Zero, f.Value(f.Apply("shiftLeft", 0, TwoTo64)));
    }

    /// <summary>A result too large to hold is declined, not computed and not called false.</summary>
    [Theory]
    [InlineData("shiftLeft", "1", "18446744073709551616")]
    [InlineData("shiftLeft", "1", "4294967295")]
    [InlineData("pow", "2", "18446744073709551616")]
    [InlineData("pow", "2", "4294967295")]
    public void A_numeral_beyond_the_size_rule_is_declined(string op, string a, string b)
    {
        var f = new Fixture();

        Assert.Throws<BudgetExceededException>(
            () => f.Tc.Whnf(f.Apply(op, BigInteger.Parse(a), BigInteger.Parse(b))));
    }

    /// <summary>The size rule is about the result, so it moves with the setting.</summary>
    [Fact]
    public void The_size_rule_applies_to_the_result_of_addition_and_multiplication()
    {
        var f = new Fixture();
        f.Tc.MaxNatBytes = 16;

        BigInteger big = BigInteger.Pow(2, 120);

        Assert.Equal(big + 1, f.Value(f.Apply("add", big, 1)));
        Assert.Throws<BudgetExceededException>(() => f.Tc.Whnf(f.Apply("mul", big, big)));
        Assert.Throws<BudgetExceededException>(() => f.Tc.Whnf(f.Apply("add", big * 255, big * 255)));
        Assert.Equal(BigInteger.Zero, f.Value(f.Apply("mul", big, 0)));
    }

    private static BigInteger RandomNat(Random random, int bits)
    {
        BigInteger value = 0;
        for (int i = 0; i < bits; i++)
            if (random.Next(2) == 1) value += BigInteger.One << i;
        return value;
    }
}
