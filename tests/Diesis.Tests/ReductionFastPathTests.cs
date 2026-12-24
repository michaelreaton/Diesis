// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Fast paths of the reduction engine that answer from node records before the full rules.
/// </summary>
/// <remarks>
/// The offset rule needs a zero or a successor on both sides, the arithmetic acceleration needs
/// an admitted operation, and a field of a string literal needs the literal's expansion. Each
/// test pairs an accepted comparison with one the shortcut must not decide by itself.
/// </remarks>
public abstract class ReductionFastPathTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
            TestBuiltins.Reserve(Names, Arena, Tc).AddNat().AddAdd();
            ExprId natToNat = Arena.Forall(N("_"), C("Nat"), C("Nat"));
            Tc.AddDeclaration(ConstantKind.Definition, N("wrappedNat"), [], natToNat,
                Arena.Lam(N("n"), C("Nat"), Arena.BVar(0)));
            Tc.AddDeclaration(ConstantKind.Definition, N("defZero"), [], C("Nat"), Arena.NatLit(0UL));
            Tc.AddDeclaration(ConstantKind.Axiom, N("x"), [], C("Nat"), null);
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Succ(ExprId e) => Arena.App(C(Sub("Nat", "succ")), e);
        public ExprId Wrapped(ExprId e) => Arena.App(C("wrappedNat"), e);
        public ExprId Lit(ulong v) => Arena.NatLit(v);
        public ExprId App2(ExprId f, ExprId a, ExprId b) => Arena.App(Arena.App(f, a), b);
    }

    /// <summary>A unary application of another function is no successor until it reduces.</summary>
    [Fact]
    public void Offsets_wait_for_unary_applications_of_other_functions()
    {
        var f = new Fixture(UseValueChecker);
        ExprId zero = f.C(f.Sub("Nat", "zero"));

        Assert.True(f.Tc.IsDefEq(f.Wrapped(f.Lit(5)), f.Succ(f.Wrapped(f.Lit(4)))));
        Assert.True(f.Tc.IsDefEq(f.Succ(f.Wrapped(f.Lit(4))), f.Wrapped(f.Lit(5))));
        Assert.True(f.Tc.IsDefEq(f.Succ(f.Wrapped(f.C("x"))), f.Succ(f.C("x"))));
        Assert.True(f.Tc.IsDefEq(f.C("defZero"), zero));
        Assert.True(f.Tc.IsDefEq(f.Lit(0), f.C("defZero")));

        Assert.False(f.Tc.IsDefEq(f.Wrapped(f.Lit(5)), f.Succ(f.Wrapped(f.Lit(5)))));
        Assert.False(f.Tc.IsDefEq(f.Succ(f.C("x")), f.Wrapped(f.Lit(0))));
        Assert.False(f.Tc.IsDefEq(f.C("x"), zero));
        Assert.False(f.Tc.IsDefEq(f.Lit(0), f.Succ(f.Wrapped(f.C("x")))));
        Assert.False(f.Tc.IsDefEq(f.C("defZero"), f.Succ(f.C("x"))));
    }

    /// <summary>A definition whose name shares its low bits with Nat.add still unfolds.</summary>
    [Fact]
    public void A_name_sharing_low_bits_with_an_accelerated_operation_is_not_accelerated()
    {
        var f = new Fixture(UseValueChecker);
        NameId add = f.Sub("Nat", "add");
        NameId fake = default;
        for (int i = 0; i < 4096 && fake.IsAnonymous; i++)
        {
            NameId candidate = f.N($"fakeOp{i}");
            if ((candidate.Value & 63) == (add.Value & 63) && candidate != add) fake = candidate;
        }
        Assert.False(fake.IsAnonymous);
        ExprId natToNatToNat = f.Arena.Forall(f.N("_"), f.C("Nat"), f.Arena.Forall(f.N("_"), f.C("Nat"), f.C("Nat")));
        f.Tc.AddDeclaration(ConstantKind.Definition, fake, [], natToNatToNat,
            f.Arena.Lam(f.N("a"), f.C("Nat"), f.Arena.Lam(f.N("b"), f.C("Nat"), f.Arena.BVar(1))));

        ExprId fakeCall = f.App2(f.C(fake), f.Lit(2), f.Lit(3));
        ExprId addCall = f.App2(f.C(add), f.Lit(2), f.Lit(3));
        Assert.Equal(f.Lit(2), f.Tc.Whnf(fakeCall));
        Assert.Equal(f.Lit(5), f.Tc.Whnf(addCall));
        Assert.True(f.Tc.IsDefEq(fakeCall, f.Lit(2)));
        Assert.False(f.Tc.IsDefEq(fakeCall, f.Lit(5)));
        Assert.False(f.Tc.IsDefEq(fakeCall, addCall));
    }

    /// <summary>A field of a string literal is read from its expansion, and only from it.</summary>
    [Fact]
    public void A_field_of_a_string_literal_comes_from_its_expansion()
    {
        LeanCorePrelude p = LeanCorePrelude.Load(UseValueChecker);
        ExprArena a = p.Arena;
        NameTable nt = p.Names;
        LevelId l0 = LevelArena.Zero, l1 = p.Levels.Literal(1);
        ExprId C(params string[] parts) => a.Const(nt.FromParts(parts), ReadOnlySpan<LevelId>.Empty);
        ExprId CL(LevelId[] ls, params string[] parts) => a.Const(nt.FromParts(parts), ls);
        ExprId Ap(ExprId fn, params ExprId[] args)
        {
            ExprId acc = fn;
            foreach (ExprId arg in args) acc = a.App(acc, arg);
            return acc;
        }
        NameId str = nt.FromParts("String");
        ExprId Bytes(ExprId s) => a.Proj(str, 0, s);
        ExprId nilChar = Ap(CL([l0], "List", "nil"), C("Char"));
        ExprId OfList(ulong c) => Ap(C("String", "ofList"),
            Ap(CL([l0], "List", "cons"), C("Char"), Ap(C("Char", "ofNat"), a.NatLit(c)), nilChar));
        ExprId EqBytes(ExprId lhs, ExprId rhs) => Ap(CL([l1], "Eq"), C("ByteArray"), lhs, rhs);
        ExprId Refl(ExprId e) => Ap(CL([l1], "Eq", "refl"), C("ByteArray"), e);

        DriverStack.Run(() =>
        {
            p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("okStrField"), [],
                EqBytes(Bytes(a.StrLit("a")), Bytes(OfList(97))), Refl(Bytes(a.StrLit("a"))));
            Assert.Throws<TypeCheckException>(() =>
                p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("badStrField"), [],
                    EqBytes(Bytes(a.StrLit("a")), Bytes(OfList(98))), Refl(Bytes(a.StrLit("a")))));
        });
    }
}

public sealed class ReductionFastPathTests(ValueKernelClassGuard guard) : ReductionFastPathTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ReductionFastPathTests_TermKernel(ValueKernelClassGuard guard) : ReductionFastPathTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
