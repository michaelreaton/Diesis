// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Each way a file could give a built-in's name a declaration that is not the built-in, and what
/// the kernel does with the name afterwards.
/// </summary>
/// <remarks>
/// A reserved name is admitted only as the declaration Lean's core library gives it, and the
/// kernel computes with a built-in only once it has been admitted that way. These cases go
/// through the kernel's API; <see cref="BuiltinExportTests"/> runs whole files through the driver.
/// </remarks>
public abstract class BuiltinValidationTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public TestBuiltins B { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
            B = TestBuiltins.Reserve(Names, Arena, Tc);
        }

        public NameId N(params string[] parts) => Names.FromParts(parts);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId C(params string[] parts) => C(N(parts));
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Lam(ExprId type, ExprId body) => Arena.Lam(N("_"), type, body);

        public ExprId Ap(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public void Inductive(NameId name, ExprId type, params (NameId Name, ExprId Type)[] ctors)
            => Tc.AddInductive(
                new InductiveDecl(name, [], type, 0, 0, Array.ConvertAll(ctors, c => new ConstructorDecl(c.Name, c.Type))),
                Names.Str(name, "rec"));

        /// <summary>Whether a numeral has a type, which it has only once Nat is the built-in.</summary>
        public bool NumeralsHaveAType()
        {
            try
            {
                Tc.Infer(Arena.NatLit(3UL));
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }
    }

    private static void AssertNotTheBuiltin(Action declare)
    {
        Exception ex = Assert.ThrowsAny<Exception>(declare);
        Assert.Contains("is reserved for a built-in", ex.Message, StringComparison.Ordinal);
    }

    // ---- literals ------------------------------------------------------------

    [Fact]
    public void A_numeral_has_a_type_only_once_Nat_is_admitted()
    {
        var f = NewFixture();
        Assert.False(f.NumeralsHaveAType());
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.Arena.StrLit("x")));

        f.B.AddNat();

        Assert.True(f.NumeralsHaveAType());
        Assert.Equal(f.B.Nat, f.Tc.Infer(f.Arena.NatLit(3UL)));
        // A string literal needs Char.ofNat and String.ofList as well.
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.Arena.StrLit("x")));
    }

    /// <summary>The reference checker reads the same admitted names, so it is protected alike.</summary>
    [Fact]
    public void The_reference_checker_gives_a_numeral_no_type_until_Nat_is_admitted()
    {
        var f = NewFixture();
        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        Assert.ThrowsAny<Exception>(() => reference.Infer(f.Arena.NatLit(3UL)));

        f.B.AddNat();

        Assert.Equal(f.B.Nat, reference.Infer(f.Arena.NatLit(3UL)));
    }

    [Fact]
    public void Lean_s_own_declarations_make_every_built_in_trusted()
    {
        LeanCorePrelude lean = LeanCorePrelude.Load(UseValueChecker);

        Assert.Equal((24, 24), lean.Tc.BuiltinCounts);
        Assert.Equal(lean.C("Nat"), lean.Tc.Infer(lean.Arena.NatLit(3UL)));
        Assert.Equal(lean.C("String"), lean.Tc.Infer(lean.Arena.StrLit("ab")));
    }

    // ---- Nat and Bool ------------------------------------------------------------

    public static TheoryData<string> NatShapes =>
    [
        "axiom", "opaque", "in Prop", "constructors swapped", "a third constructor",
        "succ of two arguments", "constructor renamed", "with a parameter", "mutual",
    ];

    /// <summary>A Nat that is not Lean's is rejected, and numerals stay without a type.</summary>
    [Theory]
    [MemberData(nameof(NatShapes))]
    public void A_Nat_that_is_not_Lean_s_is_rejected(string shape)
    {
        var f = NewFixture();
        NameId nat = f.B.Names.Nat, zero = f.B.Names.NatZero, succ = f.B.Names.NatSucc;
        ExprId self = f.C(nat);
        ExprId arrow = f.B.Arrow(self, self);

        AssertNotTheBuiltin(() =>
        {
            switch (shape)
            {
                case "axiom":
                    f.Tc.AddDeclaration(ConstantKind.Axiom, nat, [], f.Type0, null);
                    break;
                case "opaque":
                    f.Tc.AddDeclaration(ConstantKind.Opaque, nat, [], f.Type0, f.Prop, ReducibilityKind.Opaque);
                    break;
                case "in Prop":
                    f.Inductive(nat, f.Prop, (zero, self), (succ, arrow));
                    break;
                case "constructors swapped":
                    f.Inductive(nat, f.Type0, (succ, arrow), (zero, self));
                    break;
                case "a third constructor":
                    f.Inductive(nat, f.Type0, (zero, self), (succ, arrow), (f.N("Nat", "two"), self));
                    break;
                case "succ of two arguments":
                    f.Inductive(nat, f.Type0, (zero, self), (succ, f.B.Arrow(self, f.B.Arrow(self, self))));
                    break;
                case "constructor renamed":
                    f.Inductive(nat, f.Type0, (zero, self), (f.N("Nat", "next"), arrow));
                    break;
                case "with a parameter":
                    f.Tc.AddInductive(new InductiveDecl(nat, [], f.B.Arrow(f.Type0, f.Type0), 1, 0,
                    [
                        new ConstructorDecl(zero, f.Arena.Forall(f.N("α"), f.Type0, f.Arena.App(self, f.Arena.BVar(0)))),
                        new ConstructorDecl(succ, f.Arena.Forall(f.N("α"), f.Type0,
                            f.B.Arrow(f.Arena.App(self, f.Arena.BVar(0)), f.Arena.App(self, f.Arena.BVar(1))))),
                    ]), f.N("Nat", "rec"));
                    break;
                case "mutual":
                    NameId other = f.N("Other");
                    f.Tc.AddInductiveFamily(
                    [
                        new InductiveDecl(nat, [], f.Type0, 0, 0,
                            [new ConstructorDecl(zero, self), new ConstructorDecl(succ, arrow)]),
                        new InductiveDecl(other, [], f.Type0, 0, 0,
                            [new ConstructorDecl(f.N("Other", "mk"), f.C(other))]),
                    ], [f.N("Nat", "rec"), f.N("Other", "rec")], _ => NameId.Anonymous);
                    break;
                default:
                    throw new ArgumentException(shape);
            }
        });

        Assert.False(f.Env.Contains(nat));
        Assert.False(f.Tc.IsTrustedBuiltin(nat));
        Assert.False(f.NumeralsHaveAType());

        // Lean's Nat is still admitted afterwards.
        f.B.AddNat();
        Assert.True(f.NumeralsHaveAType());
    }

    /// <summary>Another type cannot take Nat's constructor names.</summary>
    [Fact]
    public void Another_type_cannot_declare_a_constructor_named_Nat_zero()
    {
        var f = NewFixture();
        NameId other = f.N("Other");

        AssertNotTheBuiltin(() => f.Inductive(other, f.Type0, (f.B.Names.NatZero, f.C(other))));
        Assert.False(f.Env.Contains(other));
    }

    /// <summary><c>Bool.true</c> first would make every comparison answer the other way.</summary>
    [Fact]
    public void A_Bool_with_its_constructors_swapped_is_rejected()
    {
        var f = NewFixture();
        NameId boolean = f.B.Names.Bool;

        AssertNotTheBuiltin(() => f.Inductive(boolean, f.Type0,
            (f.B.Names.BoolTrue, f.C(boolean)), (f.B.Names.BoolFalse, f.C(boolean))));
        Assert.False(f.Tc.IsTrustedBuiltin(boolean));

        f.B.AddBool();
        Assert.True(f.Tc.IsTrustedBuiltin(boolean));
    }

    /// <summary>A built-in withdrawn with the admission it was part of is no longer trusted.</summary>
    [Fact]
    public void A_withdrawn_Nat_is_no_longer_trusted()
    {
        var f = NewFixture();
        using (f.Tc.OpenAdmission())
        {
            f.B.AddNat();
            Assert.True(f.NumeralsHaveAType());
        }

        Assert.False(f.Env.Contains(f.B.Names.Nat));
        Assert.False(f.Tc.IsTrustedBuiltin(f.B.Names.Nat));
        Assert.False(f.NumeralsHaveAType());
    }

    // ---- operations ---------------------------------------------------------------

    /// <summary>The operations are definitions; an axiom or an opaque constant is not the built-in.</summary>
    [Theory]
    [InlineData(ConstantKind.Axiom)]
    [InlineData(ConstantKind.Opaque)]
    public void An_operation_that_is_not_a_definition_is_rejected(object ofKind)
    {
        var kind = (ConstantKind)ofKind;
        var f = NewFixture();
        f.B.AddNat();
        ExprId add = f.B.AddValue;

        AssertNotTheBuiltin(() => f.Tc.AddDeclaration(kind, f.B.Names.NatAdd, [], f.B.BinaryNat,
            kind == ConstantKind.Axiom ? null : add, ReducibilityKind.Opaque));

        Assert.False(f.Env.Contains(f.B.Names.NatAdd));
    }

    [Fact]
    public void An_operation_declared_before_Nat_is_rejected()
    {
        var f = NewFixture();
        NameId nat = f.N("N");
        f.Inductive(nat, f.Type0, (f.N("N", "zero"), f.C(nat)), (f.N("N", "succ"), f.B.Arrow(f.C(nat), f.C(nat))));
        ExprId binary = f.B.Arrow(f.C(nat), f.B.Arrow(f.C(nat), f.C(nat)));

        AssertNotTheBuiltin(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.NatAdd, [], binary,
            f.Lam(f.C(nat), f.Lam(f.C(nat), f.Arena.BVar(1)))));
    }

    [Fact]
    public void An_operation_declared_before_the_one_its_equations_use_is_rejected()
    {
        var f = NewFixture();
        f.B.AddNat();

        // A multiplication that is right, by an addition of its own. Nat.mul's equations are
        // stated with Nat.add, which is not there yet, so it cannot be checked.
        NameId myAdd = f.N("myAdd");
        f.Tc.AddDeclaration(ConstantKind.Definition, myAdd, [], f.B.BinaryNat, f.B.AddValue);
        AssertNotTheBuiltin(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.NatMul, [], f.B.BinaryNat,
            f.B.Recursion(f.B.Zero, f.Ap(f.C(myAdd), f.Arena.BVar(0), f.Arena.BVar(3)))));
        Assert.False(f.Env.Contains(f.B.Names.NatMul));

        f.B.AddAdd().AddMul();
        Assert.True(f.Tc.IsTrustedBuiltin(f.B.Names.NatMul));
    }

    [Fact]
    public void An_operation_with_a_universe_parameter_is_rejected()
    {
        var f = NewFixture();
        f.B.AddNat();

        AssertNotTheBuiltin(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.NatAdd, [f.N("v")],
            f.B.BinaryNat, f.B.AddValue));
    }

    /// <summary>
    /// A second declaration of a built-in is refused as any repeated name is, and the first
    /// stays the built-in.
    /// </summary>
    [Fact]
    public void A_built_in_declared_twice_keeps_its_first_declaration()
    {
        var f = NewFixture();
        f.B.AddNat().AddAdd();

        Assert.ThrowsAny<Exception>(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.NatAdd, [],
            f.B.BinaryNat, f.Lam(f.B.Nat, f.Lam(f.B.Nat, f.Arena.BVar(1)))));

        Assert.True(f.Tc.IsTrustedBuiltin(f.B.Names.NatAdd));
        Assert.Equal(f.Arena.NatLit(4UL),
            f.Tc.Whnf(f.Ap(f.C(f.B.Names.NatAdd), f.Arena.NatLit(2UL), f.Arena.NatLit(2UL))));
    }

    /// <summary>
    /// The reserved name is the hierarchical <c>Nat.add</c>. A single component spelled
    /// <c>Nat.add</c>, or <c>Nat.add</c> inside another namespace, is an ordinary constant the
    /// kernel does not compute with.
    /// </summary>
    [Fact]
    public void Names_that_only_look_like_a_built_in_are_ordinary_constants()
    {
        var f = NewFixture();
        f.B.AddNat();
        NameId oneComponent = f.Names.Str(NameId.Anonymous, "Nat.add");
        NameId nested = f.N("Foo", "Nat", "add");

        foreach (NameId name in new[] { oneComponent, nested })
        {
            Assert.False(f.Tc.IsReservedName(name));
            f.Tc.AddDeclaration(ConstantKind.Axiom, name, [], f.B.BinaryNat, null);
            ExprId sum = f.Ap(f.C(name), f.Arena.NatLit(2UL), f.Arena.NatLit(2UL));
            Assert.Equal(sum, f.Tc.Whnf(sum));
            Assert.False(f.Tc.IsDefEq(sum, f.Arena.NatLit(4UL)));
        }
    }

    // ---- annotations ----------------------------------------------------------------

    /// <summary>
    /// The annotation gadgets are stripped from binder types by name, which is sound only when
    /// each is the identity on its first argument.
    /// </summary>
    [Fact]
    public void An_annotation_that_is_not_the_identity_is_rejected()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));

        // autoParam.{u} (α : Sort u) (β : Sort u) : Sort u := β
        AssertNotTheBuiltin(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.AutoParam, [u],
            f.B.Arrow(sortU, f.B.Arrow(sortU, sortU)), f.Lam(sortU, f.Lam(sortU, f.Arena.BVar(0)))));
        Assert.False(f.Tc.IsTrustedBuiltin(f.B.Names.AutoParam));

        // outParam (α : Type) : Type := α, without Lean's universe parameter.
        AssertNotTheBuiltin(() => f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.OutParam, [],
            f.B.Arrow(f.Type0, f.Type0), f.Lam(f.Type0, f.Arena.BVar(0))));

        // outParam.{u} (α : Sort u) : Sort u := α is Lean's.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.B.Names.OutParam, [u],
            f.B.Arrow(sortU, sortU), f.Lam(sortU, f.Arena.BVar(0)));
        Assert.True(f.Tc.IsTrustedBuiltin(f.B.Names.OutParam));
    }

    // ---- reservation ------------------------------------------------------------------

    [Fact]
    public void The_built_ins_cannot_be_reserved_after_one_of_them_was_declared()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), arena) { UseValueChecker = UseValueChecker };
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("Nat"), [], arena.Sort(levels.Literal(1)), null);

        Assert.Throws<InvalidOperationException>(() => TestBuiltins.Reserve(names, arena, tc));
        Assert.False(tc.IsReservedName(names.FromParts("Nat")));
    }

    [Fact]
    public void The_built_ins_are_reserved_once()
    {
        var f = NewFixture();

        Assert.Throws<InvalidOperationException>(() => f.Tc.ReserveBuiltins(f.B.Names));
    }
}

public sealed class BuiltinValidationTests(ValueKernelClassGuard guard) : BuiltinValidationTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class BuiltinValidationTests_TermKernel(ValueKernelClassGuard guard) : BuiltinValidationTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
