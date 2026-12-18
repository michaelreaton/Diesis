using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>Calibration of the boundary between projections and definitional structure eta.</summary>
public abstract class StructureEtaTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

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
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
        }

        public NameId N(string name) => Names.FromParts(name);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string name) => Arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId name) => Arena.Const(name, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }
    }

    [Fact]
    public void Nonrecursive_singleton_inductive_has_definitional_eta()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("D"), [], f.Type0, null);
        ExprId box = f.C("Box");
        NameId mkName = f.Sub("Box", "mk");
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Box"), [], f.Type0, 0, 0,
                [new ConstructorDecl(mkName, f.Arrow(f.C("D"), box))]),
            f.Sub("Box", "rec"));

        ExprId value = f.Axiom("box", box);
        ExprId rebuilt = f.Arena.App(f.C(mkName), f.Arena.Proj(f.N("Box"), 0, value));

        Assert.True(f.Tc.TryStructureConstructor(f.N("Box"), out _));
        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("Box"), out _));
        Assert.True(f.Tc.IsDefEq(rebuilt, value));
        Assert.True(f.Tc.IsDefEq(value, rebuilt));

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("R"), [], f.Type0, null);
        ExprId motive = f.Arena.Lam(f.N("_"), box, f.C("R"));
        ExprId minor = f.Axiom("minor", f.Arrow(f.C("D"), f.C("R")));
        ExprId recursor = f.Arena.Const(f.Sub("Box", "rec"), [f.Levels.Literal(1)]);
        ExprId recursorApp = f.Arena.App(f.Arena.App(f.Arena.App(recursor, motive), minor), value);
        Assert.Equal(f.Arena.App(minor, f.Arena.Proj(f.N("Box"), 0, value)),
            f.Tc.Whnf(recursorApp));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.True(reference.IsDefEq(rebuilt, value));
        Assert.True(reference.IsDefEq(value, rebuilt));
        Assert.Equal(f.Tc.Whnf(recursorApp), reference.Whnf(recursorApp));
    }

    [Fact]
    public void Recursive_singleton_inductive_keeps_projections_without_eta()
    {
        var f = NewFixture();
        ExprId node = f.C("Node");
        NameId mkName = f.Sub("Node", "mk");
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Node"), [], f.Type0, 0, 0,
                [new ConstructorDecl(mkName, f.Arrow(node, node))]),
            f.Sub("Node", "rec"));

        ExprId value = f.Axiom("node", node);
        ExprId projected = f.Arena.Proj(f.N("Node"), 0, value);
        ExprId rebuilt = f.Arena.App(f.C(mkName), projected);

        Assert.True(f.Tc.TryStructureConstructor(f.N("Node"), out _));
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("Node"), out _));
        Assert.Equal(node, f.Tc.Infer(projected));
        Assert.Equal(value, f.Tc.Whnf(f.Arena.Proj(f.N("Node"), 0,
            f.Arena.App(f.C(mkName), value))));
        Assert.False(f.Tc.IsDefEq(rebuilt, value));
        Assert.False(f.Tc.IsDefEq(value, rebuilt));

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("R"), [], f.Type0, null);
        ExprId motive = f.Arena.Lam(f.N("_"), node, f.C("R"));
        ExprId minor = f.Axiom("minor",
            f.Arrow(node, f.Arrow(f.C("R"), f.C("R"))));
        ExprId recursor = f.Arena.Const(f.Sub("Node", "rec"), [f.Levels.Literal(1)]);
        ExprId recursorApp = f.Arena.App(f.Arena.App(f.Arena.App(recursor, motive), minor), value);
        Assert.Equal(recursorApp, f.Tc.Whnf(recursorApp));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.False(reference.IsDefEq(rebuilt, value));
        Assert.False(reference.IsDefEq(value, rebuilt));
        Assert.Equal(recursorApp, reference.Whnf(recursorApp));
    }

    [Fact]
    public void Nonrecursive_fieldless_singleton_has_unit_like_eta_in_both_kernels()
    {
        var f = NewFixture();
        f.Tc.AddInductive(
            new InductiveDecl(f.N("UnitLike"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("UnitLike", "mk"), f.C("UnitLike"))]),
            f.Sub("UnitLike", "rec"));

        ExprId left = f.Axiom("left", f.C("UnitLike"));
        ExprId right = f.Axiom("right", f.C("UnitLike"));

        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("UnitLike"), out _));
        Assert.True(f.Tc.IsDefEq(left, right));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.True(reference.IsDefEq(left, right));
    }

    /// <summary>
    /// The unit-like rule makes two terms equal only when they inhabit the same fieldless
    /// structure: the rule compares the two types, and without that comparison an inhabitant
    /// of one unit type would equal anything that has a type at all.
    /// </summary>
    [Fact]
    public void Inhabitants_of_two_different_unit_like_types_are_not_equal_in_either_kernel()
    {
        var f = NewFixture();
        foreach (string name in new[] { "UnitA", "UnitB" })
        {
            f.Tc.AddInductive(
                new InductiveDecl(f.N(name), [], f.Type0, 0, 0,
                    [new ConstructorDecl(f.Sub(name, "mk"), f.C(name))]),
                f.Sub(name, "rec"));
        }

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("D"), [], f.Type0, null);
        ExprId a = f.Axiom("a", f.C("UnitA"));
        ExprId b = f.Axiom("b", f.C("UnitB"));
        ExprId d = f.Axiom("d", f.C("D"));
        ExprId mkA = f.C(f.Sub("UnitA", "mk"));
        ExprId mkB = f.C(f.Sub("UnitB", "mk"));

        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("UnitA"), out _));
        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("UnitB"), out _));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();

        // The rule itself still holds within one type, a variable against the constructor.
        Assert.True(f.Tc.IsDefEq(a, mkA));
        Assert.True(reference.IsDefEq(a, mkA));

        (ExprId, ExprId)[] different = [(a, b), (a, mkB), (mkA, b), (mkA, mkB), (a, d), (mkA, d)];
        foreach ((ExprId left, ExprId right) in different)
        {
            Assert.False(f.Tc.IsDefEq(left, right));
            Assert.False(f.Tc.IsDefEq(right, left));
            Assert.False(reference.IsDefEq(left, right));
            Assert.False(reference.IsDefEq(right, left));
        }
    }

    [Fact]
    public void Mutual_recursive_singletons_keep_projections_without_eta()
    {
        var f = NewFixture();
        f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "mk"), f.Arrow(f.C("B"), f.C("A")))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(f.C("A"), f.C("B")))]),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        ExprId value = f.Axiom("a", f.C("A"));
        ExprId projected = f.Arena.Proj(f.N("A"), 0, value);
        ExprId rebuilt = f.Arena.App(f.C(f.Sub("A", "mk")), projected);

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out _));
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("A"), out _));
        Assert.Equal(f.C("B"), f.Tc.Infer(projected));
        Assert.False(f.Tc.IsDefEq(rebuilt, value));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.False(reference.IsDefEq(rebuilt, value));
    }

    [Fact]
    public void Every_member_of_a_recursive_mutual_block_is_eta_disabled()
    {
        var f = NewFixture();
        f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "mk"), f.C("A"))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(f.C("B"), f.C("B")))]),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        ExprId left = f.Axiom("left", f.C("A"));
        ExprId right = f.Axiom("right", f.C("A"));

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out _));
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("A"), out _));
        Assert.False(f.Tc.IsDefEq(left, right));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.False(reference.IsDefEq(left, right));
    }

    [Fact]
    public void Nonrecursive_mutual_members_preserve_eta()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("D"), [], f.Type0, null);
        f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "mk"), f.Arrow(f.C("D"), f.C("A")))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(f.C("D"), f.C("B")))]),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        ExprId value = f.Axiom("a", f.C("A"));
        ExprId rebuilt = f.Arena.App(f.C(f.Sub("A", "mk")),
            f.Arena.Proj(f.N("A"), 0, value));

        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("A"), out _));
        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("B"), out _));
        Assert.True(f.Tc.IsDefEq(value, rebuilt));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.True(reference.IsDefEq(value, rebuilt));
    }

    [Fact]
    public void Field_carrying_member_of_recursive_mutual_block_is_eta_disabled()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("D"), [], f.Type0, null);
        f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "mk"), f.Arrow(f.C("D"), f.C("A")))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(f.C("B"), f.C("B")))]),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        ExprId value = f.Axiom("a", f.C("A"));
        ExprId rebuilt = f.Arena.App(f.C(f.Sub("A", "mk")),
            f.Arena.Proj(f.N("A"), 0, value));

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out _));
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("A"), out _));
        Assert.Equal(f.C("D"), f.Tc.Infer(f.Arena.Proj(f.N("A"), 0, value)));
        Assert.False(f.Tc.IsDefEq(value, rebuilt));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.False(reference.IsDefEq(value, rebuilt));
    }

    [Fact]
    public void Mutual_recursion_disables_eta_for_each_recursive_member()
    {
        var f = NewFixture();
        f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("A", "mk"), f.Arrow(f.C("B"), f.C("A")))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(f.C("A"), f.C("B")))]),
        ], [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        ExprId value = f.Axiom("a", f.C("A"));
        ExprId projected = f.Arena.Proj(f.N("A"), 0, value);
        ExprId rebuilt = f.Arena.App(f.C(f.Sub("A", "mk")), projected);

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out _));
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("A"), out _));
        Assert.True(f.Tc.TryStructureConstructor(f.N("B"), out _));
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("B"), out _));
        Assert.Equal(f.C("B"), f.Tc.Infer(projected));
        Assert.False(f.Tc.IsDefEq(rebuilt, value));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.False(reference.IsDefEq(rebuilt, value));
    }
}

public sealed class StructureEtaTests(ValueKernelClassGuard guard) : StructureEtaTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class StructureEtaTests_TermKernel(ValueKernelClassGuard guard) : StructureEtaTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
