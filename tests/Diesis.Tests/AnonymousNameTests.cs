// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The anonymous name is a name like any other: a declaration may have it. It once also stood
/// for each built-in that the environment does not have yet, so that a constant with this name
/// was computed with as <c>Nat.add</c>, compared as <c>Bool.true</c> or read as <c>Quot.lift</c>.
/// </summary>
public abstract class AnonymousNameTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public ExprArena A { get; } = new(new LevelArena());
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public TestBuiltins B { get; }

        public World(bool useValueChecker)
        {
            Tc = new TypeChecker(Env, A) { UseValueChecker = useValueChecker, MotiveUniverse = Names.FromParts("motive") };
            B = TestBuiltins.Reserve(Names, A, Tc);
        }

        public NameId N(params string[] parts) => Names.FromParts(parts);
        public LevelId Level(int n) => A.Levels.Literal(n);
        public ExprId Prop => A.Sort(LevelArena.Zero);
        public ExprId Type0 => A.Sort(Level(1));
        public ExprId C(string name, params LevelId[] levels) => A.Const(N(name.Split('.')), levels);
        public ExprId Anonymous(params LevelId[] levels) => A.Const(NameId.Anonymous, levels);
        public ExprId V(uint i) => A.BVar(i);
        public ExprId Pi(ExprId type, ExprId body) => A.Forall(N("_"), type, body);
        public ExprId Lam(ExprId type, ExprId body) => A.Lam(N("_"), type, body);
        public ExprId Num(ulong n) => A.NatLit(n);

        public ExprId Ap(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = A.App(f, a);
            return f;
        }

        public void Define(NameId name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, name, [], type, value);

        public void Assume(NameId name, ExprId type, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Axiom, name, levels, type, null);

        // Both checkers, as the second one reads the same names.
        public void Same(ExprId a, ExprId b) => Ask(a, b, true);
        public void Differ(ExprId a, ExprId b) => Ask(a, b, false);

        private void Ask(ExprId a, ExprId b, bool answer)
        {
            var reference = new RefChecker(Env, A, Tc);
            Assert.Equal((answer, answer), (Tc.IsDefEq(a, b), Tc.IsDefEq(b, a)));
            Assert.Equal((answer, answer), (reference.IsDefEq(a, b), reference.IsDefEq(b, a)));
        }
    }

    private World NewWorld() => new(UseValueChecker);

    // `fun a b => a` for the anonymous name, where no operation of Nat has been declared.
    [Fact]
    public void An_operation_that_is_missing_is_not_computed_for_the_anonymous_name()
    {
        World w = NewWorld();
        w.B.AddNat();
        w.Define(NameId.Anonymous, w.B.BinaryNat, w.Lam(w.B.Nat, w.Lam(w.B.Nat, w.V(1))));
        ExprId call = w.Ap(w.Anonymous(), w.Num(7), w.Num(2));
        w.Same(call, w.Num(7));
        foreach (ulong other in (ulong[])[0, 1, 2, 3, 5, 9, 14, 28, 49]) w.Differ(call, w.Num(other));

        // The statement that calls it with any other result is refused as well.
        w.Assume(w.N("P"), w.Pi(w.B.Nat, w.Prop));
        w.Assume(w.N("p"), w.Pi(w.B.Nat, w.A.App(w.C("P"), w.V(0))));
        w.Define(w.N("good"), w.A.App(w.C("P"), w.Num(7)), w.A.App(w.C("p"), call));
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("bad"), w.A.App(w.C("P"), w.Num(9)), w.A.App(w.C("p"), call)));
    }

    // The same where the operations are there, and only comparisons are missing.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_comparison_that_is_missing_is_not_computed_for_the_anonymous_name(bool result)
    {
        World w = NewWorld();
        w.B.AddNat().AddBool().AddPred().AddAdd().AddSub().AddMul().AddPow();
        ExprId answer = w.C(result ? "Bool.true" : "Bool.false"), other = w.C(result ? "Bool.false" : "Bool.true");
        w.Define(NameId.Anonymous, w.Pi(w.B.Nat, w.Pi(w.B.Nat, w.B.Bool)), w.Lam(w.B.Nat, w.Lam(w.B.Nat, answer)));
        // A case split on the call is prepared once and then run with the numbers in place.
        ExprId Split(ExprId x, ExprId y) => w.Ap(w.A.Const(w.B.BoolRec, [w.Level(1)]), w.Lam(w.B.Bool, w.B.Nat), w.Num(20), w.Num(21), w.Ap(w.Anonymous(), x, y));
        w.Define(w.N("split"), w.B.BinaryNat, w.Lam(w.B.Nat, w.Lam(w.B.Nat, Split(w.V(1), w.V(0)))));
        w.Define(w.N("twice"), w.Pi(w.B.Nat, w.B.Nat), w.Lam(w.B.Nat, Split(w.V(0), w.V(0))));
        foreach ((ulong a, ulong b) in ((ulong, ulong)[])[(0, 0), (0, 3), (3, 0), (4, 4), (5, 2)])
        {
            foreach (ExprId call in (ExprId[])[w.Ap(w.C("split"), w.Num(a), w.Num(b)), w.Ap(w.C("twice"), w.Num(a)), w.Ap(w.C("twice"), w.B.Zero)])
            {
                w.Same(call, w.Num(result ? 21UL : 20UL));
                w.Differ(call, w.Num(result ? 20UL : 21UL));
            }
            w.Same(w.Ap(w.Anonymous(), w.Num(a), w.Num(b)), answer);
            w.Differ(w.Ap(w.Anonymous(), w.Num(a), w.Num(b)), other);
        }
    }

    // Without Bool the comparison of closed truth values has no value to compare with.
    [Fact]
    public void Levels_of_an_anonymous_constant_count_where_Bool_is_missing()
    {
        World w = NewWorld();
        w.B.AddNat();
        w.Assume(NameId.Anonymous, w.Prop, w.N("u"));
        ExprId at0 = w.Anonymous(LevelArena.Zero), at1 = w.Anonymous(w.Level(1));
        w.Same(at0, at0);
        w.Differ(at0, at1);
        w.Assume(w.N("p"), at0);
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("bad"), at1, w.C("p")));
    }

    // Quot and Quot.mk are there, Quot.lift and Quot.ind are not. Six arguments make a call of
    // the anonymous constant look like Quot.lift, five like Quot.ind.
    [Theory]
    [InlineData(6)]
    [InlineData(5)]
    public void The_anonymous_name_is_no_eliminator_of_a_quotient(int arguments)
    {
        World w = NewWorld();
        NameId u = w.N("u");
        LevelId lu = w.A.Levels.Param(u);
        ExprId sortU = w.A.Sort(lu), relation = w.Pi(w.V(0), w.Pi(w.V(1), w.Prop));
        var names = new QuotNames(w.N("Quot"), w.N("Quot", "mk"), w.N("Quot", "lift"), w.N("Quot", "ind"), w.N("Eq"), w.N("Eq", "refl"));
        w.Tc.AddQuot(names, QuotConstant.Type, names.Quot, [u],
            w.Pi(sortU, w.Pi(relation, LeanProfile.Renovated ? w.A.Sort(w.A.Levels.Max(w.Level(1), lu)) : sortU)));
        w.Tc.AddQuot(names, QuotConstant.Mk, names.Mk, [u],
            w.Pi(sortU, w.Pi(relation, w.Pi(w.V(1), w.Ap(w.C("Quot", lu), w.V(2), w.V(1))))));

        w.Assume(w.N("P"), w.Prop);
        w.Assume(w.N("Good"), w.Type0);
        w.Assume(w.N("Bad"), w.Type0);
        ExprId p = w.C("P"), r = w.Lam(w.Prop, w.Lam(w.Prop, w.V(1)));
        ExprId quotient = w.Ap(w.C("Quot", w.Level(1)), w.Prop, r), point = w.Ap(w.C("Quot.mk", w.Level(1)), w.Prop, r, p);

        // fun (a b c) (f : Prop -> Type) [d] (q : Quot r) => Good
        ExprId type = w.Pi(quotient, w.Type0), value = w.Lam(quotient, w.C("Good"));
        if (arguments == 6) (type, value) = (w.Pi(w.Prop, type), w.Lam(w.Prop, value));
        (type, value) = (w.Pi(w.Pi(w.Prop, w.Type0), type), w.Lam(w.Pi(w.Prop, w.Type0), value));
        for (int i = 0; i < 3; i++) (type, value) = (w.Pi(w.Prop, type), w.Lam(w.Prop, value));
        w.Define(NameId.Anonymous, type, value);

        ExprId f = w.Lam(w.Prop, w.C("Bad"));
        ExprId call = arguments == 6 ? w.Ap(w.Anonymous(), p, p, p, f, p, point) : w.Ap(w.Anonymous(), p, p, p, f, point);
        Assert.Equal(w.C("Good"), w.Tc.Whnf(call));
        w.Same(call, w.C("Good"));
        w.Differ(call, w.C("Bad"));

        // A type is searched for itself in the same way: `Self -> Prop` below the call is refused.
        w.Define(w.N("arrow"), w.Pi(w.Type0, w.Type0), w.Lam(w.Type0, w.Pi(w.V(0), w.Prop)));
        ExprId hidden = w.Ap(w.C("arrow"), w.C("Self"));
        Assert.ThrowsAny<Exception>(() => w.Tc.AddInductive(
            new InductiveDecl(w.N("Self"), [], w.Type0, 0, 0, [new ConstructorDecl(w.N("Self", "mk"), w.Pi(hidden, w.C("Self")))]),
            w.N("Self", "rec")));
    }

    // Lean takes optParam, autoParam, outParam and semiOutParam off the types a recursor is made of.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_missing_annotation_is_not_taken_off_for_the_anonymous_name(int arguments)
    {
        World w = NewWorld();
        w.Assume(w.N("Good"), w.Type0);
        w.Assume(w.N("Bad"), w.Type0);
        ExprId type = w.Pi(w.Type0, w.Type0), value = w.Lam(w.Type0, w.C("Good"));
        if (arguments == 2) (type, value) = (w.Pi(w.Type0, type), w.Lam(w.Type0, value));
        w.Define(NameId.Anonymous, type, value);

        ExprId field = w.Ap(w.Anonymous(), w.C("Bad"));
        if (arguments == 2) field = w.Ap(field, w.C("Bad"));
        NameId rec = w.N("Box", "rec");
        w.Tc.AddInductive(
            new InductiveDecl(w.N("Box"), [], w.Type0, 0, 0, [new ConstructorDecl(w.N("Box", "mk"), w.Pi(field, w.C("Box")))]), rec);

        // (motive : Box -> Sort motive) -> ((x : field) -> motive (Box.mk x)) -> (t : Box) -> motive t
        ExprId expected = w.Pi(w.Pi(w.C("Box"), w.A.Sort(w.A.Levels.Param(w.N("motive")))),
            w.Pi(w.Pi(field, w.A.App(w.V(1), w.A.App(w.C("Box.mk"), w.V(0)))), w.Pi(w.C("Box"), w.A.App(w.V(2), w.V(0)))));
        w.Same(w.Env.Get(rec).Type, expected);
    }

    // The constant itself is looked up, unfolded and refused like one with another name.
    [Fact]
    public void A_constant_with_the_anonymous_name_is_an_ordinary_constant()
    {
        World w = NewWorld();
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("early"), w.Type0, w.Anonymous()));
        w.Assume(w.N("Good"), w.Type0);
        Assert.Throws<TypeCheckException>(() => w.Define(NameId.Anonymous, w.C("Good"), w.C("Good")));
        w.Define(NameId.Anonymous, w.Type0, w.C("Good"));
        w.Same(w.Anonymous(), w.C("Good"));
        Assert.ThrowsAny<Exception>(() => w.Define(NameId.Anonymous, w.Type0, w.C("Good")));
        // It is not Nat or String either.
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("number"), w.Anonymous(), w.Num(3)));
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("text"), w.Anonymous(), w.A.StrLit("x")));
    }

    // T.{u} (a : Sort u) with one constructor. Its recursor has a universe of its own beside u. With
    // the name u for both, `T.rec.{1, 0}` would read 1 for either.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_motive_of_a_recursor_does_not_share_the_name_of_a_universe(bool mutual)
    {
        World w = NewWorld();
        NameId u = w.N("u");
        LevelId lu = w.A.Levels.Param(u);
        InductiveDecl Family(string name) => new(w.N(name), [u],
            w.Pi(w.A.Sort(lu), w.A.Sort(w.A.Levels.Max(w.Level(1), lu))), 1, 0,
            [new ConstructorDecl(w.N(name, "mk"), w.Pi(w.A.Sort(lu), w.Pi(w.V(0), w.A.App(w.C(name, lu), w.V(1)))))]);
        void Add()
        {
            if (mutual) w.Tc.AddInductiveFamily([Family("T"), Family("S")], [w.N("T", "rec"), w.N("S", "rec")]);
            else w.Tc.AddInductive(Family("T"), w.N("T", "rec"));
        }

        w.Tc.MotiveUniverse = u;
        Assert.Throws<TypeCheckException>(Add);
        Assert.False(w.Env.Contains(w.N("T")) || w.Env.Contains(w.N("T", "mk")) || w.Env.Contains(w.N("T", "rec")));
        w.Tc.MotiveUniverse = w.N("v");
        Add();
        Assert.Equal([w.N("v"), u], w.Env.Get(w.N("T", "rec")).LevelParams);
    }

    // T.{u} (a : Sort u) again, where either universe may have the anonymous name. That is a name like any other.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_universe_may_have_the_anonymous_name(bool mutual, bool ofTheMotive)
    {
        World w = NewWorld();
        NameId u = ofTheMotive ? w.N("u") : NameId.Anonymous, motive = ofTheMotive ? NameId.Anonymous : w.N("v");
        LevelId lu = w.A.Levels.Param(u);
        InductiveDecl Family(string name) => new(w.N(name), [u],
            w.Pi(w.A.Sort(lu), w.A.Sort(w.A.Levels.Max(w.Level(1), lu))), 1, 0,
            [new ConstructorDecl(w.N(name, "mk"), w.Pi(w.A.Sort(lu), w.Pi(w.V(0), w.A.App(w.C(name, lu), w.V(1)))))]);

        w.Tc.MotiveUniverse = motive;
        if (mutual) w.Tc.AddInductiveFamily([Family("T"), Family("S")], [w.N("T", "rec"), w.N("S", "rec")]);
        else w.Tc.AddInductive(Family("T"), w.N("T", "rec"));
        Assert.Equal([motive, u], w.Env.Get(w.N("T", "rec")).LevelParams);

        // Each universe takes its own value: (a : Sort 2) (C : T a -> Sort 3) (h : (x : a) -> C (mk a x)) (t : T a) -> C t
        LevelId two = w.Level(2), three = w.Level(3);
        ExprId Of(string name, uint a) => w.A.App(w.C(name, two), w.V(a));
        ExprId Case(string name, uint a, uint motive) => w.Pi(w.V(a), w.A.App(w.V(motive + 1), w.Ap(w.C(name + ".mk", two), w.V(a + 1), w.V(0))));
        ExprId type = mutual
            // With a motive and a case for S beside those for T.
            ? w.Pi(w.A.Sort(two), w.Pi(w.Pi(Of("T", 0), w.A.Sort(three)), w.Pi(w.Pi(Of("S", 1), w.A.Sort(three)),
                w.Pi(Case("T", 2, 1), w.Pi(Case("S", 3, 1), w.Pi(Of("T", 4), w.A.App(w.V(4), w.V(0))))))))
            : w.Pi(w.A.Sort(two), w.Pi(w.Pi(Of("T", 0), w.A.Sort(three)),
                w.Pi(Case("T", 1, 0), w.Pi(Of("T", 2), w.A.App(w.V(2), w.V(0))))));
        w.Define(w.N("right"), type, w.C("T.rec", three, two));
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("swapped"), type, w.C("T.rec", two, three)));
        Assert.Throws<TypeCheckException>(() => w.Define(w.N("both"), type, w.C("T.rec", three, three)));
    }

    [Fact]
    public void A_recursor_without_a_name_for_its_motive_universe_is_not_made()
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = UseValueChecker };
        NameId t = names.FromParts("T"), rec = names.FromParts("T", "rec");
        var decl = new InductiveDecl(t, [], a.Sort(a.Levels.Literal(1)), 0, 0, []);
        Assert.Throws<InvalidOperationException>(() => tc.AddInductive(decl, rec));
    }
}

public sealed class AnonymousNameTests(ValueKernelClassGuard guard) : AnonymousNameTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class AnonymousNameTests_TermKernel(ValueKernelClassGuard guard) : AnonymousNameTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
