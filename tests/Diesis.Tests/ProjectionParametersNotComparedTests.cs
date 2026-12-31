// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A projection function reads its structure and nothing else. Two calls that differ only in the
/// type parameters are equal, even where the parameters are not found equal: Lean unfolds both and
/// meets the same field. Lean 4.32.0, 4.34.1, 4.35.0, 4.36.0, 4.37.0 and 4.37.1 answer so. What the
/// function does read is still compared.
/// </summary>
public sealed class ProjectionParametersNotComparedTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _a;
    private readonly Env _env = new();
    private readonly TypeChecker _tc;
    private readonly ExprId _left, _middle, _right;

    public ProjectionParametersNotComparedTests()
    {
        _a = new ExprArena(_levels);
        _tc = new TypeChecker(_env, _a) { MotiveUniverse = N("u"), UseValueChecker = true };
        ExprId prop = _a.Sort(LevelArena.Zero), type0 = _a.Sort(_levels.Literal(1));
        // left = middle and middle = right are found, left = right is not (ComparisonDoesNotChainTests).
        Assume("P", prop);
        ExprId pack = C("Pack"), branch = Arrow(C("P"), pack);
        _tc.AddInductive(new InductiveDecl(N("Pack"), [], prop, 0, 0, [new ConstructorDecl(N("mk"), Arrow(branch, pack))]), N("rec"));
        Assume("h", pack); Assume("T", type0); Assume("v", C("T")); Assume("D", Arrow(C("T"), type0));
        ExprId motive = _a.Lam(N("_"), pack, C("T"));
        ExprId minor = _a.Lam(N("_"), branch, _a.Lam(N("_"), Arrow(C("P"), C("T")), C("v")));
        ExprId rec = App(_a.Const(N("rec"), [_levels.Literal(1)]), motive, minor);
        Define("run", Arrow(pack, C("T")), _a.Lam(N("x"), pack, _a.App(rec, _a.BVar(0))));
        _left = App(C("D"), App(C("run"), C("h")));
        _middle = App(C("D"), App(C("run"), App(C("mk"), _a.Lam(N("_"), C("P"), C("h")))));
        _right = App(C("D"), C("v"));

        // structure S (t : Type) where get : E; act : E -> E
        Assume("E", type0);
        ExprId e = C("E"), e2e = Arrow(e, e);
        _tc.AddInductive(new InductiveDecl(N("S"), [], Arrow(type0, type0), 1, 0,
            [new ConstructorDecl(N("S.mk"), _a.Forall(N("t"), type0, Arrow(e, Arrow(e2e, App(C("S"), _a.BVar(2))))))]), N("S.rec"));
        ExprId s0 = App(C("S"), _a.BVar(0));
        ExprId Read(uint field) => _a.Lam(N("t"), type0, _a.Lam(N("x"), s0, _a.Proj(N("S"), field, _a.BVar(0))));
        Define("get", _a.Forall(N("t"), type0, Arrow(s0, e)), Read(0), ReducibilityKind.Abbrev);
        Define("act", _a.Forall(N("t"), type0, Arrow(s0, e2e)), Read(1), ReducibilityKind.Abbrev);
        // The structure stands before a parameter that is not read.
        Define("early", _a.Forall(N("t"), type0, Arrow(s0, Arrow(e, e))),
            _a.Lam(N("t"), type0, _a.Lam(N("x"), s0, _a.Lam(N("y"), e, _a.Proj(N("S"), 0, _a.BVar(1))))), ReducibilityKind.Abbrev);
        // No projection function: the parameter stays in what it unfolds to.
        ExprId reader = _a.Forall(N("t"), type0, Arrow(s0, e));
        Assume("tagged", reader);
        Define("keeps", reader, _a.Lam(N("t"), type0, _a.Lam(N("x"), s0, App(C("tagged"), _a.BVar(1), _a.BVar(0)))), ReducibilityKind.Abbrev);
        Assume("s", App(C("S"), _middle)); Assume("s2", App(C("S"), _middle)); Assume("a", e); Assume("b", e);
        Assume("Q", Arrow(e, prop));
        Define("same", App(C("S"), _middle), C("s"));
    }

    private NameId N(string s) => _names.FromParts(s);
    private ExprId C(string s) => _a.Const(N(s), []);
    private ExprId Arrow(ExprId x, ExprId y) => _a.Forall(N("_"), x, y);
    private ExprId App(ExprId g, params ExprId[] xs) { foreach (ExprId x in xs) g = _a.App(g, x); return g; }
    private void Assume(string s, ExprId t) => _tc.AddDeclaration(ConstantKind.Axiom, N(s), [], t, null);
    private void Define(string s, ExprId t, ExprId v, ReducibilityKind r = ReducibilityKind.Regular)
        => _tc.AddDeclaration(ConstantKind.Definition, N(s), [], t, v, r);

    [Fact]
    public void Parameters_that_are_not_found_equal_do_not_matter()
    {
        Assert.False(_tc.IsDefEq(_left, _right));
        Assert.True(_tc.IsDefEq(App(C("get"), _left, C("s")), App(C("get"), _right, C("s"))));
        Assert.True(_tc.IsDefEq(App(C("act"), _left, C("s"), C("a")), App(C("act"), _right, C("s"), C("a"))));
    }

    // How many arguments a declaration passes over that needs x = y.
    private long PassedOver(ExprId x, ExprId y)
    {
        Assume("given", App(C("Q"), x));
        long before = _tc.ProofArgumentsNotCompared;
        _tc.AddDeclaration(ConstantKind.Theorem, N("stated"), [], App(C("Q"), y), C("given"));
        return _tc.ProofArgumentsNotCompared - before;
    }

    [Fact]
    public void The_parameters_are_passed_over_and_not_compared()
        => Assert.Equal(1, PassedOver(App(C("get"), _left, C("s")), App(C("get"), _right, C("same"))));

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_structure_is_compared(bool sameParameter)
    {
        ExprId other = sameParameter ? _left : _right;
        Assert.False(_tc.IsDefEq(App(C("get"), _left, C("s")), App(C("get"), other, C("s2"))));
        Assert.False(_tc.IsDefEq(App(C("act"), _left, C("s"), C("a")), App(C("act"), other, C("s2"), C("a"))));
        Assert.True(_tc.IsDefEq(App(C("get"), _left, C("s")), App(C("get"), other, C("same"))));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_operand_behind_the_structure_is_compared(bool sameParameter)
    {
        ExprId other = sameParameter ? _left : _right;
        Assert.False(_tc.IsDefEq(App(C("act"), _left, C("s"), C("a")), App(C("act"), other, C("s"), C("b"))));
    }

    [Fact]
    public void An_unread_parameter_behind_the_structure_is_passed_over_and_the_structure_is_not()
    {
        Assert.True(_tc.IsDefEq(App(C("early"), _left, C("s"), C("a")), App(C("early"), _right, C("s"), C("b"))));
        Assert.False(_tc.IsDefEq(App(C("early"), _left, C("s"), C("a")), App(C("early"), _left, C("s2"), C("a"))));
    }

    // Without its structure the function does not unfold, and the parameter is all there is to compare.
    [Fact]
    public void A_function_without_its_structure_compares_its_parameters()
    {
        Assume("X", _a.Sort(_levels.Literal(1))); Assume("Y", _a.Sort(_levels.Literal(1)));
        Assert.False(_tc.IsDefEq(App(C("get"), C("X")), App(C("get"), C("Y"))));
        Assert.False(_tc.IsDefEq(App(C("act"), C("X")), App(C("act"), C("Y"))));
        Assert.False(_tc.IsDefEq(App(C("early"), C("X")), App(C("early"), C("Y"))));
        Assert.False(_tc.IsDefEq(App(C("get"), _left), App(C("get"), _right)));
        Assert.True(_tc.IsDefEq(App(C("early"), _middle, C("s")), App(C("early"), _middle, C("same"))));
        Assert.False(_tc.IsDefEq(App(C("early"), _middle, C("s")), App(C("early"), _middle, C("s2"))));
    }

    [Fact]
    public void Two_fields_of_one_structure_stay_different()
        => Assert.False(_tc.IsDefEq(App(C("get"), _left, C("s")), App(C("act"), _left, C("s"), C("a"))));

    [Fact]
    public void A_definition_that_keeps_its_parameter_compares_it()
        => Assert.False(_tc.IsDefEq(App(C("keeps"), _left, C("s")), App(C("keeps"), _right, C("s"))));

    // What is known of a projection function belongs to the declaration, not to its name.
    [Fact]
    public void A_name_that_is_declared_again_is_judged_by_its_new_value()
    {
        ExprId type = _env.Get(N("get")).Type, reads = _env.Get(N("get")).Value!.Value, keeps = _env.Get(N("keeps")).Value!.Value;
        for (int round = 0; round < 4; round++)
        {
            bool projection = round % 2 == 0;
            Define("again", type, projection ? reads : keeps, ReducibilityKind.Abbrev);
            ExprId left = App(C("again"), _left, C("s")), right = App(C("again"), _right, C("s"));
            Assert.Equal(projection, _tc.IsDefEq(left, right));
            Assume("given" + round, App(C("Q"), left));
            Exception? refused = Record.Exception(() => _tc.AddDeclaration(ConstantKind.Theorem, N("stated" + round), [], App(C("Q"), right), C("given" + round)));
            Assert.Equal(projection, refused is null);
            if (projection) _env.Withdraw(N("stated" + round));
            _env.Withdraw(N("given" + round));
            _env.Withdraw(N("again"));
        }
    }

    // structure R (t : Type) where law : K t; lawOf : E -> K t; use : K t -> E, with r : R middle
    // and a proof of K left, K middle and K right each.
    private void AddLaws()
    {
        ExprId type0 = _a.Sort(_levels.Literal(1)), e = C("E");
        Assume("K", Arrow(type0, _a.Sort(LevelArena.Zero)));
        ExprId K(uint t) => App(C("K"), _a.BVar(t));
        ExprId fields = Arrow(K(0), Arrow(Arrow(e, K(2)), Arrow(Arrow(K(2), e), App(C("R"), _a.BVar(3)))));
        _tc.AddInductive(new InductiveDecl(N("R"), [], Arrow(type0, type0), 1, 0,
            [new ConstructorDecl(N("R.mk"), _a.Forall(N("t"), type0, fields))]), N("R.rec"));
        ExprId r0 = App(C("R"), _a.BVar(0));
        void Read(string name, uint field, ExprId result) => Define(name, _a.Forall(N("t"), type0, _a.Forall(N("x"), r0, result)),
            _a.Lam(N("t"), type0, _a.Lam(N("x"), r0, _a.Proj(N("R"), field, _a.BVar(0)))), ReducibilityKind.Abbrev);
        Read("law", 0, K(1));
        Read("lawOf", 1, Arrow(e, K(2)));
        Read("use", 2, Arrow(K(1), e));
        Assume("r", App(C("R"), _middle)); Assume("r2", App(C("R"), _middle));
        Assume("kl", App(C("K"), _left)); Assume("kl2", App(C("K"), _left)); Assume("km", App(C("K"), _middle)); Assume("kr", App(C("K"), _right));
    }

    // Lean asks whether the two are proofs before it unfolds them, and then the answer for their types is final.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Calls_that_are_proofs_are_judged_by_their_types(bool useValueChecker)
    {
        _tc.UseValueChecker = useValueChecker;
        AddLaws();
        ExprId r = C("r"), a = C("a"), b = C("b");
        Assert.False(_tc.IsDefEq(App(C("law"), _left, r), App(C("law"), _right, r)));
        Assert.True(_tc.IsDefEq(App(C("law"), _left, r), App(C("law"), _middle, r)));
        Assert.True(_tc.IsDefEq(App(C("law"), _left, r), App(C("law"), _left, C("r2"))));
        Assert.False(_tc.IsDefEq(App(C("lawOf"), _left, r, a), App(C("lawOf"), _right, r, a)));
        Assert.True(_tc.IsDefEq(App(C("lawOf"), _left, r, a), App(C("lawOf"), _left, r, b)));
    }

    // Two proofs that reduce to one proof. What is remembered of a reduction does not make them equal either.
    [Theory]
    [InlineData("", true)]
    [InlineData("reduced", true)]
    [InlineData("compared", true)]
    [InlineData("", false)]
    [InlineData("reduced", false)]
    [InlineData("compared", false)]
    public void Proofs_with_one_reduct_are_judged_by_their_types(string before, bool useValueChecker)
    {
        _tc.UseValueChecker = useValueChecker;
        AddLaws();
        ExprId e = C("E"), shared = App(C("law"), _middle, C("r"));
        Define("asLeft", App(C("K"), _left), shared);
        Define("asRight", App(C("K"), _right), shared);
        Define("asMiddle", App(C("K"), _middle), shared);
        Define("toLeft", Arrow(e, App(C("K"), _left)), _a.Lam(N("x"), e, shared));
        Define("toRight", Arrow(e, App(C("K"), _right)), _a.Lam(N("x"), e, shared));
        (ExprId Left, ExprId Right)[] pairs =
        [
            (C("asLeft"), C("asRight")),
            (App(C("toLeft"), C("a")), App(C("toRight"), C("a"))),
            (App(C("law"), _left, C("r")), App(C("law"), _right, C("r"))),
            (App(C("lawOf"), _left, C("r"), C("a")), App(C("lawOf"), _right, C("r"), C("a"))),
        ];
        foreach ((ExprId left, ExprId right) in pairs)
        {
            if (before == "reduced") Assert.Equal(_tc.Whnf(left), _tc.Whnf(right));
            if (before == "compared")
            {
                // Each is followed to where its chain ends, and that is kept with it.
                Assert.True(_tc.IsDefEq(left, C("asMiddle")));
                Assert.True(_tc.IsDefEq(C("asMiddle"), right));
            }
            Assert.False(_tc.IsDefEq(left, right));
            Assert.True(_tc.IsDefEq(left, C("asMiddle")));
            Assert.True(_tc.IsDefEq(C("asMiddle"), right));
        }
    }

    // The same in a declaration, where the two are met in the types of its parts.
    [Fact]
    public void A_declaration_that_needs_two_such_proofs_equal_is_refused()
    {
        AddLaws();
        ExprId prop = _a.Sort(LevelArena.Zero);
        // About m k : Prop for a proof k of K middle, where About reads its proof.
        Assume("Same", _a.Forall(N("p"), prop, Arrow(_a.BVar(0), Arrow(_a.BVar(1), prop))));
        Assume("self", _a.Forall(N("p"), prop, _a.Forall(N("k"), _a.BVar(0), App(C("Same"), _a.BVar(1), _a.BVar(0), _a.BVar(0)))));
        ExprId k = App(C("K"), _middle), left = App(C("law"), _left, C("r")), right = App(C("law"), _right, C("r"));
        _tc.MaskProofArguments = false;
        _tc.AddDeclaration(ConstantKind.Theorem, N("fine"), [], App(C("Same"), k, left, left), App(C("self"), k, left));
        Assert.Throws<TypeCheckException>(() =>
            _tc.AddDeclaration(ConstantKind.Theorem, N("wrong"), [], App(C("Same"), k, left, right), App(C("self"), k, left)));
    }

    // The type of a proof behind the structure can name a parameter that was passed over.
    [Theory]
    [InlineData("kl", "kl2", 0, true)]
    [InlineData("kl", "km", 1, true)]
    [InlineData("kl", "kr", 2, false)]
    public void A_proof_behind_another_parameter_is_judged_by_its_type(string x, string y, int parameter, bool equal)
    {
        AddLaws();
        ExprId other = parameter == 0 ? _left : parameter == 1 ? _middle : _right;
        ExprId left = App(C("use"), _left, C("r"), C(x)), right = App(C("use"), other, C("r"), C(y));
        Assert.Equal(equal, _tc.IsDefEq(left, right));
        Assume("given", App(C("Q"), left));
        Exception? refused = Record.Exception(() => _tc.AddDeclaration(ConstantKind.Theorem, N("stated"), [], App(C("Q"), right), C("given")));
        Assert.Equal(equal, refused is null);
        if (!equal) Assert.IsType<TypeCheckException>(refused);
    }

    [Theory]
    [InlineData(62)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(70)]
    public void With_many_parameters_the_structure_is_still_found(int unread)
    {
        // fun (x1 .. xn : E) (x : S middle) => x.get, with the structure around the last place a word can mark.
        ExprId e = C("E"), s = App(C("S"), _middle), type = Arrow(s, e), value = _a.Lam(N("x"), s, _a.Proj(N("S"), 0, _a.BVar(0)));
        for (int i = 0; i < unread; i++) { type = Arrow(e, type); value = _a.Lam(N("y"), e, value); }
        string name = "wide" + unread;
        Define(name, type, value, ReducibilityKind.Abbrev);
        ExprId Call(string y, string x) { ExprId c = C(name); for (int i = 0; i < unread; i++) c = _a.App(c, C(y)); return _a.App(c, C(x)); }
        Assert.True(_tc.IsDefEq(Call("a", "s"), Call("b", "s")));
        Assert.True(_tc.IsDefEq(Call("a", "s"), Call("b", "same")));
        Assert.False(_tc.IsDefEq(Call("a", "s"), Call("a", "s2")));
        Assert.False(_tc.IsDefEq(Call("a", "s"), Call("b", "s2")));
        // Arguments past the 64th are compared like any other, and then the first that differs ends it.
        Assert.Equal(unread <= 64 ? unread : 0, PassedOver(Call("a", "s"), Call("b", "same")));
    }
}
