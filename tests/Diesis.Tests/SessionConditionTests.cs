// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The conditions under which what was found may be given to the next check or question, one at a time.
/// Each case brings about the one thing that the condition asks for and nothing else that would end a
/// session.
/// </summary>
public class SessionConditionTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _arena;
    private readonly Env _env = new();
    private readonly TypeChecker _tc;

    public SessionConditionTests()
    {
        _arena = new ExprArena(_levels);
        _tc = new TypeChecker(_env, _arena) { MotiveUniverse = N("u"), UseValueChecker = true, ForkRunTerms = 1 << 20 };
        Axiom("T", _arena.Sort(_levels.Literal(1)));
        Axiom("a", C("T"));
        Axiom("b", C("T"));
        Axiom("f", Pi(C("T"), C("T")));
    }

    private NameId N(string s) => _names.FromParts(s.Split('.'));
    private ExprId C(string s) => _arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
    private ExprId Pi(ExprId a, ExprId b) => _arena.Forall(N("_"), a, b);
    private ExprId Lam(ExprId a, ExprId b) => _arena.Lam(N("x"), a, b);
    private void Axiom(string name, ExprId type) => _tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

    private ConstantInfo Register(string name, ExprId type, ExprId? value, params NameId[] parameters)
        => _tc.Register(value is null ? ConstantKind.Axiom : ConstantKind.Definition, N(name), parameters, type, value);

    private TypeChecker Fork()
    {
        _tc.ScheduleRest();
        _arena.Freeze();
        _env.Freeze();
        return _tc.Fork(_arena.Fork(_levels.Fork()), new CheckCancellation());
    }

    // A check that is refused before anything is reduced, without values, so that it changes the place and nothing else.
    private static void LookFrom(TypeChecker fork, ConstantInfo refused)
    {
        fork.UseValueChecker = false;
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(refused));
        fork.UseValueChecker = true;
    }

    [Fact]
    public void A_question_is_asked_again_when_more_can_be_seen()
    {
        ConstantInfo early = Register("early", C("T"), C("a"), N("v"), N("v"));
        Register("late", C("T"), C("a"));
        ConstantInfo last = Register("last", C("T"), C("a"), N("v"), N("v"));
        ExprId late = C("late");
        TypeChecker fork = Fork();
        LookFrom(fork, early);
        Assert.Equal(late, fork.Whnf(late));
        LookFrom(fork, last);
        Assert.Equal(C("a"), fork.Whnf(late));
    }

    // A question may be asked about terms whose universe parameters nobody has declared.
    [Fact]
    public void A_question_does_not_declare_universe_parameters_for_the_next_check()
    {
        _tc.AddDeclaration(ConstantKind.Axiom, N("poly"), [N("v")], C("T"), null);
        ExprId undeclared = _arena.App(C("f"), _arena.Const(N("poly"), [_levels.Param(N("v"))]));
        ConstantInfo first = Register("first", C("T"), C("a")), last = Register("last", C("T"), undeclared);
        ConstantInfo declares = Register("declares", C("T"), undeclared, N("v"));
        TypeChecker fork = Fork();
        fork.CheckRegistered(first);
        Assert.Equal(C("T"), fork.Infer(undeclared));
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(last));
        Assert.Equal(C("T"), fork.Infer(undeclared));
        fork.CheckRegistered(declares);
    }

    [Fact]
    public void A_question_about_other_terms_with_the_same_ids_is_another_question()
    {
        ExprArena.ArenaMark mark = _arena.Mark();
        ExprId identity = Lam(C("T"), _arena.BVar(0)), first = _arena.App(identity, C("a"));
        Assert.Equal(C("a"), _tc.Whnf(first));
        Assert.Equal(C("T"), _tc.Infer(first));
        _arena.RollbackTo(mark);
        identity = Lam(C("T"), _arena.BVar(0));
        ExprId second = _arena.App(identity, C("b"));
        Assert.Equal(first, second);
        Assert.Equal(C("b"), _tc.Whnf(second));
    }

#if DIESIS_V5
    /// <summary>
    /// That each declaration names earlier ones only was found, and then came one that does not: either it
    /// was registered afterwards, or the constant it names was taken back and declared again.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void What_was_found_about_the_registered_declarations_does_not_hold_for_others(bool takenBack)
    {
        // Made first: all terms up to the last one of a declaration are looked at.
        ExprId known = C("a"), value = _arena.App(C("f"), C("late"));
        if (takenBack) Axiom("late", C("T"));
        ConstantInfo early = Register("early", C("T"), takenBack ? value : known);
        Assert.True(_tc.NamesOnlyEarlierConstants());
        if (takenBack) _env.Withdraw(N("late"));
        else early = Register("next", C("T"), value);
        Register("late", C("T"), null);
        ConstantInfo last = Register("last", C("T"), _arena.App(C("f"), value));
        TypeChecker fork = Fork();
        Assert.True(fork.TryCheckRegistered(last, long.MaxValue, anyPlace: true));
        Assert.Throws<TypeCheckException>(() => fork.TryCheckRegistered(early, long.MaxValue, anyPlace: true));
    }

    /// <summary>
    /// A match that stands before its family, which is refused, but may be read by a question. What it
    /// found for a constructor is not there at a place before the family.
    /// </summary>
    [Fact]
    public void A_match_finds_its_family_only_where_it_can_be_seen()
    {
        ExprId tree = C("Tree"), t = C("T");
        Register("pick", Pi(tree, t), Lam(tree, _arena.App(_arena.App(_arena.App(
            _arena.Const(N("Tree.rec"), [_levels.Literal(1)]), Lam(tree, t)), Lam(t, _arena.BVar(0))), _arena.BVar(0))));
        ConstantInfo early = Register("early", t, C("a"), N("v"), N("v"));
        _tc.AddInductive(new InductiveDecl(N("Tree"), [], _arena.Sort(_levels.Literal(1)), 0, 0,
            [new ConstructorDecl(N("tip"), Pi(t, tree))]), N("Tree.rec"));
        ConstantInfo last = Register("last", t, C("a"), N("v"), N("v"));
        ExprId question = _arena.App(C("pick"), _arena.App(C("tip"), C("a"))), other = _arena.App(C("pick"), _arena.App(C("tip"), C("b")));
        TypeChecker fork = Fork();
        LookFrom(fork, last);
        Assert.Equal(C("a"), fork.Whnf(question));
        Assert.Equal(C("b"), fork.Whnf(other));
        LookFrom(fork, early);
        Assert.NotEqual(C("a"), fork.Whnf(question));
        LookFrom(fork, last);
        Assert.Equal(C("a"), fork.Whnf(question));
    }

    /// <summary>
    /// The same for a check. Two declarations ask for the same reduction, one before the family and one
    /// after it. The later one is checked first, and what it found must not help the other.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_check_before_the_family_does_not_reduce_a_match_on_it(bool laterFirst)
    {
        ExprId tree = C("Tree"), t = C("T");
        Axiom("P", Pi(t, _arena.Sort(_levels.Literal(1))));
        Axiom("p", _arena.App(C("P"), C("a")));
        Register("pick", Pi(tree, t), Lam(tree, _arena.App(_arena.App(_arena.App(
            _arena.Const(N("Tree.rec"), [_levels.Literal(1)]), Lam(tree, t)), Lam(t, _arena.BVar(0))), _arena.BVar(0))));
        Register("made", tree, _arena.App(C("tip"), C("a")));
        ExprId statement = _arena.App(C("P"), _arena.App(C("pick"), C("made")));
        ConstantInfo early = Register("early", statement, C("p"));
        _tc.AddInductive(new InductiveDecl(N("Tree"), [], _arena.Sort(_levels.Literal(1)), 0, 0,
            [new ConstructorDecl(N("tip"), Pi(t, tree))]), N("Tree.rec"));
        ConstantInfo last = Register("last", statement, C("p"));
        TypeChecker fork = Fork();
        if (laterFirst) fork.CheckRegistered(last);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        fork.CheckRegistered(last);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
    }
#endif
}
