// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What a head leads to is kept for a session, and one session comes after another. Whatever is kept, it may
/// never stand for more than was shown, and never lead a check to a constant that it does not see.
/// </summary>
public sealed class LinksAndSessionsTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _arena;
    private readonly Env _env = new();
    private readonly TypeChecker _tc;

    public LinksAndSessionsTests()
    {
        _arena = new ExprArena(_levels);
        _tc = new TypeChecker(_env, _arena) { UseValueChecker = true, ValueSessionBudget = 1 };
        Axiom("T", [], _arena.Sort(_levels.Literal(1)));
    }

    private NameId N(string name) => _names.FromParts(name);
    private ExprId T => _arena.Const(N("T"), []);
    private ExprId Arrow(ExprId from, ExprId to) => _arena.Forall(N("_"), from, to);

    private void Axiom(string name, NameId[] declared, ExprId type)
        => _tc.AddDeclaration(ConstantKind.Axiom, N(name), declared, type, null);

    // fun x : T => k.{level} x, declared with the parameters given.
    private void Use(string name, NameId[] declared, LevelId level)
        => _tc.AddDeclaration(ConstantKind.Definition, N(name), declared, Arrow(T, T),
            _arena.Lam(N("x"), T, _arena.App(_arena.Const(N("k"), [level]), _arena.BVar(0))));

    private void Refused(string name, NameId[] declared, LevelId level)
    {
        Assert.Throws<TypeCheckException>(() => Use(name, declared, level));
        Assert.False(_env.Contains(N(name)));
    }

    private void Set(string field, bool value)
    {
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        object checker = typeof(TypeChecker).GetField("_valueChecker", Hidden)!.GetValue(_tc)!;
        typeof(ValueChecker).GetField(field, Hidden)!.SetValue(checker, value);
    }

    [Fact]
    public void A_parameter_is_still_undeclared_in_a_later_session()
    {
        NameId u = N("u"), v = N("v"), x = N("x");
        LevelId level = _levels.Param(u);
        Axiom("k", [u], Arrow(T, T));
        Use("first", [u], level);
        long sessions = _tc.RunsOfDeclarations;
        Use("wider", [x, u], level);
        Use("reordered", [v, u], level);
        // Each had a session of its own.
        Assert.Equal(sessions + 2, _tc.RunsOfDeclarations);

        Refused("other", [v], level);
        Refused("others", [v, x], level);
        Refused("none", [], level);
        Use("again", [u, x], level);
        Refused("still", [x], level);
    }

    [Fact]
    public void A_name_without_a_bit_is_still_undeclared()
    {
        // Each session declares a parameter more, until there is no bit for the next one.
        NameId[] many = [.. Enumerable.Range(0, 200).Select(i => N($"p{i}"))];
        Axiom("k", [many[0]], Arrow(T, T));
        for (int i = 0; i < many.Length; i++)
        {
            LevelId level = _levels.Param(many[i]);
            Use($"use{i}", [many[i]], level);
            // The one before had a bit, and this one has another or none.
            if (i > 0) Refused($"bad{i}", [many[i - 1]], level);
            Use($"both{i}", [many[i], many[(i + 1) % many.Length]], level);
        }
    }

    [Fact]
    public void Many_sets_of_parameters_are_told_apart()
    {
        NameId[] some = [.. Enumerable.Range(0, 18).Select(i => N($"p{i}"))];
        Axiom("k", [some[0]], Arrow(T, T));
        LevelId level = _levels.Param(some[0]);
        int made = 0;
        for (int a = 1; a < some.Length; a++)
            for (int b = 1; b < some.Length; b++)
                for (int c = 1; c < some.Length; c++)
                {
                    if (a == b || b == c || a == c) continue;
                    Use($"use{made}", [some[a], some[b], some[0]], level);
                    if (++made % 97 == 0) Refused($"bad{made}", [some[a], some[b], some[c]], level);
                }
        Assert.True(made > 4000);
    }

    [Fact]
    public void A_constant_that_was_taken_back_leaves_no_link()
    {
        NameId u = N("u");
        LevelId level = _levels.Param(u);
        Axiom("k", [u], Arrow(T, T));
        Use("first", [u], level);
        _env.Withdraw(N("first"));
        _env.Withdraw(N("k"));
        // The same head, now of a function from another type.
        Axiom("S", [], _arena.Sort(_levels.Literal(1)));
        Axiom("k", [u], Arrow(_arena.Const(N("S"), []), T));
        Refused("second", [u], level);
    }

    [Fact]
    public void A_head_with_the_number_of_another_one_has_no_link()
    {
        NameId u = N("u");
        Axiom("k", [u], Arrow(T, T));
        Axiom("S", [], _arena.Sort(_levels.Literal(1)));
        Axiom("j", [], Arrow(_arena.Const(N("S"), []), T));
        LevelId one = _levels.Literal(1);
        ExprArena.ArenaMark mark = _arena.Mark();
        ExprId head = _arena.Const(N("k"), [one]);
        ExprId Body(ExprId f) => _arena.Lam(N("x"), T, _arena.App(f, _arena.BVar(0)));
        ExprId type = Arrow(T, T);
        _tc.AddDeclaration(ConstantKind.Definition, N("first"), [], type, Body(head));
        _env.Withdraw(N("first"));
        _arena.RollbackTo(mark);
        ExprId other = _arena.Const(N("j"), []);
        Assert.Equal(head, other);
        Assert.Throws<TypeCheckException>(() => _tc.AddDeclaration(ConstantKind.Definition, N("second"), [], Arrow(T, T), Body(other)));
    }

    // A session that starts without the substitutions of the one before gives their numbers to others. Here
    // the session before was a long one.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Links_go_with_the_substitutions_they_name(int before)
    {
        _tc.ValueSessionBudget = 1 << 17;
        NameId v = N("v");
        LevelId one = _levels.Literal(1), two = _levels.Literal(2);
        Axiom("S1", [], _arena.Sort(one));
        Axiom("S2", [], _arena.Sort(two));
        Axiom("p", [v], Arrow(_arena.Sort(_levels.Param(v)), _arena.Sort(_levels.Param(v))));
        ExprId low = _arena.Const(N("p"), [one]), high = _arena.Const(N("p"), [two]);
        ExprId s1 = _arena.Const(N("S1"), []), s2 = _arena.Const(N("S2"), []);
        ExprId type = Arrow(_arena.App(high, s2), _arena.App(low, s2));
        // Others that take the first numbers, so that one of the cases gives the number of `low` to `high`.
        for (int i = 0; i < before; i++)
        {
            NameId other = N($"w{i}");
            Axiom($"q{i}", [other], Arrow(_arena.Sort(_levels.Param(other)), _arena.Sort(_levels.Param(other))));
            type = Arrow(_arena.App(_arena.Const(N($"q{i}"), [two]), s2), type);
        }

        Axiom("first", [], _arena.App(low, s1));
        // What a declaration leaves behind that was refused at its first attempt.
        Set("_levelsStand", false);
        Set("_sessionDirty", true);
        Assert.Throws<TypeCheckException>(() => Axiom("second", [], type));
        Assert.False(_env.Contains(N("second")));
    }

    // The kernel that ships compares no places: a check that sees less than the one before must find nothing that
    // leads to a constant it does not see. `bad` names one that is declared after it.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_link_never_leads_to_a_constant_that_is_declared_later(bool anyPlaceBetween)
    {
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        ExprId Declare(string name, ExprId type)
        {
            Axiom(name, [], type);
            return _arena.Const(N(name), []);
        }
        ExprId a = Declare("a", T), f = Declare("f", Arrow(T, T));
        ExprId late = _arena.App(_arena.Const(N("late"), []), a);
        ConstantInfo Later(ConstantKind kind, string name, ExprId type, ExprId? value) => _tc.Register(kind, N(name), [], type, value);
        ConstantInfo plain = Later(ConstantKind.Definition, "plain", T, _arena.App(f, a));
        ConstantInfo bad = Later(ConstantKind.Definition, "bad", T, late);
        Later(ConstantKind.Axiom, "late", Arrow(T, T), null);
        ConstantInfo good = Later(ConstantKind.Definition, "good", T, late);
        _tc.ScheduleRest();
        _arena.Freeze();
        _env.Freeze();
        TypeChecker fork = _tc.Fork(_arena.Fork(_levels.Fork()), new CheckCancellation());
        fork.ValueSessionBudget = 1 << 17;

        fork.CheckRegistered(good);
        ValueChecker checker = fork.ValueCheckerForTesting!;
        if (anyPlaceBetween)
        {
            // A new session that may begin at any place, with less in view than the one before.
            long sessions = checker.RunsOfDeclarations;
            FieldInfo earlier = typeof(TypeChecker).GetField("_earlierOf", Hidden)!;
            checker.InvalidateSession();
            earlier.SetValue(_tc, 4);
            Assert.True(fork.NamesOnlyEarlier);
            Assert.True(fork.TryCheckRegistered(plain, long.MaxValue, anyPlace: true));
            earlier.SetValue(_tc, -1);
            Assert.Equal(sessions + 1, checker.RunsOfDeclarations);
            // The next check goes on with it, and is not allowed any place.
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(bad));
            Assert.Equal(sessions + 1, checker.RunsOfDeclarations);
        }
        else
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(bad));
    }
}
#endif
