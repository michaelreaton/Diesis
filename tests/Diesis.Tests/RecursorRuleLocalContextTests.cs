// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The variables of binders that are open must stay distinct while a comparison made inside
/// them is handed from one kernel to the other.
/// </summary>
/// <remarks>
/// With the value kernel a comparison of types, through the public
/// <see cref="TypeChecker.IsDefEq"/>, can reach a closed Boolean and be handed to the old
/// kernel's machine. The hand-off once emptied the old kernel's local context on its way out, so
/// the next binder opened got the id of an earlier one, two different variables were one, and a
/// recursor rule that names the wrong variable matched. A stated rule is now compared with the
/// derived one as it is written, as Lean compares it, so that such a comparison is made only
/// between two rules, never inside one.
/// </remarks>
public sealed class RecursorRuleLocalContextTests
{
    private sealed class Family
    {
        public required LeanCorePrelude P { get; init; }
        public required RecursorMeta Rec { get; init; }
        public required ExprId TrueEqTrue { get; init; }
    }

    /// <summary>
    /// <c>T</c> with <c>mk1 : (h : myTrue = true) → T</c> and
    /// <c>mk2 : (a : Nat) → (h : myTrue = true) → (b : Nat) → T</c>, where <c>myTrue</c> is a
    /// definition that unfolds to <c>Bool.true</c>: <c>true = true</c> is another spelling of
    /// <c>h</c>'s type, equal to it only through a closed Boolean reduction.
    /// </summary>
    private static Family Declare(bool useValueChecker, string prefix)
        => DeclareIn(LeanCorePrelude.Load(useValueChecker), prefix);

    private static Family DeclareIn(LeanCorePrelude p, string prefix)
    {
        ExprArena a = p.Arena;
        NameTable nt = p.Names;
        LevelId one = p.Levels.Literal(1);
        ExprId boolT = p.C("Bool");
        ExprId tt = p.C("Bool", "true");
        ExprId nat = p.C("Nat");

        NameId myTrueName = nt.FromParts(prefix + "MyTrue");
        p.Tc.AddDeclaration(ConstantKind.Definition, myTrueName, [], boolT, tt);
        ExprId myTrue = a.Const(myTrueName, []);
        ExprId EqB(ExprId x, ExprId y)
            => a.App(a.App(a.App(a.Const(nt.FromParts("Eq"), [one]), boolT), x), y);

        NameId t = nt.FromParts(prefix + "T");
        NameId u = nt.FromParts("_");
        ExprId tC = a.Const(t, []);
        ExprId ctor1 = a.Forall(u, EqB(myTrue, tt), tC);
        ExprId ctor2 = a.Forall(u, nat, a.Forall(u, EqB(myTrue, tt), a.Forall(u, nat, tC)));
        p.Tc.MotiveUniverse = nt.FromParts("u");
        RecursorMeta rec = p.Tc.AddInductive(
            new InductiveDecl(t, [], a.Sort(one), 0, 0,
                [new ConstructorDecl(nt.Str(t, "mk1"), ctor1), new ConstructorDecl(nt.Str(t, "mk2"), ctor2)]),
            nt.Str(t, "rec"));
        return new Family { P = p, Rec = rec, TrueEqTrue = EqB(tt, tt) };
    }

    private static List<ExprId> Binders(ExprArena a, ExprId rule, out ExprId body)
    {
        var binders = new List<ExprId>();
        ExprId cur = rule;
        while (a.Kind(cur) == ExprKind.Lam)
        {
            binders.Add(cur);
            cur = a.BindingBody(cur);
        }

        body = cur;
        return binders;
    }

    /// <summary>The rule's binders around <paramref name="body"/>, one binder type respelled.</summary>
    private static ExprId Rebuild(ExprArena a, List<ExprId> binders, ExprId body, int respellAt, ExprId respelled)
    {
        ExprId acc = body;
        for (int i = binders.Count - 1; i >= 0; i--)
        {
            ExprId domain = i == respellAt ? respelled : a.BindingDomain(binders[i]);
            acc = a.Lam(a.BinderName(binders[i]), domain, acc, a.Binder(binders[i]));
        }

        return acc;
    }

    /// <summary>
    /// The calls the driver makes for a family with two constructors, in its order, with a
    /// comparison handed to the old kernel's machine before each. A second rule whose body names
    /// <c>motive</c> where the derived one names <c>b</c> must not match, nor may a rule with
    /// <c>h</c>'s type respelled, and the honest ones must.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_rule_naming_the_wrong_variable_does_not_match_after_a_closed_boolean_binder(bool useValueChecker)
    {
        Family f = Declare(useValueChecker, "rrlA");
        ExprArena a = f.P.Arena;
        TypeChecker tc = f.P.Tc;

        // rule 0: fun motive minor1 minor2 h => minor1 h
        List<ExprId> b0 = Binders(a, f.Rec.RuleRightHandSides[0], out ExprId body0);
        Assert.Equal(4, b0.Count);
        // rule 1: fun motive minor1 minor2 a h b => minor2 a h b
        List<ExprId> b1 = Binders(a, f.Rec.RuleRightHandSides[1], out ExprId body1);
        Assert.Equal(6, b1.Count);
        Assert.Equal(a.App(a.App(a.App(a.BVar(3), a.BVar(2)), a.BVar(1)), a.BVar(0)), body1);

        long directBefore = tc.ValueCheckerDirectCalls;
        Assert.True(tc.IsDefEq(a.BindingDomain(b0[3]), f.TrueEqTrue));
        Assert.True(tc.RuleMatches(f.Rec, 0, Rebuild(a, b0, body0, 3, a.BindingDomain(b0[3]))));
        Assert.False(tc.RuleMatches(f.Rec, 0, Rebuild(a, b0, body0, 3, f.TrueEqTrue)));
        Assert.True(tc.IsDefEq(f.TrueEqTrue, a.BindingDomain(b1[4])));

        // fun motive minor1 minor2 a h b => minor2 a h motive
        ExprId wrongBody = a.App(a.App(a.App(a.BVar(3), a.BVar(2)), a.BVar(1)), a.BVar(5));
        foreach (ExprId type in (ExprId[])[f.TrueEqTrue, a.BindingDomain(b1[4])])
        {
            Assert.False(
                tc.RuleMatches(f.Rec, 1, Rebuild(a, b1, wrongBody, 4, type)),
                "a rule whose body names another variable than the derived rule's must not match");
        }

        // The honest second rule matches as Lean writes it, and only so.
        Assert.False(tc.RuleMatches(f.Rec, 1, Rebuild(a, b1, body1, 4, f.TrueEqTrue)));
        Assert.True(tc.RuleMatches(f.Rec, 1, Rebuild(a, b1, body1, 4, a.BindingDomain(b1[4]))));

        if (useValueChecker)
            Assert.True(tc.ValueCheckerDirectCalls > directBefore, "the value kernel compared no binder type");
        else
            Assert.Equal(0, tc.ValueCheckerDirectCalls);
    }

    /// <summary>
    /// A comparison handed to the old kernel's machine leaves every variable that was in the
    /// local context where it was, with its type.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_closed_boolean_comparison_leaves_the_local_context_as_it_was(bool useValueChecker)
    {
        Family f = Declare(useValueChecker, "rrlB");
        ExprArena a = f.P.Arena;
        TypeChecker tc = f.P.Tc;

        int locals = tc.LocalCount;
        Assert.True(locals > 0, "admitting the family left no variables to lose");
        var types = new ExprId[locals];
        for (int i = 0; i < locals; i++) Assert.True(tc.TryLocalType((uint)i, out types[i]));
        long generation = tc.LocalContextGeneration;

        List<ExprId> b0 = Binders(a, f.Rec.RuleRightHandSides[0], out _);
        Assert.True(tc.IsDefEq(a.BindingDomain(b0[3]), f.TrueEqTrue));

        Assert.Equal(locals, tc.LocalCount);
        Assert.Equal(generation, tc.LocalContextGeneration);
        for (int i = 0; i < locals; i++)
        {
            Assert.True(tc.TryLocalType((uint)i, out ExprId type));
            Assert.Equal(types[i], type);
        }
    }

    /// <summary>
    /// Variables the old kernel's machine enters while it reduces the closed Boolean are taken
    /// back when it is done, and the ones that were there before stay.
    /// </summary>
    /// <remarks>
    /// The Boolean is <c>Eq.rec (motive := fun _ _ => Bool) Bool.true h</c> for an axiom
    /// <c>h : (fun x => x) = (fun y => id y)</c>. The machine reduces it by the K rule, which
    /// compares the two functions and so enters a binder. That variable's type is among the
    /// terms the hand-off rolls back, so it must not stay in the local context.
    /// </remarks>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Variables_entered_during_a_closed_boolean_reduction_are_taken_back(bool useValueChecker)
    {
        Family f = Declare(useValueChecker, "rrlC");
        LeanCorePrelude p = f.P;
        ExprArena a = p.Arena;
        NameTable nt = p.Names;
        TypeChecker tc = p.Tc;
        LevelId one = p.Levels.Literal(1);
        ExprId boolT = p.C("Bool");
        ExprId tt = p.C("Bool", "true");
        ExprId nat = p.C("Nat");
        NameId u = nt.FromParts("_");

        // A binder type nothing else here has entered a binder with, so that the variable
        // for it is a new one.
        ExprId elem = a.Forall(u, boolT, a.Forall(u, nat, a.Forall(u, boolT, nat)));
        ExprId natToNat = a.Forall(u, elem, elem);

        NameId idName = nt.FromParts("rrlCId");
        tc.AddDeclaration(ConstantKind.Definition, idName, [], natToNat, a.Lam(u, elem, a.BVar(0)));
        ExprId direct = a.Lam(nt.FromParts("x"), elem, a.BVar(0));
        ExprId through = a.Lam(nt.FromParts("y"), elem, a.App(a.Const(idName, []), a.BVar(0)));
        ExprId EqF(ExprId x, ExprId y)
            => a.App(a.App(a.App(a.Const(nt.FromParts("Eq"), [one]), natToNat), x), y);
        NameId hName = nt.FromParts("rrlCH");
        tc.AddDeclaration(ConstantKind.Axiom, hName, [], EqF(direct, through), null);

        ExprId motive = a.Lam(nt.FromParts("b"), natToNat, a.Lam(nt.FromParts("h"), EqF(direct, a.BVar(0)), boolT));
        ExprId boolean = a.App(a.App(a.App(a.App(a.App(a.App(
            a.Const(nt.FromParts("Eq", "rec"), [one, one]), natToNat), direct), motive), tt), through),
            a.Const(hName, []));

        // Admit a family again so that the local context holds variables when the comparison is made.
        Family again = DeclareIn(p, "rrlCAgain");
        int locals = tc.LocalCount;
        Assert.True(locals > 0, "admitting the family left no variables to lose");
        var types = new ExprId[locals];
        for (int i = 0; i < locals; i++) Assert.True(tc.TryLocalType((uint)i, out types[i]));

        Assert.True(tc.IsDefEq(boolean, tt));

        if (useValueChecker)
        {
            Assert.Equal(locals, tc.LocalCount);
            for (int i = 0; i < locals; i++)
            {
                Assert.True(tc.TryLocalType((uint)i, out ExprId type));
                Assert.Equal(types[i], type);
            }
        }

        Assert.NotNull(again.Rec);
    }

    /// <summary>
    /// What the value kernel learned about a term over a free variable is not used once the
    /// local context has been emptied and the variable's id given to another variable.
    /// </summary>
    [Fact]
    public void What_was_found_under_one_local_context_is_not_used_under_the_next()
    {
        LeanCorePrelude p = LeanCorePrelude.Load(useValueChecker: true);
        ExprArena a = p.Arena;
        TypeChecker tc = p.Tc;
        ExprId nat = p.C("Nat");

        DiscardAllTermCaches(tc);
        ExprId x = PushLocal(tc, nat);
        ExprId succX = a.App(p.C("Nat", "succ"), x);
        long directBefore = tc.ValueCheckerDirectCalls;
        Assert.Equal(nat, tc.Infer(succX));
        Assert.Equal(nat, tc.Infer(succX));
        Assert.True(tc.ValueCheckerDirectCalls > directBefore, "the value kernel inferred nothing");

        DiscardAllTermCaches(tc);
        ExprId y = PushLocal(tc, p.C("Bool"));
        Assert.Equal(x, y);
        Assert.Throws<TypeCheckException>(() => tc.Infer(succX));
    }

    private static void DiscardAllTermCaches(TypeChecker tc)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        method.Invoke(tc, null);
    }

    private static ExprId PushLocal(TypeChecker tc, ExprId type)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "PushLocal", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("PushLocal method is missing.");
        return (ExprId)method.Invoke(tc, [type])!;
    }
}
