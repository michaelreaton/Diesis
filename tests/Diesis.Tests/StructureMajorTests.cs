using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What a recursor of a structure does with a major premise that is no constructor. Each answer
/// is the one Lean's own kernel gave, 4.36.0 and 4.37.1, for the same declarations.
/// </summary>
public abstract class StructureMajorTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    // Lean 4.36 never takes a proof apart. Later kernels do.
    private static bool TakesProofsApart => LeanProfile.Version != "4.36.0";

    /// <summary>
    /// I.rec (fun l r => branch) h, against what it is when h is taken apart: a branch that names
    /// no field is itself, and g l is g h.1. PU.{u} (A : Prop) : Sort u is a proposition at 0 alone.
    /// </summary>
    [Theory]
    [InlineData("Both", "", true)]
    [InlineData("Pair", "", false)]
    [InlineData("PU", "0", true)]
    [InlineData("PU", "1", false)]
    [InlineData("PU", "v", false)]
    [InlineData("PU", "max v 1", false)]
    [InlineData("PU", "imax 1 0", true)]
    [InlineData("PU", "imax v 0", true)]
    public void A_branch_that_names_no_field_needs_a_major_that_can_be_taken_apart(string structure, string level, bool proof)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, a) { MotiveUniverse = names.FromParts("m"), UseValueChecker = UseValueChecker };
        NameId N(string s) => names.FromParts(s);
        ExprId C(string s, params LevelId[] ls) => a.Const(N(s), ls);
        ExprId App(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = a.App(fn, arg);
            return fn;
        }
        ExprId Pi(ExprId from, ExprId to) => a.Forall(N("x"), from, to);
        ExprId Lam(ExprId type, ExprId body) => a.Lam(N("x"), type, body);
        void Axiom(string name, ExprId type, params NameId[] us) => tc.AddDeclaration(ConstantKind.Axiom, N(name), us, type, null);

        LevelId zero = LevelArena.Zero, one = levels.Literal(1), v = levels.Param(N("v"));
        LevelId at = level switch
        {
            "" or "0" => zero, "1" => one, "v" => v, "max v 1" => levels.Max(v, one),
            "imax 1 0" => levels.IMax(one, zero), _ => levels.IMax(v, zero),
        };
        bool universe = structure == "PU";
        ExprId prop = a.Sort(zero), field = structure == "Pair" ? a.Sort(one) : prop;
        LevelId u = levels.Param(N("u"));
        NameId[] us = universe ? [N("u")] : [];
        LevelId[] own = universe ? [u] : [];
        // Two parameters, and a field of each.
        ExprId result = universe ? a.Sort(u) : structure == "Pair" ? a.Sort(one) : prop;
        tc.AddInductive(new InductiveDecl(N(structure), us, Pi(field, Pi(field, result)), 2, 0,
            [new ConstructorDecl(N(structure + ".mk"), Pi(field, Pi(field, Pi(a.BVar(1), Pi(a.BVar(1), App(C(structure, own), a.BVar(3), a.BVar(2)))))))]),
            N(structure + ".rec"));
        TestBuiltins.Reserve(names, a, tc).AddNat();
        ExprId nat = C("Nat");
        Axiom("A", field);
        Axiom("B", field);
        Axiom("g", Pi(C("A"), nat));
        Axiom("c", nat);
        LevelId[] here = universe ? [at] : [];
        ExprId type = App(C(structure, here), C("A"), C("B"));
        NameId[] scope = universe ? [N("v")] : [];
        LevelId[] scopeLevels = universe ? [v] : [];
        Axiom("h", type, scope);
        Axiom("P", Pi(nat, Pi(nat, prop)));
        Axiom("r", Pi(nat, App(C("P"), a.BVar(0), a.BVar(0))));
        ExprId h = C("h", scopeLevels);
        ExprId Rec(ExprId branch, ExprId major) => App(C(structure + ".rec", [one, .. here]), C("A"), C("B"),
            Lam(type, nat), Lam(C("A"), Lam(C("B"), branch)), major);

        bool apart = !proof || TakesProofsApart;
        var reference = new RefChecker(env, a, tc);
        int next = 0;
        void Same(bool expected, ExprId left, ExprId right)
        {
            Assert.Equal(expected, tc.IsDefEq(left, right));
            Assert.Equal(expected, tc.IsDefEq(right, left));
            Assert.Equal(expected, reference.IsDefEq(left, right));
            NameId name = N($"t{next++}");
            Exception? thrown = Record.Exception(() => tc.AddDeclaration(
                ConstantKind.Theorem, name, scope, App(C("P"), left, right), App(C("r"), right)));
            Assert.True(expected ? thrown is null : thrown is TypeCheckException, $"{name.Value}: {thrown}");
        }

        Same(apart, Rec(C("c"), h), C("c"));
        Same(false, Rec(C("c"), h), a.NatLit(7));
        // The stuck term is still itself, and a constructor is taken apart everywhere.
        Same(true, Rec(C("c"), h), Rec(C("c"), h));
        Axiom("x", C("A"));
        Axiom("y", C("B"));
        ExprId made = App(C(structure + ".mk", here), C("A"), C("B"), C("x"), C("y"));
        Same(true, Rec(C("c"), made), C("c"));
        Same(true, Rec(App(C("g"), a.BVar(1)), made), App(C("g"), C("x")));
        // Lean 4.37 answers yes for a proof here too. Diesis says no unless the declaration carries
        // the feature flags of 4.38, which refuses more than Lean and never accepts more.
        if (!proof || !TakesProofsApart)
            Same(apart, Rec(App(C("g"), a.BVar(1)), h), App(C("g"), a.Proj(N(structure), 0, h)));
    }
}

public sealed class StructureMajorTests(ValueKernelClassGuard guard) : StructureMajorTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class StructureMajorTests_TermKernel(ValueKernelClassGuard guard) : StructureMajorTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
