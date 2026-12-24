// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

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
        Same(apart, Rec(App(C("g"), a.BVar(1)), h), App(C("g"), a.Proj(N(structure), 0, h)));
    }

    /// <summary>
    /// Lean 4.36 reduces a proof to find its constructor. From 4.37 on a proof stays as it is written,
    /// and it is taken apart if its type is a structure. Any other value is reduced in every version.
    /// Each type has one constructor and is a proposition at 0 alone. The recursor over a major m is
    /// compared with its branch, the constant c.
    /// </summary>
    [Theory]
    // Structure.{u} (A : Prop) : Sort u, mk : A -> Structure A
    [InlineData("Structure", "0", "theorem", true, true)]
    [InlineData("Structure", "0", "definition", true, true)]
    [InlineData("Structure", "0", "axiom", false, true)]
    [InlineData("Structure", "0", "constructor", true, true)]
    [InlineData("Structure", "1", "axiom", true, true)]
    // Unit.{u} : Sort u, mk : Unit
    [InlineData("Unit", "0", "axiom", false, true)]
    [InlineData("Unit", "1", "axiom", true, true)]
    [InlineData("Unit", "v", "axiom", true, true)]
    // Indexed.{u} (A : Prop) : Nat -> Sort u, mk : A -> Indexed A 0
    [InlineData("Indexed", "0", "theorem", true, false)]
    [InlineData("Indexed", "0", "definition", true, false)]
    [InlineData("Indexed", "0", "axiom", false, false)]
    [InlineData("Indexed", "0", "constructor", true, true)]
    [InlineData("Indexed", "1", "definition", true, true)]
    [InlineData("Indexed", "1", "axiom", false, false)]
    [InlineData("Indexed", "v", "definition", true, true)]
    [InlineData("Indexed", "max v 1", "definition", true, true)]
    [InlineData("Indexed", "imax v 0", "axiom", false, false)]
    // Recursive (A : Prop) : Prop, mk : A -> (False -> Recursive A) -> Recursive A
    [InlineData("Recursive", "", "theorem", true, false)]
    [InlineData("Recursive", "", "definition", true, false)]
    [InlineData("Recursive", "", "axiom", false, false)]
    [InlineData("Recursive", "", "constructor", true, true)]
    public void A_proof_is_reduced_for_its_constructor_only_by_4_36(string family, string level, string kind, bool lean436, bool later)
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

        LevelId zero = LevelArena.Zero, one = levels.Literal(1), u = levels.Param(N("u")), v = levels.Param(N("v"));
        LevelId at = level switch
        {
            "" or "0" => zero, "1" => one, "v" => v, "max v 1" => levels.Max(v, one), _ => levels.IMax(v, zero),
        };
        bool recursive = family == "Recursive", indexed = family == "Indexed", unit = family == "Unit";
        ExprId prop = a.Sort(zero);
        TestBuiltins.Reserve(names, a, tc).AddNat();
        ExprId nat = C("Nat"), nil = a.NatLit(0);
        NameId[] us = recursive ? [] : [N("u")];
        LevelId[] own = recursive ? [] : [u], here = recursive ? [] : [at];
        ExprId Of(LevelId[] ls, ExprId parameter)
            => unit ? C(family, ls) : indexed ? App(C(family, ls), parameter, nil) : App(C(family, ls), parameter);

        tc.AddInductive(new InductiveDecl(N("False"), [], prop, 0, 0, []), N("False.rec"));
        ExprId sort = recursive ? prop : a.Sort(u);
        ExprId type = unit ? sort : Pi(prop, indexed ? Pi(nat, sort) : sort);
        ExprId mkType = unit ? Of(own, default)
            : Pi(prop, Pi(a.BVar(0), recursive
                ? Pi(Pi(C("False"), Of(own, a.BVar(2))), Of(own, a.BVar(2)))
                : Of(own, a.BVar(1))));
        tc.AddInductive(new InductiveDecl(N(family), us, type, unit ? 0u : 1u, indexed ? 1u : 0u,
            [new ConstructorDecl(N(family + ".mk"), mkType)]), N(family + ".rec"));

        void Axiom(string name, ExprId of, params NameId[] scope) => tc.AddDeclaration(ConstantKind.Axiom, N(name), scope, of, null);
        Axiom("A", prop);
        Axiom("a", C("A"));
        Axiom("c", nat);
        ExprId mk = C(family + ".mk", here);
        ExprId made = unit ? mk : App(mk, C("A"), C("a"));
        if (recursive)
            made = App(made, Lam(C("False"), App(C("False.rec", zero), Lam(C("False"), Of(here, C("A"))), a.BVar(0))));
        ExprId majorType = Of(here, C("A"));
        NameId[] vs = recursive ? [] : [N("v")];
        LevelId[] atV = recursive ? [] : [v];
        ExprId major = C("m0", atV);
        switch (kind)
        {
            case "axiom": Axiom("m0", majorType, vs); break;
            case "constructor": major = made; break;
            default:
                tc.AddDeclaration(kind == "theorem" ? ConstantKind.Theorem : ConstantKind.Definition, N("m0"), vs, majorType, made);
                break;
        }

        ExprId branch = C("c");
        if (recursive) branch = Lam(C("A"), Lam(Pi(C("False"), Of(here, C("A"))), Lam(Pi(C("False"), nat), branch)));
        else if (!unit) branch = Lam(C("A"), branch);
        ExprId motive = indexed ? Lam(nat, Lam(App(C(family, here), C("A"), a.BVar(0)), nat)) : Lam(majorType, nat);
        ExprId rec = C(family + ".rec", [one, .. here]);
        if (!unit) rec = App(rec, C("A"));
        rec = App(rec, motive, branch);
        if (indexed) rec = App(rec, nil);
        ExprId matching = Lam(majorType, App(rec, a.BVar(0)));
        rec = App(rec, major);

        Axiom("P", Pi(nat, Pi(nat, prop)));
        Axiom("r", Pi(nat, App(C("P"), a.BVar(0), a.BVar(0))));
        bool expected = LeanProfile.Version == "4.36.0" ? lean436 : later;
        // The type of the whole is a number in every case.
        tc.AddDeclaration(ConstantKind.Definition, N("typed"), vs, nat, rec);
        Assert.Equal(expected, tc.IsDefEq(rec, C("c")));
        Assert.Equal(expected, tc.IsDefEq(C("c"), rec));
        Assert.Equal(expected, new RefChecker(env, a, tc).IsDefEq(rec, C("c")));
        Exception? thrown = Record.Exception(() => tc.AddDeclaration(
            ConstantKind.Theorem, N("t"), vs, App(C("P"), rec, C("c")), App(C("r"), C("c"))));
        Assert.True(expected ? thrown is null : thrown is TypeCheckException, $"{thrown}");
        // The same through a definition that matches on its argument.
        tc.AddDeclaration(ConstantKind.Definition, N("matching"), vs, Pi(majorType, nat), matching);
        ExprId call = App(C("matching", atV), major);
        Assert.Equal(expected, tc.IsDefEq(call, C("c")));
        Assert.Equal(expected, tc.IsDefEq(C("c"), call));
        // It is still itself, and never another number.
        Assert.True(tc.IsDefEq(rec, rec));
        Assert.False(tc.IsDefEq(rec, a.NatLit(7)));
    }

    /// <summary>
    /// Wit (A : Type) : Prop, mk : A -> Wit A is shaped like a structure and hides data. Its recursor
    /// eliminates into propositions only, and no version takes such a proof apart.
    /// </summary>
    [Fact]
    public void A_witness_does_not_come_out_of_a_proof()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, a) { MotiveUniverse = names.FromParts("m"), UseValueChecker = UseValueChecker };
        NameId N(string s) => names.FromParts(s);
        ExprId C(string s) => a.Const(N(s), []);
        ExprId Pi(ExprId from, ExprId to) => a.Forall(N("x"), from, to);
        ExprId Lam(ExprId type, ExprId body) => a.Lam(N("x"), type, body);
        ExprId prop = a.Sort(LevelArena.Zero), type = a.Sort(levels.Literal(1));
        tc.AddInductive(new InductiveDecl(N("Wit"), [], Pi(type, prop), 1, 0,
            [new ConstructorDecl(N("Wit.mk"), Pi(type, Pi(a.BVar(0), a.App(C("Wit"), a.BVar(1)))))]), N("Wit.rec"));
        void Axiom(string name, ExprId of) => tc.AddDeclaration(ConstantKind.Axiom, N(name), [], of, null);
        Axiom("A", type);
        Axiom("Q", prop);
        Axiom("q", Pi(C("A"), C("Q")));
        ExprId wit = a.App(C("Wit"), C("A"));
        Axiom("h", wit);
        ExprId Rec(ExprId branch)
            => a.App(a.App(a.App(a.App(C("Wit.rec"), C("A")), Lam(wit, C("Q"))), Lam(C("A"), branch)), C("h"));

        Assert.False(tc.FindRecursor(N("Wit.rec"))!.TakesProofsApart);
        Axiom("k", C("Q"));
        foreach (ExprId branch in new[] { a.App(C("q"), a.BVar(0)), C("k") })
        {
            ExprId rec = Rec(branch);
            tc.AddDeclaration(ConstantKind.Theorem, N($"t{branch.Value}"), [], C("Q"), rec);
            Assert.Equal(rec, tc.Whnf(rec));
            Assert.Equal(rec, new RefChecker(env, a, tc).Whnf(rec));
        }
        Assert.Throws<TypeCheckException>(() => tc.AddDeclaration(
            ConstantKind.Definition, N("out"), [], C("A"), a.Proj(N("Wit"), 0, C("h"))));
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
