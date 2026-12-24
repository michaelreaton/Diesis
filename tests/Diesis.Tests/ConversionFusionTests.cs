// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Adversarial and regression tests for V5 conversion fast paths, stronger
/// static non-proof detection, multi-argument lambda body matching, fused
/// projection unfolding, decision-tree/general-leaf cases reduction, and
/// fused projection over recursor-returning definitions (e.g. brecOn.go).
/// </summary>
public sealed class ConversionFusionTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u_motive"), UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Pi(string name, ExprId a, ExprId b) => Arena.Forall(N(name), a, b);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Apps(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }

        public void AddMyNat()
        {
            ExprId n = C("MyNat");
            Tc.AddInductive(new InductiveDecl(N("MyNat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("MyNat.zero"), n),
                new ConstructorDecl(N("MyNat.succ"), Arrow(n, n)),
            ]), N("MyNat.rec"));
            NameId u = N("u");
            LevelId lu = Levels.Param(u);
            ExprId motTy = Arrow(n, Arena.Sort(lu));
            ExprId ty = Pi("motive", motTy, Pi("t", n,
                Pi("hz", Apps(Arena.BVar(1), C("MyNat.zero")),
                Pi("hs", Pi("k", n, Apps(Arena.BVar(3), Apps(C("MyNat.succ"), Arena.BVar(0)))),
                    Apps(Arena.BVar(3), Arena.BVar(2))))));
            ExprId val = Lam(motTy, Lam(n,
                Lam(Apps(Arena.BVar(1), C("MyNat.zero")),
                Lam(Pi("k", n, Apps(Arena.BVar(3), Apps(C("MyNat.succ"), Arena.BVar(0)))),
                    Apps(C("MyNat.rec", lu), Arena.BVar(3), Arena.BVar(1),
                        Lam(n, Lam(Apps(Arena.BVar(4), Arena.BVar(0)), Apps(Arena.BVar(2), Arena.BVar(1)))),
                        Arena.BVar(2))))));
            Tc.AddDeclaration(ConstantKind.Definition, N("MyNat.casesOn"), [u], ty, val, ReducibilityKind.Abbrev);
        }

        public ExprId MyNatLit(int k)
        {
            ExprId cur = C("MyNat.zero");
            for (int i = 0; i < k; i++) cur = Apps(C("MyNat.succ"), cur);
            return cur;
        }
    }

    [Fact]
    public void Rigid_application_rechecks_the_suffix_after_a_convertible_middle_pair()
    {
        var f = new Fixture();
        f.AddMyNat();
        ExprId nat = f.C("MyNat");
        ExprId relation = f.Arrow(nat, f.Arrow(nat, f.Arrow(nat, f.Prop)));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("R"), [], relation, null);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wrap"), [], f.Arrow(nat, nat),
            f.Lam(nat, f.Arena.BVar(0)));
        ExprId zero = f.MyNatLit(0);
        ExprId one = f.MyNatLit(1);
        ExprId wrapped = f.Apps(f.C("wrap"), one);
        ExprId Apply(ExprId head, ExprId middle, ExprId last) => f.Apps(head, zero, middle, last);
        ExprId r = f.C("R");
        Assert.False(f.Tc.IsDefEq(Apply(r, wrapped, zero), Apply(r, one, one)));
        Assert.True(f.Tc.IsDefEq(Apply(r, wrapped, one), Apply(r, one, wrapped)));
        Assert.False(f.Tc.IsDefEq(Apply(r, zero, one), Apply(r, one, one)));

        ExprId UnderBinder(ExprId middle, ExprId last) =>
            f.Lam(relation, Apply(f.Arena.BVar(0), middle, last));
        Assert.False(f.Tc.IsDefEq(UnderBinder(one, zero), UnderBinder(wrapped, one)));
        Assert.True(f.Tc.IsDefEq(UnderBinder(wrapped, one), UnderBinder(one, wrapped)));
    }

    [Fact]
    public void Reducing_a_recursor_must_use_the_delta_target_of_its_result()
    {
        var f = new Fixture();
        f.AddMyNat();
        ExprId nat = f.C("MyNat");
        ExprId zero = f.MyNatLit(0);
        ExprId one = f.MyNatLit(1);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wrap"), [], f.Arrow(nat, nat),
            f.Lam(nat, f.Arena.BVar(0)));
        ExprId reduced = f.Apps(f.C("wrap"), zero);
        ExprId rec = f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
            f.Lam(nat, nat), reduced, f.Lam(nat, f.Lam(nat, f.Arena.BVar(0))), zero);

        // The core step exposes wrap. A later comparison may find that step
        // already recorded while the wrapped value still needs delta.
        Assert.True(f.Tc.IsDefEq(rec, reduced));
        Assert.True(f.Tc.IsDefEq(rec, zero));
        Assert.False(f.Tc.IsDefEq(rec, one));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("wrap"), one), rec));
    }

    [Fact]
    public void Multi_discriminant_decision_tree_matcher_selects_exact_branch_and_tracks_redefinition()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddMyNat();
        foreach (string p in new[] { "A", "B", "C", "D" })
        {
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(p), [], f.Prop, null);
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(p.ToLowerInvariant()), [], f.C(p), null);
        }
        ExprId nat = f.C("MyNat");
        ExprId mot = f.Lam(nat, f.Prop);

        // match2 x y h_zz h_zs h_sz h_ss :=
        //   MyNat.casesOn (fun _ => Prop) x
        //     (MyNat.casesOn (fun _ => Prop) y h_zz (fun b => h_zs b))
        //     (fun a => MyNat.casesOn (fun _ => Prop) y (h_sz a) (fun b => h_ss a b))
        ExprId match2Ty = f.Arrow(nat, f.Arrow(nat,
            f.Arrow(f.Prop,
            f.Arrow(f.Arrow(nat, f.Prop),
            f.Arrow(f.Arrow(nat, f.Prop),
            f.Arrow(f.Arrow(nat, f.Arrow(nat, f.Prop)), f.Prop))))));
        ExprId branchZ = f.Apps(f.C("MyNat.casesOn", f.Levels.Literal(1)), mot, a.BVar(4),
            a.BVar(3),
            f.Lam(nat, f.Apps(a.BVar(3), a.BVar(0))));
        ExprId branchS = f.Lam(nat, f.Apps(f.C("MyNat.casesOn", f.Levels.Literal(1)), mot, a.BVar(5),
            f.Apps(a.BVar(2), a.BVar(0)),
            f.Lam(nat, f.Apps(a.BVar(2), a.BVar(1), a.BVar(0)))));
        ExprId match2Val = f.Lam(nat, f.Lam(nat,
            f.Lam(f.Prop,
            f.Lam(f.Arrow(nat, f.Prop),
            f.Lam(f.Arrow(nat, f.Prop),
            f.Lam(f.Arrow(nat, f.Arrow(nat, f.Prop)),
                f.Apps(f.C("MyNat.casesOn", f.Levels.Literal(1)), mot, a.BVar(5), branchZ, branchS)))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("match2"), [], match2Ty, match2Val);

        // A predicate reading MyNat values so swapped fields (a vs b) are distinguishable.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Tag"), [], f.Arrow(nat, f.Arrow(nat, f.Prop)), null);
        ExprId hzs = f.Lam(nat, f.Apps(f.C("Tag"), f.MyNatLit(0), a.BVar(0)));
        ExprId hsz = f.Lam(nat, f.Apps(f.C("Tag"), a.BVar(0), f.MyNatLit(0)));
        ExprId hss = f.Lam(nat, f.Lam(nat, f.Apps(f.C("Tag"), a.BVar(1), a.BVar(0))));

        ExprId Call(int x, int y) => f.Apps(f.C("match2"), f.MyNatLit(x), f.MyNatLit(y), f.C("A"), hzs, hsz, hss);

        Assert.True(f.Tc.IsDefEq(Call(0, 0), f.C("A")));
        Assert.False(f.Tc.IsDefEq(Call(0, 0), f.C("B")));
        Assert.True(f.Tc.IsDefEq(Call(0, 3), f.Apps(f.C("Tag"), f.MyNatLit(0), f.MyNatLit(2))));
        Assert.False(f.Tc.IsDefEq(Call(0, 3), f.Apps(f.C("Tag"), f.MyNatLit(2), f.MyNatLit(0))));
        Assert.True(f.Tc.IsDefEq(Call(4, 0), f.Apps(f.C("Tag"), f.MyNatLit(3), f.MyNatLit(0))));
        Assert.True(f.Tc.IsDefEq(Call(4, 2), f.Apps(f.C("Tag"), f.MyNatLit(3), f.MyNatLit(1))));
        Assert.False(f.Tc.IsDefEq(Call(4, 2), f.Apps(f.C("Tag"), f.MyNatLit(1), f.MyNatLit(3))));
    }

    [Fact]
    public void General_leaf_cases_preserves_universe_parameters_across_instantiations()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        NameId v = f.N("v");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);
        ExprId typeU = a.Sort(f.Levels.Succ(lu));
        ExprId typeV = a.Sort(f.Levels.Succ(lv));

        // MyOpt.{u} (α : Type u) : Type u with none | some (a : α)
        ExprId optTy = f.Pi("α", typeU, typeU);
        ExprId optU = f.Apps(f.C("MyOpt", lu), a.BVar(0));
        f.Tc.AddInductive(new InductiveDecl(f.N("MyOpt"), [u], optTy, 1, 0,
        [
            new ConstructorDecl(f.N("MyOpt.none"), f.Pi("α", typeU, optU)),
            new ConstructorDecl(f.N("MyOpt.some"), f.Pi("α", typeU, f.Arrow(a.BVar(0), f.Apps(f.C("MyOpt", lu), a.BVar(1))))),
        ]), f.N("MyOpt.rec"));

        // optCases.{w, u} (α : Type u) (motive : MyOpt α -> Sort w) (o : MyOpt α) (hn : motive none) (hs : ∀ a, motive (some a))
        NameId w = f.N("w");
        LevelId lw = f.Levels.Param(w);
        ExprId optA = f.Apps(f.C("MyOpt", lu), a.BVar(0));
        ExprId optMot = f.Arrow(optA, a.Sort(lw));
        ExprId casesTy = f.Pi("α", typeU,
            f.Pi("motive", optMot,
            f.Pi("o", f.Apps(f.C("MyOpt", lu), a.BVar(1)),
            f.Pi("hn", f.Apps(a.BVar(1), f.Apps(f.C("MyOpt.none", lu), a.BVar(2))),
            f.Pi("hs", f.Pi("x", a.BVar(3), f.Apps(a.BVar(3), f.Apps(f.C("MyOpt.some", lu), a.BVar(4), a.BVar(0)))),
                f.Apps(a.BVar(3), a.BVar(2)))))));
        ExprId casesVal = f.Lam(typeU,
            f.Lam(optMot,
            f.Lam(f.Apps(f.C("MyOpt", lu), a.BVar(1)),
            f.Lam(f.Apps(a.BVar(1), f.Apps(f.C("MyOpt.none", lu), a.BVar(2))),
            f.Lam(f.Pi("x", a.BVar(3), f.Apps(a.BVar(3), f.Apps(f.C("MyOpt.some", lu), a.BVar(4), a.BVar(0)))),
                f.Apps(f.C("MyOpt.rec", lw, lu), a.BVar(4), a.BVar(3), a.BVar(1), a.BVar(0), a.BVar(2)))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("MyOpt.casesOn"), [w, u], casesTy, casesVal, ReducibilityKind.Abbrev);

        // bind.{u, v} (α : Type u) (β : Type v) (o : MyOpt.{u} α) (fn : α -> MyOpt.{v} β) : MyOpt.{v} β
        //   := MyOpt.casesOn.{v+1, u} α (fun _ => MyOpt.{v} β) o (MyOpt.none.{v} β) (fun x => fn x)
        ExprId bindTy = f.Pi("α", typeU, f.Pi("β", typeV,
            f.Pi("o", f.Apps(f.C("MyOpt", lu), a.BVar(1)),
            f.Pi("fn", f.Arrow(a.BVar(2), f.Apps(f.C("MyOpt", lv), a.BVar(2))),
                f.Apps(f.C("MyOpt", lv), a.BVar(2))))));
        ExprId bindVal = f.Lam(typeU, f.Lam(typeV,
            f.Lam(f.Apps(f.C("MyOpt", lu), a.BVar(1)),
            f.Lam(f.Arrow(a.BVar(2), f.Apps(f.C("MyOpt", lv), a.BVar(2))),
                f.Apps(f.C("MyOpt.casesOn", f.Levels.Succ(lv), lu),
                    a.BVar(3),
                    f.Lam(f.Apps(f.C("MyOpt", lu), a.BVar(3)), f.Apps(f.C("MyOpt", lv), a.BVar(3))),
                    a.BVar(1),
                    f.Apps(f.C("MyOpt.none", lv), a.BVar(2)),
                    f.Lam(a.BVar(3), f.Apps(a.BVar(1), a.BVar(0))))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("MyOpt.bind"), [u, v], bindTy, bindVal);

        // Test bind at (0, 0) and (0, 1) in the same session: universe level v must not be conflated.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T0"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T1"), [], f.Type1, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("t0"), [], f.C("T0"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("t1"), [], f.C("T1"), null);

        LevelId l0 = LevelArena.Zero;
        LevelId l1 = f.Levels.Literal(1);
        ExprId f0 = f.Lam(f.C("T0"), f.Apps(f.C("MyOpt.some", l0), f.C("T0"), a.BVar(0)));
        ExprId f1 = f.Lam(f.C("T0"), f.Apps(f.C("MyOpt.some", l1), f.C("T1"), f.C("t1")));

        ExprId none0 = f.Apps(f.C("MyOpt.bind", l0, l0), f.C("T0"), f.C("T0"), f.Apps(f.C("MyOpt.none", l0), f.C("T0")), f0);
        ExprId none1 = f.Apps(f.C("MyOpt.bind", l0, l1), f.C("T0"), f.C("T1"), f.Apps(f.C("MyOpt.none", l0), f.C("T0")), f1);
        ExprId some1 = f.Apps(f.C("MyOpt.bind", l0, l1), f.C("T0"), f.C("T1"), f.Apps(f.C("MyOpt.some", l0), f.C("T0"), f.C("t0")), f1);

        Assert.True(f.Tc.IsDefEq(none0, f.Apps(f.C("MyOpt.none", l0), f.C("T0"))));
        Assert.True(f.Tc.IsDefEq(none1, f.Apps(f.C("MyOpt.none", l1), f.C("T1"))));
        Assert.False(f.Tc.IsDefEq(none0, f.Apps(f.C("MyOpt.none", l1), f.C("T1"))));
        Assert.True(f.Tc.IsDefEq(some1, f.Apps(f.C("MyOpt.some", l1), f.C("T1"), f.C("t1"))));
        Assert.False(f.Tc.IsDefEq(some1, f.Apps(f.C("MyOpt.none", l1), f.C("T1"))));
    }

    [Fact]
    public void Recursive_field_reduction_can_replace_the_projection_cache_entry()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        ExprId t = f.C("T");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op1"), [], f.Arrow(t, f.Arrow(t, t)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op2"), [], f.Arrow(t, f.Arrow(t, t)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], t, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("y"), [], t, null);

        // Two-level typeclass hierarchy: Inner (op : α -> α -> α), Outer (hop : α -> α -> α).
        ExprId binOp = f.Arrow(a.BVar(0), f.Arrow(a.BVar(1), a.BVar(2)));
        f.Tc.AddInductive(new InductiveDecl(f.N("Inner"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
            [new ConstructorDecl(f.N("Inner.mk"), f.Pi("α", f.Type0, f.Arrow(binOp, f.Apps(f.C("Inner"), a.BVar(1)))))]),
            f.N("Inner.rec"));
        f.Tc.AddInductive(new InductiveDecl(f.N("Outer"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
            [new ConstructorDecl(f.N("Outer.mk"), f.Pi("α", f.Type0, f.Arrow(binOp, f.Apps(f.C("Outer"), a.BVar(1)))))]),
            f.N("Outer.rec"));

        // Inner.op (α : Type) (s : Inner α) : α -> α -> α := s.0
        ExprId innerOpTy = f.Pi("α", f.Type0, f.Arrow(f.Apps(f.C("Inner"), a.BVar(0)), f.Arrow(a.BVar(1), f.Arrow(a.BVar(2), a.BVar(3)))));
        ExprId innerOpVal = f.Lam(f.Type0, f.Lam(f.Apps(f.C("Inner"), a.BVar(0)), a.Proj(f.N("Inner"), 0, a.BVar(0))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("Inner.op"), [], innerOpTy, innerOpVal, ReducibilityKind.Abbrev);

        // Outer.op (α : Type) (s : Outer α) : α -> α -> α := s.0
        ExprId outerOpTy = f.Pi("α", f.Type0, f.Arrow(f.Apps(f.C("Outer"), a.BVar(0)), f.Arrow(a.BVar(1), f.Arrow(a.BVar(2), a.BVar(3)))));
        ExprId outerOpVal = f.Lam(f.Type0, f.Lam(f.Apps(f.C("Outer"), a.BVar(0)), a.Proj(f.N("Outer"), 0, a.BVar(0))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("Outer.op"), [], outerOpTy, outerOpVal, ReducibilityKind.Abbrev);

        // 0-arg NeuConst instance: instInnerT := Inner.mk T op1
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("instInnerT"), [], f.Apps(f.C("Inner"), t),
            f.Apps(f.C("Inner.mk"), t, f.C("op1")));
        // Parameterized NeuApp instance: instOuter α i := Outer.mk α (Inner.op α i)
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("instOuter"), [],
            f.Pi("α", f.Type0, f.Arrow(f.Apps(f.C("Inner"), a.BVar(0)), f.Apps(f.C("Outer"), a.BVar(1)))),
            f.Lam(f.Type0, f.Lam(f.Apps(f.C("Inner"), a.BVar(0)),
                f.Apps(f.C("Outer.mk"), a.BVar(1), f.Apps(f.C("Inner.op"), a.BVar(1), a.BVar(0))))));

        ExprId plain = f.Apps(f.C("Outer.op"), t, f.Apps(f.C("instOuter"), t, f.C("instInnerT")), f.C("x"), f.C("y"));
        Assert.True(f.Tc.IsDefEq(plain, f.Apps(f.C("op1"), f.C("x"), f.C("y"))));
        Assert.False(f.Tc.IsDefEq(plain, f.Apps(f.C("op2"), f.C("x"), f.C("y"))));
        Assert.False(f.Tc.IsDefEq(plain, f.Apps(f.C("op1"), f.C("y"), f.C("x"))));

        // Force a cache collision while the outer call is still consuming
        // its arguments. The identity function has no projection arity.
        ExprId innerT = f.Apps(f.C("Inner"), t);
        ExprId x = a.BVar(0);
        for (uint fresh = 100; ((uint)a.Count & 4095) != (innerOpVal.Value & 4095); fresh++)
            a.BVar(fresh);
        ExprId identity = f.Lam(innerT, x);
        Assert.Equal(innerOpVal.Value & 4095, identity.Value & 4095);
        Assert.NotEqual(innerOpVal, identity);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("idInner"), [],
            f.Arrow(innerT, innerT), identity);

        ExprId wrapped = f.Apps(f.C("idInner"), f.C("instInnerT"));
        ExprId call = f.Apps(f.C("Outer.op"), t, f.Apps(f.C("instOuter"), t, wrapped), f.C("x"), f.C("y"));
        ExprId result = f.Tc.Whnf(call);
        Assert.True(f.Tc.IsDefEq(result, f.Apps(f.C("op1"), f.C("x"), f.C("y"))));
        Assert.False(f.Tc.IsDefEq(result, f.Apps(f.C("op1"), f.C("y"), f.C("x"))));
    }

    [Fact]
    public void BrecOn_projection_fusion_reduces_structural_recursion_and_respects_major_dependency()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddMyNat();
        ExprId nat = f.C("MyNat");

        // Pair (α β : Type) : Type with mk (fst : α) (snd : β)
        f.Tc.AddInductive(new InductiveDecl(f.N("Pair"), [], f.Arrow(f.Type0, f.Arrow(f.Type0, f.Type0)), 2, 0,
            [new ConstructorDecl(f.N("Pair.mk"),
                f.Pi("α", f.Type0, f.Pi("β", f.Type0, f.Arrow(a.BVar(1), f.Arrow(a.BVar(1),
                    f.Apps(f.C("Pair"), a.BVar(3), a.BVar(2))))))) ]),
            f.N("Pair.rec"));

        // Unit : Type with unit
        f.Tc.AddInductive(new InductiveDecl(f.N("Unit"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("Unit.unit"), f.C("Unit"))]),
            f.N("Unit.rec"));

        // below (n : MyNat) : Type := MyNat.rec (fun _ => Type) Unit (fun _ ih => Pair MyNat ih) n
        ExprId belowVal = f.Lam(nat, f.Apps(f.C("MyNat.rec", f.Levels.Literal(2)),
            f.Lam(nat, f.Type0),
            f.C("Unit"),
            f.Lam(nat, f.Lam(f.Type0, f.Apps(f.C("Pair"), nat, a.BVar(0)))),
            a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("below"), [], f.Arrow(nat, f.Type0), belowVal);

        // go (n : MyNat) (step : ∀ k, below k -> MyNat) : Pair MyNat (below n)
        //   := MyNat.rec (fun k => Pair MyNat (below k))
        //        (Pair.mk MyNat Unit (step zero unit) unit)
        //        (fun k ih => Pair.mk MyNat (Pair MyNat (below k)) (step (succ k) ih) ih) n
        ExprId stepTy = f.Pi("k", nat, f.Arrow(f.Apps(f.C("below"), a.BVar(0)), nat));
        ExprId goTy = f.Pi("n", nat, f.Arrow(stepTy, f.Apps(f.C("Pair"), nat, f.Apps(f.C("below"), a.BVar(1)))));
        ExprId goMot = f.Lam(nat, f.Apps(f.C("Pair"), nat, f.Apps(f.C("below"), a.BVar(0))));
        ExprId goZero = f.Apps(f.C("Pair.mk"), nat, f.C("Unit"),
            f.Apps(a.BVar(0), f.C("MyNat.zero"), f.C("Unit.unit")),
            f.C("Unit.unit"));
        ExprId goSucc = f.Lam(nat, f.Lam(f.Apps(f.C("Pair"), nat, f.Apps(f.C("below"), a.BVar(0))),
            f.Apps(f.C("Pair.mk"), nat, f.Apps(f.C("Pair"), nat, f.Apps(f.C("below"), a.BVar(1))),
                f.Apps(a.BVar(2), f.Apps(f.C("MyNat.succ"), a.BVar(1)), a.BVar(0)),
                a.BVar(0))));
        ExprId goVal = f.Lam(nat, f.Lam(stepTy, f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)), goMot, goZero, goSucc, a.BVar(1))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("go"), [], goTy, goVal);

        // brec (n : MyNat) (step : ...) : MyNat := (go n step).0
        ExprId brecVal = f.Lam(nat, f.Lam(stepTy, a.Proj(f.N("Pair"), 0, f.Apps(f.C("go"), a.BVar(1), a.BVar(0)))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("brec"), [], f.Arrow(nat, f.Arrow(stepTy, nat)), brecVal);

        // doubleStep : ∀ k, below k -> MyNat := cases k zero (fun m ih => succ (succ ih.0))
        ExprId doubleStep = f.Lam(nat,
            f.Apps(f.C("MyNat.casesOn", f.Levels.Literal(1)),
                f.Lam(nat, f.Arrow(f.Apps(f.C("below"), a.BVar(0)), nat)),
                a.BVar(0),
                f.Lam(f.C("Unit"), f.C("MyNat.zero")),
                f.Lam(nat, f.Lam(f.Apps(f.C("Pair"), nat, f.Apps(f.C("below"), a.BVar(0))),
                    f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.Proj(f.N("Pair"), 0, a.BVar(0))))))));

        // Verify via CheckDeclaration (session path, where !_lastWasDirect exercises TryProjectRecDefinition).
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("EqN"), [], f.Arrow(nat, f.Arrow(nat, f.Prop)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("eqN_refl"), [],
            f.Pi("n", nat, f.Apps(f.C("EqN"), a.BVar(0), a.BVar(0))), null);

        ExprId double5 = f.Apps(f.C("brec"), f.MyNatLit(5), doubleStep);
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("double5_ok"), [],
            f.Apps(f.C("EqN"), double5, f.MyNatLit(10)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(10)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("double5_bad"), [],
                f.Apps(f.C("EqN"), double5, f.MyNatLit(9)),
                f.Apps(f.C("eqN_refl"), f.MyNatLit(9))));

        // Adversarial: a recursor wrapper whose minor DEPENDS on the outer major variable `n`
        // must NOT fold `ih` back to `badGo` (which would pass the smaller field as `n`).
        // badGo (n : MyNat) : Pair MyNat MyNat :=
        //   MyNat.rec (fun _ => Pair MyNat MyNat)
        //     (Pair.mk MyNat MyNat n n)
        //     (fun _ ih => Pair.mk MyNat MyNat ih.0 n) n
        // For n = 2: rec evaluates nil minor with outer n = 2 -> Pair.mk 2 2 -> ih = Pair.mk 2 2 -> fst = 2!
        // Folding ih to badGo 1 would produce fst = 0!
        ExprId pairNN = f.Apps(f.C("Pair"), nat, nat);
        ExprId badGoVal = f.Lam(nat, f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
            f.Lam(nat, pairNN),
            f.Apps(f.C("Pair.mk"), nat, nat, a.BVar(0), a.BVar(0)),
            f.Lam(nat, f.Lam(pairNN, f.Apps(f.C("Pair.mk"), nat, nat, a.Proj(f.N("Pair"), 0, a.BVar(0)), a.BVar(2)))),
            a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("badGo"), [], f.Arrow(nat, pairNN), badGoVal);

        ExprId badFst = a.Proj(f.N("Pair"), 0, f.Apps(f.C("badGo"), f.MyNatLit(2)));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("badGo_ok"), [],
            f.Apps(f.C("EqN"), badFst, f.MyNatLit(2)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(2)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("badGo_wrong_fold"), [],
                f.Apps(f.C("EqN"), badFst, f.MyNatLit(0)),
                f.Apps(f.C("eqN_refl"), f.MyNatLit(0))));
    }

    [Fact]
    public void StaticallyNotProof_handles_max_universes_bvar_returns_and_locals_soundly()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        NameId v = f.N("v");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);

        // 1. Inductive in Sort (max u v): CAN be Prop when u=0, v=0!
        //    Must keep proof irrelevance at (0, 0) and reject distinct values at (1, 0).
        ExprId polyTy = f.Pi("α", a.Sort(lu), f.Pi("β", a.Sort(lv), a.Sort(f.Levels.Max(lu, lv))));
        ExprId polyMkTy = f.Pi("α", a.Sort(lu), f.Pi("β", a.Sort(lv),
            f.Arrow(a.BVar(1), f.Arrow(a.BVar(1), f.Apps(f.C("PolyBox", lu, lv), a.BVar(3), a.BVar(2))))));
        f.Tc.AddInductive(new InductiveDecl(f.N("PolyBox"), [u, v], polyTy, 2, 0,
            [new ConstructorDecl(f.N("PolyBox.mk"), polyMkTy)]), f.N("PolyBox.rec"));

        // 2. Inductive in Sort (max 1 u): NEVER Prop for any u!
        ExprId nonPropTy = f.Pi("α", a.Sort(lu), a.Sort(f.Levels.Max(f.Levels.Literal(1), lu)));
        ExprId nonPropMkTy = f.Pi("α", a.Sort(lu), f.Arrow(a.BVar(0), f.Apps(f.C("TypeBox", lu), a.BVar(1))));
        f.Tc.AddInductive(new InductiveDecl(f.N("TypeBox"), [u], nonPropTy, 1, 0,
            [new ConstructorDecl(f.N("TypeBox.mk"), nonPropMkTy)]), f.N("TypeBox.rec"));

        // 3. Polymorphic BVar-returning identity: id.{u} (α : Sort u) (x : α) : α := x
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("id"), [u],
            f.Pi("α", a.Sort(lu), f.Arrow(a.BVar(0), a.BVar(1))),
            f.Lam(a.Sort(lu), f.Lam(a.BVar(0), a.BVar(0))), ReducibilityKind.Opaque);

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p1"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p2"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("t1"), [], f.C("T"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("t2"), [], f.C("T"), null);

        LevelId l0 = LevelArena.Zero;
        LevelId l1 = f.Levels.Literal(1);

        // PolyBox at (0, 0) inhabits Prop -> proof irrelevance MUST hold.
        Assert.True(f.Tc.IsDefEq(
            f.Apps(f.C("PolyBox.mk", l0, l0), f.C("P"), f.C("P"), f.C("p1"), f.C("p1")),
            f.Apps(f.C("PolyBox.mk", l0, l0), f.C("P"), f.C("P"), f.C("p2"), f.C("p2"))));
        // PolyBox at (1, 0) inhabits Type 0 -> distinct values MUST be rejected.
        Assert.False(f.Tc.IsDefEq(
            f.Apps(f.C("PolyBox.mk", l1, l0), f.C("T"), f.C("P"), f.C("t1"), f.C("p1")),
            f.Apps(f.C("PolyBox.mk", l1, l0), f.C("T"), f.C("P"), f.C("t2"), f.C("p1"))));
        // TypeBox at (0) inhabits Type 0 (max 1 0 = 1) -> distinct proofs inside TypeBox.mk still equal by proof irrelevance of the field,
        // while TypeBox at (1) with distinct data MUST be rejected.
        Assert.True(f.Tc.IsDefEq(
            f.Apps(f.C("TypeBox.mk", l0), f.C("P"), f.C("p1")),
            f.Apps(f.C("TypeBox.mk", l0), f.C("P"), f.C("p2"))));
        Assert.False(f.Tc.IsDefEq(
            f.Apps(f.C("TypeBox.mk", l1), f.C("T"), f.C("t1")),
            f.Apps(f.C("TypeBox.mk", l1), f.C("T"), f.C("t2"))));

        // Polymorphic BVar-returning id: when α = P (Prop), id P p1 == id P p2 MUST hold!
        Assert.True(f.Tc.IsDefEq(
            f.Apps(f.C("id", l0), f.C("P"), f.C("p1")),
            f.Apps(f.C("id", l0), f.C("P"), f.C("p2"))));
        // When α = T (Type 0), id T t1 != id T t2 MUST be rejected!
        Assert.False(f.Tc.IsDefEq(
            f.Apps(f.C("id", l1), f.C("T"), f.C("t1")),
            f.Apps(f.C("id", l1), f.C("T"), f.C("t2"))));

        // Local function returning a Prop variable: f : ∀ (Q : Prop), Q -> f P and g P MUST be DefEq by proof irrelevance!
        ExprId depPropFn = f.Pi("Q", f.Prop, a.BVar(0));
        ExprId goal = f.Pi("f", depPropFn, f.Pi("g", depPropFn,
            f.Arrow(f.Arrow(f.C("P"), f.Prop), f.Arrow(f.Apps(a.BVar(0), f.Apps(a.BVar(2), f.C("P"))),
                f.Apps(a.BVar(1), f.Apps(a.BVar(2), f.C("P")))))));
        ExprId proof = f.Lam(depPropFn, f.Lam(depPropFn,
            f.Lam(f.Arrow(f.C("P"), f.Prop), f.Lam(f.Apps(a.BVar(0), f.Apps(a.BVar(2), f.C("P"))), a.BVar(0)))));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("local_prop_fn_irrel"), [], goal, proof);
    }

    [Fact]
    public void SameBody_respects_universe_substitutions_and_matches_multi_arg_apps()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);

        // polyLam.{u} : Type -> Sort (u+1) := fun _ => Sort u
        // Different universe substitutions MUST NOT be conflated by SameBody or IsDefEqLam.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("polyLam"), [u],
            f.Arrow(f.Type0, a.Sort(f.Levels.Succ(lu))),
            f.Lam(f.Type0, a.Sort(lu)));
        Assert.False(f.Tc.IsDefEq(f.C("polyLam", LevelArena.Zero), f.C("polyLam", f.Levels.Literal(1))));
        Assert.True(f.Tc.IsDefEq(f.C("polyLam", LevelArena.Zero), f.C("polyLam", LevelArena.Zero)));

        // Multi-argument compound App body under different de Bruijn positions (same bound values):
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        ExprId t = f.C("T");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("f1"), [], f.Arrow(t, t), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("f2"), [], f.Arrow(t, t), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("g"), [], f.Arrow(t, f.Arrow(t, t)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], t, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("b"), [], t, null);

        // Left:  (fun y x => g (f1 x) (f2 y)) a
        // Right: (fun z y x => g (f1 x) (f2 y)) b a
        ExprId lhs = f.Apps(f.Lam(t, f.Lam(t, f.Apps(f.C("g"), f.Apps(f.C("f1"), a.BVar(0)), f.Apps(f.C("f2"), a.BVar(1))))), f.C("a"));
        ExprId rhs = f.Apps(f.Lam(t, f.Lam(t, f.Lam(t, f.Apps(f.C("g"), f.Apps(f.C("f1"), a.BVar(0)), f.Apps(f.C("f2"), a.BVar(1)))))), f.C("b"), f.C("a"));
        ExprId bad = f.Apps(f.Lam(t, f.Lam(t, f.Lam(t, f.Apps(f.C("g"), f.Apps(f.C("f1"), a.BVar(0)), f.Apps(f.C("f2"), a.BVar(2)))))), f.C("b"), f.C("a"));

        Assert.True(f.Tc.IsDefEq(lhs, rhs));
        Assert.False(f.Tc.IsDefEq(lhs, bad));
    }

    [Fact]
    public void Lazy_delta_requires_the_exact_unfolded_value_across_paired_and_single_steps()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u), zero = LevelArena.Zero, one = f.Levels.Literal(1);
        ExprId fn = f.Arrow(f.Prop, f.Prop);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("tag"), [u], fn, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        ExprId body = f.Lam(f.Prop, f.Apps(f.C("tag", lu), a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("first"), [u], fn, body);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("second"), [u], fn, body);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("fixed"), [u], fn,
            f.Lam(f.Prop, f.Apps(f.C("tag", lu), f.C("P"))));

        // Open calls force one-sided delta against the rigid head and paired
        // unfolding between wrappers. The same head can still have a different
        // universe or argument, including after a successful comparison.
        ExprId Call(string name, LevelId level) =>
            f.Lam(f.Prop, f.Apps(f.C(name, level), a.BVar(0)));
        ExprId first = Call("first", zero), second = Call("second", zero);
        Assert.True(f.Tc.IsDefEq(first, Call("tag", zero)));
        Assert.True(f.Tc.IsDefEq(Call("tag", zero), second));
        Assert.True(f.Tc.IsDefEq(first, second));
        Assert.False(f.Tc.IsDefEq(first, Call("tag", one)));
        Assert.False(f.Tc.IsDefEq(Call("tag", one), second));
        Assert.False(f.Tc.IsDefEq(first, Call("second", one)));
        Assert.False(f.Tc.IsDefEq(first, Call("fixed", zero)));

        // Without a supplied argument the two delta results are lambdas.
        Assert.True(f.Tc.IsDefEq(f.C("first", zero), f.C("second", zero)));
        Assert.False(f.Tc.IsDefEq(f.C("first", zero), f.C("fixed", zero)));
    }
}
