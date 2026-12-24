// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Adversarial and soundness tests for Round 19 weak-head, recursor, decision-tree,
/// self-recursive CasesCode, BrecProjPlan, CtorDefCode, lambda-field projection
/// chaining, constant-minor laziness, and open-term lazy-delta reductions.
/// </summary>
public sealed class RecursiveCasesAndWhnfTests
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

        public void AddMyNatAndBool()
        {
            ExprId nat = C("MyNat");
            Tc.AddInductive(new InductiveDecl(N("MyNat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("MyNat.zero"), nat),
                new ConstructorDecl(N("MyNat.succ"), Arrow(nat, nat)),
            ]), N("MyNat.rec"));

            ExprId b = C("MyBool");
            Tc.AddInductive(new InductiveDecl(N("MyBool"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("MyBool.false"), b),
                new ConstructorDecl(N("MyBool.true"), b),
            ]), N("MyBool.rec"));

            NameId u = N("u");
            LevelId lu = Levels.Param(u);
            ExprId bMot = Arrow(b, Arena.Sort(lu));
            ExprId bCasesTy = Pi("motive", bMot, Pi("t", b,
                Pi("hf", Apps(Arena.BVar(1), C("MyBool.false")),
                Pi("ht", Apps(Arena.BVar(2), C("MyBool.true")),
                    Apps(Arena.BVar(3), Arena.BVar(2))))));
            ExprId bCasesVal = Lam(bMot, Lam(b,
                Lam(Apps(Arena.BVar(1), C("MyBool.false")),
                Lam(Apps(Arena.BVar(2), C("MyBool.true")),
                    Apps(C("MyBool.rec", lu), Arena.BVar(3), Arena.BVar(1), Arena.BVar(0), Arena.BVar(2))))));
            Tc.AddDeclaration(ConstantKind.Definition, N("MyBool.casesOn"), [u], bCasesTy, bCasesVal, ReducibilityKind.Abbrev);

            Tc.AddDeclaration(ConstantKind.Axiom, N("EqN"), [], Arrow(nat, Arrow(nat, Prop)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("eqN_refl"), [],
                Pi("n", nat, Apps(C("EqN"), Arena.BVar(0), Arena.BVar(0))), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("EqB"), [], Arrow(b, Arrow(b, Prop)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("eqB_refl"), [],
                Pi("x", b, Apps(C("EqB"), Arena.BVar(0), Arena.BVar(0))), null);
        }

        public ExprId MyNatLit(int k)
        {
            ExprId cur = C("MyNat.zero");
            for (int i = 0; i < k; i++) cur = Apps(C("MyNat.succ"), cur);
            return cur;
        }
    }

    [Fact]
    public void Self_recursive_cases_tail_loop_extra_arity_stuck_progress_and_major_dependency()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddMyNatAndBool();
        ExprId nat = f.C("MyNat");
        ExprId b = f.C("MyBool");

        // Tail-recursive accumulator add with ExtraArity = 1:
        // addTail (n : MyNat) : MyNat -> MyNat :=
        //   MyNat.rec (fun _ => MyNat -> MyNat) (fun acc => acc) (fun _ ih acc => ih (succ acc)) n
        ExprId addTailVal = f.Lam(nat,
            f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
                f.Lam(nat, f.Arrow(nat, nat)),
                f.Lam(nat, a.BVar(0)),
                f.Lam(nat, f.Lam(f.Arrow(nat, nat), f.Lam(nat, f.Apps(a.BVar(1), f.Apps(f.C("MyNat.succ"), a.BVar(0)))))),
                a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("addTail"), [], f.Arrow(nat, f.Arrow(nat, nat)), addTailVal);

        // Two-discriminant nested self-recursive equality with ExtraArity = 1:
        // natBeq (x : MyNat) : MyNat -> MyBool :=
        //   MyNat.rec (fun _ => MyNat -> MyBool)
        //     (fun y => MyNat.rec (fun _ => MyBool) true (fun _ _ => false) y)
        //     (fun _ ih y => MyNat.rec (fun _ => MyBool) false (fun y' _ => ih y') y) x
        ExprId beqZ = f.Lam(nat, f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
            f.Lam(nat, b), f.C("MyBool.true"), f.Lam(nat, f.Lam(b, f.C("MyBool.false"))), a.BVar(0)));
        ExprId beqS = f.Lam(nat, f.Lam(f.Arrow(nat, b), f.Lam(nat,
            f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
                f.Lam(nat, b), f.C("MyBool.false"),
                f.Lam(nat, f.Lam(b, f.Apps(a.BVar(3), a.BVar(1)))),
                a.BVar(0)))));
        ExprId beqVal = f.Lam(nat, f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
            f.Lam(nat, f.Arrow(nat, b)), beqZ, beqS, a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("natBeq"), [], f.Arrow(nat, f.Arrow(nat, b)), beqVal);

        // Closed evaluations through CheckDeclaration and IsDefEq.
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("addTail_7_5"), [],
            f.Apps(f.C("EqN"), f.Apps(f.C("addTail"), f.MyNatLit(7), f.MyNatLit(5)), f.MyNatLit(12)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(12)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("addTail_7_5_bad"), [],
                f.Apps(f.C("EqN"), f.Apps(f.C("addTail"), f.MyNatLit(7), f.MyNatLit(5)), f.MyNatLit(11)),
                f.Apps(f.C("eqN_refl"), f.MyNatLit(11))));

        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("natBeq"), f.MyNatLit(6), f.MyNatLit(6)), f.C("MyBool.true")));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("natBeq"), f.MyNatLit(6), f.MyNatLit(6)), f.C("MyBool.false")));
        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("natBeq"), f.MyNatLit(6), f.MyNatLit(5)), f.C("MyBool.false")));
        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("natBeq"), f.MyNatLit(5), f.MyNatLit(6)), f.C("MyBool.false")));

        // Stuck-after-progress: addTail (succ (succ x)) 3 == addTail x 5, != addTail x 4.
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("addTail_stuck_progress"), [],
            f.Pi("x", nat, f.Apps(f.C("EqN"),
                f.Apps(f.C("addTail"), f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.BVar(0))), f.MyNatLit(3)),
                f.Apps(f.C("addTail"), a.BVar(0), f.MyNatLit(5)))),
            f.Lam(nat, f.Apps(f.C("eqN_refl"), f.Apps(f.C("addTail"), a.BVar(0), f.MyNatLit(5)))));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("addTail_stuck_progress_bad"), [],
                f.Pi("x", nat, f.Apps(f.C("EqN"),
                    f.Apps(f.C("addTail"), f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.BVar(0))), f.MyNatLit(3)),
                    f.Apps(f.C("addTail"), a.BVar(0), f.MyNatLit(4)))),
                f.Lam(nat, f.Apps(f.C("eqN_refl"), f.Apps(f.C("addTail"), a.BVar(0), f.MyNatLit(4))))));

        // Adversarial major-dependency: minor references outer major `n`.
        // Folding `ih` back to `badSelfRec` would pass smaller `k` and return 0 instead of 3!
        ExprId badSelfVal = f.Lam(nat,
            f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
                f.Lam(nat, nat),
                a.BVar(0),
                f.Lam(nat, f.Lam(nat, a.BVar(0))),
                a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("badSelfRec"), [], f.Arrow(nat, nat), badSelfVal);
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("badSelfRec_3_ok"), [],
            f.Apps(f.C("EqN"), f.Apps(f.C("badSelfRec"), f.MyNatLit(3)), f.MyNatLit(3)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(3)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("badSelfRec_3_bad"), [],
                f.Apps(f.C("EqN"), f.Apps(f.C("badSelfRec"), f.MyNatLit(3)), f.MyNatLit(0)),
                f.Apps(f.C("eqN_refl"), f.MyNatLit(0))));

        // Non-tail ih: dbl n := MyNat.rec (fun _ => MyNat) zero (fun _ ih => succ (succ ih)) n.
        // Works cleanly in both DirectWhnf and CheckDeclaration.
        ExprId dblVal = f.Lam(nat,
            f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
                f.Lam(nat, nat),
                f.C("MyNat.zero"),
                f.Lam(nat, f.Lam(nat, f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.BVar(0))))),
                a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("dbl"), [], f.Arrow(nat, nat), dblVal);
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("dbl_4_ok"), [],
            f.Apps(f.C("EqN"), f.Apps(f.C("dbl"), f.MyNatLit(4)), f.MyNatLit(8)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(8)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Whnf(f.Apps(f.C("dbl"), f.MyNatLit(4))), f.MyNatLit(8)));
        Assert.False(f.Tc.IsDefEq(f.Tc.Whnf(f.Apps(f.C("dbl"), f.MyNatLit(4))), f.MyNatLit(7)));
    }

    [Fact]
    public void Expression_major_dite_ite_multi_wrapper_inlining_and_unfold_into_cases()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddMyNatAndBool();
        ExprId nat = f.C("MyNat");
        ExprId b = f.C("MyBool");

        // Witness : MyBool -> Prop with mk (b : MyBool) : Witness b (an open proof arg forwarded by dite).
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Witness"), [], f.Arrow(b, f.Prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("mkWitness"), [],
            f.Pi("x", b, f.Apps(f.C("Witness"), a.BVar(0))), null);

        // isZero (n : MyNat) : MyBool := MyNat.rec (fun _ => MyBool) true (fun _ _ => false) n
        ExprId isZeroVal = f.Lam(nat,
            f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
                f.Lam(nat, b), f.C("MyBool.true"), f.Lam(nat, f.Lam(b, f.C("MyBool.false"))), a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("isZero"), [], f.Arrow(nat, b), isZeroVal);

        // myDite (α : Type) (n : MyNat) (t : Witness true -> α) (e : Witness false -> α) : α :=
        //   MyBool.casesOn (fun c => Witness c -> α) (isZero n) e t (mkWitness (isZero n))
        ExprId diteTy = f.Pi("α", f.Type0, f.Pi("n", nat,
            f.Arrow(f.Arrow(f.Apps(f.C("Witness"), f.C("MyBool.true")), a.BVar(2)),
            f.Arrow(f.Arrow(f.Apps(f.C("Witness"), f.C("MyBool.false")), a.BVar(3)), a.BVar(3)))));
        ExprId diteVal = f.Lam(f.Type0, f.Lam(nat,
            f.Lam(f.Arrow(f.Apps(f.C("Witness"), f.C("MyBool.true")), a.BVar(2)),
            f.Lam(f.Arrow(f.Apps(f.C("Witness"), f.C("MyBool.false")), a.BVar(3)),
                f.Apps(f.C("MyBool.casesOn", f.Levels.Literal(1)),
                    f.Lam(b, f.Arrow(f.Apps(f.C("Witness"), a.BVar(0)), a.BVar(5))),
                    f.Apps(f.C("isZero"), a.BVar(2)),
                    a.BVar(0),
                    a.BVar(1),
                    f.Apps(f.C("mkWitness"), f.Apps(f.C("isZero"), a.BVar(2))))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("myDite"), [], diteTy, diteVal);

        // myIte (α : Type) (n : MyNat) (t e : α) : α := myDite α n (fun _ => t) (fun _ => e)
        ExprId iteTy = f.Pi("α", f.Type0, f.Arrow(nat, f.Arrow(a.BVar(1), f.Arrow(a.BVar(2), a.BVar(3)))));
        ExprId iteVal = f.Lam(f.Type0, f.Lam(nat, f.Lam(a.BVar(1), f.Lam(a.BVar(2),
            f.Apps(f.C("myDite"), a.BVar(3), a.BVar(2),
                f.Lam(f.Apps(f.C("Witness"), f.C("MyBool.true")), a.BVar(2)),
                f.Lam(f.Apps(f.C("Witness"), f.C("MyBool.false")), a.BVar(1)))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("myIte"), [], iteTy, iteVal);

        // Wrapper calling myIte (exercises TryUnfoldIntoCases -> CasesCode with expression major).
        ExprId chooseVal = f.Lam(nat, f.Lam(nat, f.Lam(nat,
            f.Apps(f.C("myIte"), nat, a.BVar(2), a.BVar(1), a.BVar(0)))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("choose"), [],
            f.Arrow(nat, f.Arrow(nat, f.Arrow(nat, nat))), chooseVal);

        // Verify both branches of myIte, myDite (preserving proof arg), and choose.
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("choose_zero"), [],
            f.Apps(f.C("EqN"), f.Apps(f.C("choose"), f.MyNatLit(0), f.MyNatLit(3), f.MyNatLit(7)), f.MyNatLit(3)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(3)));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("choose_succ"), [],
            f.Apps(f.C("EqN"), f.Apps(f.C("choose"), f.MyNatLit(2), f.MyNatLit(3), f.MyNatLit(7)), f.MyNatLit(7)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(7)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("choose_wrong"), [],
                f.Apps(f.C("EqN"), f.Apps(f.C("choose"), f.MyNatLit(2), f.MyNatLit(3), f.MyNatLit(7)), f.MyNatLit(3)),
                f.Apps(f.C("eqN_refl"), f.MyNatLit(3))));

        // Direct myDite check where the branch consumes the open proof argument.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("useWT"), [], f.Arrow(f.Apps(f.C("Witness"), f.C("MyBool.true")), nat), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("useWF"), [], f.Arrow(f.Apps(f.C("Witness"), f.C("MyBool.false")), nat), null);
        ExprId diteTrue = f.Apps(f.C("myDite"), nat, f.MyNatLit(0), f.C("useWT"), f.C("useWF"));
        ExprId diteFalse = f.Apps(f.C("myDite"), nat, f.MyNatLit(1), f.C("useWT"), f.C("useWF"));
        Assert.True(f.Tc.IsDefEq(diteTrue, f.Apps(f.C("useWT"), f.Apps(f.C("mkWitness"), f.C("MyBool.true")))));
        Assert.True(f.Tc.IsDefEq(diteFalse, f.Apps(f.C("useWF"), f.Apps(f.C("mkWitness"), f.C("MyBool.false")))));
        Assert.False(f.Tc.IsDefEq(diteTrue, f.Apps(f.C("useWF"), f.Apps(f.C("mkWitness"), f.C("MyBool.false")))));
    }

    [Fact]
    public void Constant_minor_laziness_is_preserved_for_pass_through_and_syntactic_minors()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;

        // MyAnd (a b : Prop) : Prop with intro (left : a) (right : b) -> ConstantMinorArity = 2.
        ExprId myAndTy = f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop));
        ExprId introTy = f.Pi("a", f.Prop, f.Pi("b", f.Prop,
            f.Arrow(a.BVar(1), f.Arrow(a.BVar(1), f.Apps(f.C("MyAnd"), a.BVar(3), a.BVar(2))))));
        f.Tc.AddInductive(new InductiveDecl(f.N("MyAnd"), [], myAndTy, 2, 0,
            [new ConstructorDecl(f.N("MyAnd.intro"), introTy)]), f.N("MyAnd.rec"));

        // MyAnd.casesOn (a b : Prop) (motive : MyAnd a b -> Prop) (t : MyAnd a b) (h : ∀ l r, motive (intro l r))
        ExprId andAB = f.Apps(f.C("MyAnd"), a.BVar(1), a.BVar(0));
        ExprId motTy = f.Arrow(andAB, f.Prop);
        ExprId casesTy = f.Pi("a", f.Prop, f.Pi("b", f.Prop, f.Pi("motive", motTy,
            f.Pi("t", f.Apps(f.C("MyAnd"), a.BVar(2), a.BVar(1)),
            f.Pi("h", f.Pi("l", a.BVar(3), f.Pi("r", a.BVar(3),
                f.Apps(a.BVar(3), f.Apps(f.C("MyAnd.intro"), a.BVar(5), a.BVar(4), a.BVar(1), a.BVar(0))))),
                f.Apps(a.BVar(2), a.BVar(1)))))));
        ExprId casesVal = f.Lam(f.Prop, f.Lam(f.Prop, f.Lam(motTy,
            f.Lam(f.Apps(f.C("MyAnd"), a.BVar(2), a.BVar(1)),
            f.Lam(f.Pi("l", a.BVar(3), f.Pi("r", a.BVar(3),
                f.Apps(a.BVar(3), f.Apps(f.C("MyAnd.intro"), a.BVar(5), a.BVar(4), a.BVar(1), a.BVar(0))))),
                f.Apps(f.C("MyAnd.rec", LevelArena.Zero), a.BVar(4), a.BVar(3), a.BVar(2), a.BVar(0), a.BVar(1)))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("MyAnd.casesOn"), [], casesTy, casesVal, ReducibilityKind.Abbrev);

        // Wrapper passing a syntactic constant minor (ConstMinorBail) and a non-constant minor (ConstMinorNone).
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("B"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a0"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("b0"), [], f.C("B"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p0"), [], f.C("P"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hStuck"), [], f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")), null);

        ExprId constWrapVal = f.Lam(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")),
            f.Apps(f.C("MyAnd.casesOn"), f.C("A"), f.C("B"),
                f.Lam(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")), f.C("P")),
                a.BVar(0),
                f.Lam(f.C("A"), f.Lam(f.C("B"), f.C("p0")))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("constWrap"), [],
            f.Arrow(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")), f.C("P")), constWrapVal);

        // Pass-through constant minor on a stuck major reduces to p0 without forcing hStuck, but
        // Lean 4.36 leaves the proof whole and the term stays as it is (StructureMajorTests).
        ExprId passThrough = f.Apps(f.C("MyAnd.casesOn"), f.C("A"), f.C("B"),
            f.Lam(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")), f.C("P")),
            f.C("hStuck"),
            f.Lam(f.C("A"), f.Lam(f.C("B"), f.C("p0"))));
        bool reduces = LeanProfile.Version != "4.36.0";
        Assert.Equal(reduces, f.C("p0") == f.Tc.Whnf(passThrough));
        Assert.Equal(reduces, f.C("p0") == f.Tc.Whnf(f.Apps(f.C("constWrap"), f.C("hStuck"))));
        ExprId intro = f.Apps(f.C("MyAnd.intro"), f.C("A"), f.C("B"), f.C("a0"), f.C("b0"));
        Assert.Equal(f.C("p0"), f.Tc.Whnf(f.Apps(f.C("constWrap"), intro)));

        // Non-constant minor (MyAnd.left) reduces on intro and stays stuck on hStuck.
        ExprId leftVal = f.Lam(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")),
            f.Apps(f.C("MyAnd.casesOn"), f.C("A"), f.C("B"),
                f.Lam(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")), f.C("A")),
                a.BVar(0),
                f.Lam(f.C("A"), f.Lam(f.C("B"), a.BVar(1)))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("myLeft"), [],
            f.Arrow(f.Apps(f.C("MyAnd"), f.C("A"), f.C("B")), f.C("A")), leftVal);
        Assert.Equal(f.C("a0"), f.Tc.Whnf(f.Apps(f.C("myLeft"), f.Apps(f.C("MyAnd.intro"), f.C("A"), f.C("B"), f.C("a0"), f.C("b0")))));
        Assert.NotEqual(f.C("a0"), f.Tc.Whnf(f.Apps(f.C("myLeft"), f.C("hStuck"))));
    }

    [Fact]
    public void Lambda_field_projection_chaining_repeated_calls_and_cache_collision()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [], f.Type0, null);
        ExprId t = f.C("T");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op1"), [], f.Arrow(t, f.Arrow(t, t)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("op2"), [], f.Arrow(t, f.Arrow(t, t)), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a1"), [], t, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a2"), [], t, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a3"), [], t, null);

        ExprId binOp = f.Arrow(a.BVar(0), f.Arrow(a.BVar(1), a.BVar(2)));
        f.Tc.AddInductive(new InductiveDecl(f.N("MyAdd"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
            [new ConstructorDecl(f.N("MyAdd.mk"), f.Pi("α", f.Type0, f.Arrow(binOp, f.Apps(f.C("MyAdd"), a.BVar(1))))) ]),
            f.N("MyAdd.rec"));
        f.Tc.AddInductive(new InductiveDecl(f.N("MyHAdd"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
            [new ConstructorDecl(f.N("MyHAdd.mk"), f.Pi("α", f.Type0, f.Arrow(binOp, f.Apps(f.C("MyHAdd"), a.BVar(1))))) ]),
            f.N("MyHAdd.rec"));

        // MyAdd.add (α : Type) (s : MyAdd α) : α -> α -> α := s.0
        ExprId addProjVal = f.Lam(f.Type0, f.Lam(f.Apps(f.C("MyAdd"), a.BVar(0)), a.Proj(f.N("MyAdd"), 0, a.BVar(0))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("MyAdd.add"), [],
            f.Pi("α", f.Type0, f.Arrow(f.Apps(f.C("MyAdd"), a.BVar(0)), f.Arrow(a.BVar(1), f.Arrow(a.BVar(2), a.BVar(3))))),
            addProjVal, ReducibilityKind.Abbrev);

        // MyHAdd.hAdd (α : Type) (s : MyHAdd α) : α -> α -> α := s.0
        ExprId haddProjVal = f.Lam(f.Type0, f.Lam(f.Apps(f.C("MyHAdd"), a.BVar(0)), a.Proj(f.N("MyHAdd"), 0, a.BVar(0))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("MyHAdd.hAdd"), [],
            f.Pi("α", f.Type0, f.Arrow(f.Apps(f.C("MyHAdd"), a.BVar(0)), f.Arrow(a.BVar(1), f.Arrow(a.BVar(2), a.BVar(3))))),
            haddProjVal, ReducibilityKind.Abbrev);

        // 0-arg Const instance: instAddT := MyAdd.mk T op1
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("instAddT"), [], f.Apps(f.C("MyAdd"), t),
            f.Apps(f.C("MyAdd.mk"), t, f.C("op1")));

        // Lambda-field instance (just like Lean's instHAdd):
        // instHAdd (α : Type) (i : MyAdd α) := MyHAdd.mk α (fun x y => MyAdd.add α i x y)
        ExprId instHAddVal = f.Lam(f.Type0, f.Lam(f.Apps(f.C("MyAdd"), a.BVar(0)),
            f.Apps(f.C("MyHAdd.mk"), a.BVar(1),
                f.Lam(a.BVar(1), f.Lam(a.BVar(2),
                    f.Apps(f.C("MyAdd.add"), a.BVar(3), a.BVar(2), a.BVar(1), a.BVar(0)))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("instHAdd"), [],
            f.Pi("α", f.Type0, f.Arrow(f.Apps(f.C("MyAdd"), a.BVar(0)), f.Apps(f.C("MyHAdd"), a.BVar(1)))),
            instHAddVal);

        // Repeated calls sharing the SAME instHAdd/instAddT nodes (exercises smart ProjectedBit + TryProjectPeeledApp).
        ExprId inst = f.Apps(f.C("instHAdd"), t, f.C("instAddT"));
        ExprId c1 = f.Apps(f.C("MyHAdd.hAdd"), t, inst, f.C("a1"), f.C("a2"));
        ExprId c2 = f.Apps(f.C("MyHAdd.hAdd"), t, inst, f.C("a2"), f.C("a3"));
        ExprId c3 = f.Apps(f.C("MyHAdd.hAdd"), t, inst, f.C("a3"), f.C("a1"));
        Assert.True(f.Tc.IsDefEq(c1, f.Apps(f.C("op1"), f.C("a1"), f.C("a2"))));
        Assert.True(f.Tc.IsDefEq(c2, f.Apps(f.C("op1"), f.C("a2"), f.C("a3"))));
        Assert.True(f.Tc.IsDefEq(c3, f.Apps(f.C("op1"), f.C("a3"), f.C("a1"))));
        Assert.False(f.Tc.IsDefEq(c2, f.Apps(f.C("op1"), f.C("a3"), f.C("a2"))));
        Assert.False(f.Tc.IsDefEq(c2, f.Apps(f.C("op2"), f.C("a2"), f.C("a3"))));

        // Force a _projections slot collision with addProjVal while TryProjectPeeledApp reduces the inner target.
        ExprId addT = f.Apps(f.C("MyAdd"), t);
        for (uint fresh = 200; ((uint)a.Count & 4095) != (addProjVal.Value & 4095); fresh++)
            a.BVar(fresh);
        ExprId collideId = f.Lam(addT, a.BVar(0));
        Assert.Equal(addProjVal.Value & 4095, collideId.Value & 4095);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("collideAdd"), [], f.Arrow(addT, addT), collideId);

        ExprId collidingCall = f.Apps(f.C("MyHAdd.hAdd"), t,
            f.Apps(f.C("instHAdd"), t, f.Apps(f.C("collideAdd"), f.C("instAddT"))),
            f.C("a1"), f.C("a3"));
        ExprId reduced = f.Tc.Whnf(collidingCall);
        Assert.True(f.Tc.IsDefEq(reduced, f.Apps(f.C("op1"), f.C("a1"), f.C("a3"))));
        Assert.False(f.Tc.IsDefEq(reduced, f.Apps(f.C("op1"), f.C("a3"), f.C("a1"))));

        // Polymorphic open-instance projection must exit cleanly without crashing or misreducing.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("EqT"), [], f.Pi("α", f.Type0, f.Arrow(a.BVar(0), f.Arrow(a.BVar(1), f.Prop))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("eqT_refl"), [],
            f.Pi("α", f.Type0, f.Pi("x", a.BVar(0), f.Apps(f.C("EqT"), a.BVar(1), a.BVar(0), a.BVar(0)))), null);
        ExprId openGoal = f.Pi("α", f.Type0, f.Pi("i", f.Apps(f.C("MyAdd"), a.BVar(0)),
            f.Pi("x", a.BVar(1), f.Pi("y", a.BVar(2),
                f.Apps(f.C("EqT"), a.BVar(3),
                    f.Apps(f.C("MyHAdd.hAdd"), a.BVar(3), f.Apps(f.C("instHAdd"), a.BVar(3), a.BVar(2)), a.BVar(1), a.BVar(0)),
                    f.Apps(f.C("MyAdd.add"), a.BVar(3), a.BVar(2), a.BVar(1), a.BVar(0)))))));
        ExprId openProof = f.Lam(f.Type0, f.Lam(f.Apps(f.C("MyAdd"), a.BVar(0)),
            f.Lam(a.BVar(1), f.Lam(a.BVar(2),
                f.Apps(f.C("eqT_refl"), a.BVar(3),
                    f.Apps(f.C("MyAdd.add"), a.BVar(3), a.BVar(2), a.BVar(1), a.BVar(0)))))));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("open_hadd_eq_add"), [], openGoal, openProof);
    }

    [Fact]
    public void Open_delta_vs_irreducible_whnf_and_stuck_recursor_in_lazy_delta()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddMyNatAndBool();
        ExprId nat = f.C("MyNat");

        // Regular wrapper over Abbrev wrapper over MyNat.rec:
        // bump (n : MyNat) : MyNat := MyNat.succ n
        // step1 (n : MyNat) : MyNat := bump n  (Abbrev)
        // step2 (n : MyNat) : MyNat := MyNat.rec (fun _ => MyNat) (step1 zero) (fun k _ => step1 (succ k)) n (Regular)
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bump"), [], f.Arrow(nat, nat),
            f.Lam(nat, f.Apps(f.C("MyNat.succ"), a.BVar(0))), ReducibilityKind.Regular);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("step1"), [], f.Arrow(nat, nat),
            f.Lam(nat, f.Apps(f.C("bump"), a.BVar(0))), ReducibilityKind.Abbrev);
        ExprId step2Val = f.Lam(nat, f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
            f.Lam(nat, nat),
            f.Apps(f.C("step1"), f.C("MyNat.zero")),
            f.Lam(nat, f.Lam(nat, f.Apps(f.C("step1"), f.Apps(f.C("MyNat.succ"), a.BVar(1))))),
            a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("step2"), [], f.Arrow(nat, nat), step2Val, ReducibilityKind.Regular);

        // Open term `step2 (succ x)` compared against irreducible WHNF `succ (succ x)`!
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("open_vs_ctor_ok"), [],
            f.Pi("x", nat, f.Apps(f.C("EqN"),
                f.Apps(f.C("step2"), f.Apps(f.C("MyNat.succ"), a.BVar(0))),
                f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.BVar(0))))),
            f.Lam(nat, f.Apps(f.C("eqN_refl"), f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.BVar(0))))));

        // Open term `step2 x` compared against stuck recursor `MyNat.rec ... x` (equal!).
        ExprId stuckRec = f.Apps(f.C("MyNat.rec", f.Levels.Literal(1)),
            f.Lam(nat, nat),
            f.Apps(f.C("MyNat.succ"), f.C("MyNat.zero")),
            f.Lam(nat, f.Lam(nat, f.Apps(f.C("MyNat.succ"), f.Apps(f.C("MyNat.succ"), a.BVar(1))))),
            a.BVar(0));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("open_vs_stuck_rec_ok"), [],
            f.Pi("x", nat, f.Apps(f.C("EqN"), f.Apps(f.C("step2"), a.BVar(0)), stuckRec)),
            f.Lam(nat, f.Apps(f.C("eqN_refl"), stuckRec)));

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("open_vs_ctor_bad"), [],
                f.Pi("x", nat, f.Apps(f.C("EqN"),
                    f.Apps(f.C("step2"), f.Apps(f.C("MyNat.succ"), a.BVar(0))),
                    f.Apps(f.C("MyNat.succ"), a.BVar(0)))),
                f.Lam(nat, f.Apps(f.C("eqN_refl"), f.Apps(f.C("MyNat.succ"), a.BVar(0))))));
    }

    [Fact]
    public void Direct_brecOn_universe_polymorphism_wrapper_and_stuck_open_major()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddMyNatAndBool();
        ExprId nat = f.C("MyNat");

        NameId u = f.N("u");
        NameId v = f.N("v");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);
        LevelId lmax = f.Levels.Max(lu, lv);
        LevelId lmax1 = f.Levels.Max(f.Levels.Literal(1), lu);

        // PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max 1 u v)
        LevelId ppSort = f.Levels.Max(f.Levels.Literal(1), lmax);
        f.Tc.AddInductive(new InductiveDecl(f.N("MyPProd"), [u, v],
            f.Pi("α", a.Sort(lu), f.Pi("β", a.Sort(lv), a.Sort(ppSort))), 2, 0,
            [new ConstructorDecl(f.N("MyPProd.mk"),
                f.Pi("α", a.Sort(lu), f.Pi("β", a.Sort(lv),
                    f.Arrow(a.BVar(1), f.Arrow(a.BVar(1), f.Apps(f.C("MyPProd", lu, lv), a.BVar(3), a.BVar(2))))))) ]),
            f.N("MyPProd.rec"));

        // PUnit.{u} : Sort u with unit
        f.Tc.AddInductive(new InductiveDecl(f.N("MyPUnit"), [u], a.Sort(lmax1), 0, 0,
            [new ConstructorDecl(f.N("MyPUnit.unit"), f.C("MyPUnit", lu))]),
            f.N("MyPUnit.rec"));

        // polyBelow.{u} (motive : MyNat -> Sort u) (n : MyNat) : Sort (max 1 u)
        ExprId motTy = f.Arrow(nat, a.Sort(lu));
        ExprId belowVal = f.Lam(motTy, f.Lam(nat,
            f.Apps(f.C("MyNat.rec", f.Levels.Succ(lmax1)),
                f.Lam(nat, a.Sort(lmax1)),
                f.C("MyPUnit", lu),
                f.Lam(nat, f.Lam(a.Sort(lmax1),
                    f.Apps(f.C("MyPProd", lu, lmax1), f.Apps(a.BVar(3), a.BVar(1)), a.BVar(0)))),
                a.BVar(0))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("polyBelow"), [u],
            f.Arrow(motTy, f.Arrow(nat, a.Sort(lmax1))), belowVal, ReducibilityKind.Abbrev);

        // polyGo.{u} (motive : MyNat -> Sort u) (n : MyNat) (F : ∀ k, polyBelow motive k -> motive k) :
        //   MyPProd.{u, max 1 u} (motive n) (polyBelow motive n)
        ExprId stepTy = f.Pi("k", nat, f.Arrow(f.Apps(f.C("polyBelow", lu), a.BVar(2), a.BVar(0)), f.Apps(a.BVar(3), a.BVar(1))));
        ExprId goMot = f.Lam(nat, f.Apps(f.C("MyPProd", lu, lmax1),
            f.Apps(a.BVar(3), a.BVar(0)),
            f.Apps(f.C("polyBelow", lu), a.BVar(3), a.BVar(0))));
        ExprId goZ = f.Apps(f.C("MyPProd.mk", lu, lmax1),
            f.Apps(a.BVar(2), f.C("MyNat.zero")),
            f.C("MyPUnit", lu),
            f.Apps(a.BVar(0), f.C("MyNat.zero"), f.C("MyPUnit.unit", lu)),
            f.C("MyPUnit.unit", lu));
        ExprId goS = f.Lam(nat, f.Lam(
            f.Apps(f.C("MyPProd", lu, lmax1),
                f.Apps(a.BVar(3), a.BVar(0)),
                f.Apps(f.C("polyBelow", lu), a.BVar(3), a.BVar(0))),
            f.Apps(f.C("MyPProd.mk", lu, lmax1),
                f.Apps(a.BVar(4), f.Apps(f.C("MyNat.succ"), a.BVar(1))),
                f.Apps(f.C("MyPProd", lu, lmax1),
                    f.Apps(a.BVar(4), a.BVar(1)),
                    f.Apps(f.C("polyBelow", lu), a.BVar(4), a.BVar(1))),
                f.Apps(a.BVar(2), f.Apps(f.C("MyNat.succ"), a.BVar(1)), a.BVar(0)),
                a.BVar(0))));
        ExprId goTy = f.Pi("motive", motTy, f.Pi("n", nat, f.Arrow(stepTy,
            f.Apps(f.C("MyPProd", lu, lmax1),
                f.Apps(a.BVar(2), a.BVar(1)),
                f.Apps(f.C("polyBelow", lu), a.BVar(2), a.BVar(1))))));
        ExprId goVal = f.Lam(motTy, f.Lam(nat, f.Lam(stepTy,
            f.Apps(f.C("MyNat.rec", f.Levels.Max(f.Levels.Literal(1), f.Levels.Max(lu, lmax1))), goMot, goZ, goS, a.BVar(1)))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("polyGo"), [u], goTy, goVal, ReducibilityKind.Abbrev);

        // polyBrec.{u} (motive : MyNat -> Sort u) (n : MyNat) (F : ...) : motive n := (polyGo.{u} motive n F).0
        ExprId brecTy = f.Pi("motive", motTy, f.Pi("n", nat, f.Arrow(stepTy, f.Apps(a.BVar(2), a.BVar(1)))));
        ExprId brecVal = f.Lam(motTy, f.Lam(nat, f.Lam(stepTy,
            a.Proj(f.N("MyPProd"), 0, f.Apps(f.C("polyGo", lu), a.BVar(2), a.BVar(1), a.BVar(0))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("polyBrec"), [u], brecTy, brecVal, ReducibilityKind.Abbrev);

        // Wrapper calling polyBrec at Level 1 (Type 0) and Level 2 (Type 1) to test universe polymorphism.
        LevelId l1 = f.Levels.Literal(1);
        LevelId l2 = f.Levels.Literal(2);
        ExprId idStepNat = f.Lam(nat,
            f.Apps(f.C("MyNat.rec", l1),
                f.Lam(nat, f.Arrow(f.Apps(f.C("polyBelow", l1), f.Lam(nat, nat), a.BVar(0)), nat)),
                f.Lam(f.C("MyPUnit", l1), f.C("MyNat.zero")),
                f.Lam(nat, f.Lam(f.Arrow(f.Apps(f.C("polyBelow", l1), f.Lam(nat, nat), a.BVar(0)), nat),
                    f.Lam(f.Apps(f.C("MyPProd", l1, l1), nat, f.Apps(f.C("polyBelow", l1), f.Lam(nat, nat), a.BVar(1))),
                        f.Apps(f.C("MyNat.succ"), a.Proj(f.N("MyPProd"), 0, a.BVar(0)))))),
                a.BVar(0)));
        ExprId wrapNatVal = f.Lam(nat, f.Apps(f.C("polyBrec", l1), f.Lam(nat, nat), a.BVar(0), idStepNat));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wrapNat"), [], f.Arrow(nat, nat), wrapNatVal);

        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("wrapNat_4_ok"), [],
            f.Apps(f.C("EqN"), f.Apps(f.C("wrapNat"), f.MyNatLit(4)), f.MyNatLit(4)),
            f.Apps(f.C("eqN_refl"), f.MyNatLit(4)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("wrapNat_4_bad"), [],
                f.Apps(f.C("EqN"), f.Apps(f.C("wrapNat"), f.MyNatLit(4)), f.MyNatLit(3)),
                f.Apps(f.C("eqN_refl"), f.MyNatLit(3))));

        // Level 2 instantiation (motive : MyNat -> Type 1) in the same session!
        ExprId typeStep = f.Lam(nat, f.Lam(f.Apps(f.C("polyBelow", l2), f.Lam(nat, f.Type0), a.BVar(0)), nat));
        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("polyBrec", l2), f.Lam(nat, f.Type0), f.MyNatLit(2), typeStep), nat));

        // Stuck open major: wrapNat (succ x) == succ (wrapNat x) (exercises StuckMajor guard + BrecPlan).
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("wrapNat_stuck_succ"), [],
            f.Pi("x", nat, f.Apps(f.C("EqN"),
                f.Apps(f.C("wrapNat"), f.Apps(f.C("MyNat.succ"), a.BVar(0))),
                f.Apps(f.C("MyNat.succ"), f.Apps(f.C("wrapNat"), a.BVar(0))))),
            f.Lam(nat, f.Apps(f.C("eqN_refl"), f.Apps(f.C("MyNat.succ"), f.Apps(f.C("wrapNat"), a.BVar(0))))));
    }
}
