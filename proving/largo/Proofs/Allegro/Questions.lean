-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Reachable
import AssemblyTables
open Dotnet
open Compiled.Diesis.Largo (TreeTable Runner)

/-!
What the interpreter answers when the rules ask it about its values, and what its program says of a name and of a declaration whose questions are answered.
-/

namespace Machine
open Loop (Is Marks Fixed Tables Listed run_gives take_ok)
open ConLeche (Env Declaration ConstantInfo Name Level NatOpPinSet PureRun)
abbrev Mach := Compiled.Diesis.Largo.Machine
variable {m : Mach}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- In this table the number stands for this value. -/
def At (t : TreeTable) (i : BitVec 32) (v : Val) : Prop := Is t v i
theorem At.same {t : TreeTable} {i : BitVec 32} {v w : Val} (a : At t i v) (b : At t i w) : v = w := Loop.At.same a b

/-- The interpreter is in order: it runs con-leche's check. -/
def Good (m : Mach) : Prop := ∃ C K P, (fun i => P[i]?) = program ∧ Loop.Right C K P m
/-- Values, pins and the environment stay. -/
structure Grows (m k : Mach) : Prop where
  values : Loop.Grows m._runner._trees k._runner._trees
  pins : k._pins = m._pins
  environment : k._environment = m._environment
theorem Grows.refl (m : Mach) : Grows m m := ⟨.refl _, rfl, rfl⟩
theorem Grows.trans {k l : Mach} (h : Grows m k) (g : Grows k l) : Grows m l := ⟨h.values.trans g.values, g.pins.trans h.pins, g.environment.trans h.environment⟩
theorem At.grow {t u : TreeTable} (h : Loop.Grows t u) {i : BitVec 32} {v : Val} (a : At t i v) : At u i v := h.is a

theorem Good.trees (good : Good m) : Loop.Good m._runner._trees := by obtain ⟨_, _, _, _, r⟩ := good; exact r.tables.trees
abbrev Keeps {α : Type} (m : Mach) (x : Outcome (α × Mach)) : Prop := x.ifReturns fun r => Good r.2 ∧ Grows m r.2
theorem keeps_of {C : Nat → Option Nat} {K : List Val} {P : List Code} (hP : (fun i => P[i]?) = program) {k : Mach} (h : Loop.Keeps C K P m k) : Good k ∧ Grows m k := ⟨⟨C, K, P, hP, h.right⟩, h.grows, h.pins, h.environment⟩

/-! ### Values that are trees -/

/-- Its values are trees and no numbers. -/
class IsTree (α : Type) [Enc α] : Prop where
  tree : ∀ a : α, ∃ t vs, enc a = .con t vs
macro "trees" : tactic => `(tactic| (refine ⟨fun a => ?_⟩; cases a <;> exact ⟨_, _, rfl⟩))
instance : IsTree Name := by trees
instance : IsTree Level := by trees
instance : IsTree ConLeche.Expr := by trees
instance : IsTree ConLeche.Literal := by trees
instance : IsTree ConstantInfo := by trees
instance : IsTree ConLeche.ConstantVal := by trees
instance : IsTree ConLeche.RecRule := by trees
instance : IsTree ConLeche.RecRuleFire := by trees
instance : IsTree ConLeche.IndCaps := by trees
instance : IsTree ConLeche.ProjTable := by trees
instance : IsTree Env := by trees
instance : IsTree Bool := by trees
instance {α : Type} [Enc α] : IsTree (List α) := by trees
instance {α : Type} [Enc α] : IsTree (Option α) := by trees

/-- A tree has a place with this number, whatever it is. -/
macro "inside" : tactic => `(tactic| first | exact (show _ < 1 by decide) | exact (show _ < 2 by decide) | exact (show _ < 3 by decide) | exact (show _ < 4 by decide) | exact (show _ < 5 by decide) | exact (show _ < 6 by decide) | exact (show _ < 7 by decide) | exact (show _ < 8 by decide))

/-! ### Looking at values -/

theorem tag_of (good : Good m) {i : BitVec 32} {v : Val} (hv : At m._runner._trees i v) (tree : ∃ t vs, v = .con t vs) : (m.Tag i).ifReturns fun r => ∃ vs, v = .con r.toNat vs := by
  obtain ⟨t, vs, rfl⟩ := tree
  have small : t < 2 ^ 22 := by have h := hv; simp only [At, Is, Loop.At] at h; exact h.2.1
  show (m._runner._trees.Tag i).ifReturns _
  simp only [TreeTable.Tag]
  have size := good.trees.size
  cases Loop.kind hv with
  | tree tag vs place ht hn head =>
    rw [ite_eq_left (Loop.lt_of_some head), Loop.getD_of head]
    refine ⟨vs, ?_⟩
    rw [Loop.head_tag ht hn, Loop.toNat_ofNat (by omega)]
theorem tag_is {α : Type} [Enc α] [IsTree α] (good : Good m) {i : BitVec 32} {a : α} (hv : At m._runner._trees i (enc a)) : (m.Tag i).ifReturns fun r => ∃ vs, enc a = .con r.toNat vs :=
  tag_of good hv (IsTree.tree a)

theorem branch_is (good : Good m) {i place : BitVec 32} {v : Val} (hv : At m._runner._trees i v) (l : place.toNat < v.args.length) : (m.Branch i place).ifReturns fun r => At m._runner._trees r (v.part place.toNat) := by
  cases v with
  | num n => simp [Val.args] at l
  | con t vs =>
    refine Outcome.ifReturns_mono (Loop.branch_ok good.trees hv l) fun x h => ?_
    have l : place.toNat < vs.length := l
    have e : (Val.con t vs).part place.toNat = vs[place.toNat] := by simp only [Val.part, Val.args, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l, Option.getD_some]
    rw [e]; exact h

theorem isNumber_is {i : BitVec 32} {v : Val} (hv : At m._runner._trees i v) (n : BigInteger) : (m.IsNumber_int_System_Numerics_BigInteger i n).ifReturns fun r => r = true → ∃ k : Nat, n.value = k ∧ At m._runner._trees i (.num k) := by
  unfold Compiled.Diesis.Largo.Machine.IsNumber_int_System_Numerics_BigInteger
  refine after (Loop.isNumber_ok hv) fun b _ => ?_
  refine ask (fun _ => ?_) fun _ => nofun
  refine after (Loop.getNumber_ok hv) fun x ⟨k, e, hk⟩ => ?_
  intro same
  subst e
  have := of_decide_eq_true same
  exact ⟨k, by rw [← this]; exact hk, hv⟩

/-- What so many first branches have to be. -/
def Firsts (N : TreeTable) (k : Nat) (a b c : BitVec 32) (vs : List Val) : Prop :=
  match k with
  | 0 => vs = []
  | 1 => ∃ x, vs = [x] ∧ At N a x
  | 2 => ∃ x y, vs = [x, y] ∧ At N a x ∧ At N b y
  | _ => ∃ x y z, vs = [x, y, z] ∧ At N a x ∧ At N b y ∧ At N c z

theorem isTree_is (good : Good m) {i : BitVec 32} {v : Val} (hv : At m._runner._trees i v) (tag a b c : BitVec 32) (k : Fin 4) :
    (m.IsTree i tag (BitVec.ofNat 32 k) a b c).ifReturns fun r => r = true → ∃ vs, v = .con tag.toNat vs ∧ Firsts m._runner._trees k a b c vs := by
  unfold Compiled.Diesis.Largo.Machine.IsTree
  refine after (Loop.isNumber_ok hv) fun q hq => ?_
  refine ask (fun _ => nofun) fun no => ?_
  rcases hq with ⟨hq, _⟩ | ⟨_, tree⟩
  · exact absurd hq no
  refine after (tag_of good hv tree) fun t ⟨vs, et⟩ => ?_
  subst et
  refine ask (fun et => ?_) fun _ => nofun
  subst et
  refine after (Loop.branches_ok hv) fun n ⟨en, few⟩ => ?_
  refine ask (fun e => ?_) fun _ => nofun
  have len : vs.length = k.val := by
    have := congrArg BitVec.toNat (en.symm.trans e)
    rwa [Loop.toNat_ofNat (by omega), Loop.toNat_ofNat (by omega)] at this
  extract_lets next1 next2
  refine Outcome.ifReturns_mono (claim := fun r => r = true → Firsts m._runner._trees k a b c vs) ?_ fun r p t => ⟨vs, rfl, p t⟩
  have part : ∀ j : BitVec 32, j.toNat < vs.length → (Runner.Branch m._runner i j).ifReturns fun x => ∃ v, vs[j.toNat]? = some v ∧ At m._runner._trees x v := fun j l =>
    Outcome.ifReturns_mono (Loop.branch_ok good.trees hv l) fun x h => ⟨_, List.getElem?_eq_getElem l, h⟩
  obtain ⟨k, hk⟩ := k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have yes : ∀ {p : Prop}, p → (Outcome.value true).ifReturns fun r => r = true → p := fun p _ => p
  rcases hk with rfl | rfl | rfl | rfl
  · refine ask (fun h => absurd h (show ¬(0#32).slt (BitVec.ofNat 32 0) = true by decide)) fun _ => ask (fun h => absurd h (show ¬(1#32).slt (BitVec.ofNat 32 0) = true by decide)) fun _ => ask (fun h => absurd h (show ¬(2#32).slt (BitVec.ofNat 32 0) = true by decide)) fun _ => yes ?_
    exact List.length_eq_zero_iff.mp len
  · match vs, len with
    | [x], _ =>
      refine ask (fun _ => ?_) fun h => absurd (show (0#32).slt (BitVec.ofNat 32 1) = true by decide) h
      refine after (part 0#32 (by simp)) fun r ⟨w, e, hw⟩ => ?_
      refine ask (fun er => ?_) fun _ => nofun
      cases e
      refine ask (fun h => absurd h (show ¬(1#32).slt (BitVec.ofNat 32 1) = true by decide)) fun _ => ask (fun h => absurd h (show ¬(2#32).slt (BitVec.ofNat 32 1) = true by decide)) fun _ => yes ?_
      exact ⟨_, rfl, er ▸ hw⟩
  · match vs, len with
    | [x, y], _ =>
      refine ask (fun _ => ?_) fun h => absurd (show (0#32).slt (BitVec.ofNat 32 2) = true by decide) h
      refine after (part 0#32 (by simp)) fun r ⟨w, e, hw⟩ => ?_
      refine ask (fun er => ?_) fun _ => nofun
      cases e
      refine ask (fun _ => ?_) fun h => absurd (show (1#32).slt (BitVec.ofNat 32 2) = true by decide) h
      refine after (part 1#32 (by simp)) fun r2 ⟨w2, e2, hw2⟩ => ?_
      refine ask (fun er2 => ?_) fun _ => nofun
      cases e2
      refine ask (fun h => absurd h (show ¬(2#32).slt (BitVec.ofNat 32 2) = true by decide)) fun _ => yes ?_
      exact ⟨_, _, rfl, er ▸ hw, er2 ▸ hw2⟩
  · match vs, len with
    | [x, y, z], _ =>
      refine ask (fun _ => ?_) fun h => absurd (show (0#32).slt (BitVec.ofNat 32 3) = true by decide) h
      refine after (part 0#32 (by simp)) fun r ⟨w, e, hw⟩ => ?_
      refine ask (fun er => ?_) fun _ => nofun
      cases e
      refine ask (fun _ => ?_) fun h => absurd (show (1#32).slt (BitVec.ofNat 32 3) = true by decide) h
      refine after (part 1#32 (by simp)) fun r2 ⟨w2, e2, hw2⟩ => ?_
      refine ask (fun er2 => ?_) fun _ => nofun
      cases e2
      refine ask (fun _ => ?_) fun h => absurd (show (2#32).slt (BitVec.ofNat 32 3) = true by decide) h
      refine after (part 2#32 (by simp)) fun r3 ⟨w3, e3, hw3⟩ => ?_
      intro er3
      cases e3
      exact ⟨_, _, _, rfl, er ▸ hw, er2 ▸ hw2, of_decide_eq_true er3 ▸ hw3⟩

/-- Whoever gives a value has got it from the machine. -/
theorem take_is (good : Good m) (i : BitVec 32) : (m.Take i).ifReturns fun j => j = i ∧ ∃ v, At m._runner._trees i v := by
  obtain ⟨_, _, _, _, r⟩ := good; exact take_ok r.marks i

theorem areSame_is (good : Good m) {i j : BitVec 32} {v w : Val} (a : At m._runner._trees i v) (b : At m._runner._trees j w) : (m.AreSame i j).ifReturns fun r => r = true ↔ v = w :=
  Loop.areSame_ok good.trees a b

/-! ### Giving values -/

theorem give_keeps (good : Good m) {i : BitVec 32} {v : Val} (a : At m._runner._trees i v) : Keeps m (m.Give i) := by
  obtain ⟨C, K, P, hP, r⟩ := good
  refine Outcome.ifReturns_mono (Loop.give_ok (m := m) r.marks a) ?_
  rintro ⟨i, k⟩ ⟨rfl, g, rfl, marks⟩
  exact ⟨⟨C, K, P, hP, r.fixed, r.tables, marks, r.adopted⟩, .refl _, rfl, rfl⟩
theorem part_keeps (good : Good m) (i place : BitVec 32) : Keeps m (m.Part i place) := by
  unfold Compiled.Diesis.Largo.Machine.Part
  refine after (take_is good i) fun j ⟨ej, v, at_⟩ => ?_
  subst ej
  refine after (Loop.isNumber_ok at_) fun q hq => ?_
  extract_lets next1
  refine ask (fun _ => trivial) fun no => ?_
  rcases hq with ⟨hq, _⟩ | ⟨_, t, vs, e⟩
  · exact absurd hq no
  subst e
  refine after (Loop.branches_ok at_) fun n ⟨en, few⟩ => ?_
  refine ask (fun l => ?_) fun _ => trivial
  have l : place.toNat < vs.length := by
    simp only [BitVec.ult, decide_eq_true_eq] at l; rwa [en, Loop.toNat_ofNat (by omega)] at l
  exact after (Loop.branch_ok good.trees at_ l) fun x h => give_keeps good h
theorem giveEnvironment_keeps (good : Good m) {v : Val} (a : At m._runner._trees m._environment v) : Keeps m m.GiveEnvironment := give_keeps good a
theorem number_keeps (good : Good m) (n : BigInteger) : Keeps m (m.Number n) := by
  obtain ⟨C, K, P, hP, r⟩ := good; exact Outcome.ifReturns_mono (Loop.number_keeps r n) fun _ => keeps_of hP
theorem tree1_keeps (good : Good m) (t a : BitVec 32) : Keeps m (m.Tree1 t a) := by
  obtain ⟨C, K, P, hP, r⟩ := good; exact Outcome.ifReturns_mono (Loop.tree1_keeps r t a) fun _ => keeps_of hP
theorem tree2_keeps (good : Good m) (t a b : BitVec 32) : Keeps m (m.Tree2 t a b) := by
  obtain ⟨C, K, P, hP, r⟩ := good; exact Outcome.ifReturns_mono (Loop.tree2_keeps r t a b) fun _ => keeps_of hP
theorem tree_keeps (good : Good m) (t : BitVec 32) (branches : Array (BitVec 32)) (few : branches.size < 2 ^ 31) : Keeps m (m.Tree t branches) := by
  obtain ⟨C, K, P, hP, r⟩ := good; exact Outcome.ifReturns_mono (Loop.tree_keeps r t branches few) fun _ => keeps_of hP
theorem forget_keeps (good : Good m) : m.Forget.ifReturns fun k => Good k ∧ Grows m k := by
  obtain ⟨C, K, P, hP, r⟩ := good; exact Outcome.ifReturns_mono (Loop.forget_keeps r) fun _ => keeps_of hP

/-! ### What the program says -/

theorem code_at {P : List Code} (hP : (fun i => P[i]?) = program) {k : Nat} {c d : Code} (h : P[k]? = some c) (g : program k = some d) : c = d :=
  Option.some.inj (h.symm.trans ((congrFun hP k).trans g))

theorem gives_checkAnswered {P : List Code} (hP : (fun i => P[i]?) = program) {env : Env} {tree v : Val} {type : ConLeche.Expr} {l : Level} {value : ConLeche.Expr} {t : Nat}
    (g : Gives P (.con t [enc env, tree, enc type, enc l, enc value]) code_3 v) : v = enc (checkAnswered env tree type l value) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_3 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n env tree type l value v g
theorem gives_readName {P : List Code} (hP : (fun i => P[i]?) = program) {env : Env} {tree v : Val} {t : Nat} (g : Gives P (.con t [enc env, tree]) code_4 v) : v = enc (readName env tree) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_4 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n env tree v g

theorem nameNumber_is (good : Good m) {E : Env} (env : At m._runner._trees m._environment (enc E)) {name : BitVec 32} {v : Val} (hn : At m._runner._trees name v) :
    (m.NameNumber name).ifReturns fun r => (Good r.2 ∧ Grows m r.2) ∧ ∃ n : Name, v = enc n ∧ r.1.toNat = nameNumber E n := by
  obtain ⟨C, K, P, hP, r⟩ := good
  unfold Compiled.Diesis.Largo.Machine.NameNumber
  refine ask (fun _ => ?_) fun _ => trivial
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (run_gives r (vs := [enc E, v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, env⟩
    | 1, _ => exact ⟨_, by simp, hn⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  cases code_at hP (d := code_4) fb rfl
  have ew := gives_readName hP g
  refine after (Loop.runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ask (fun one => ?_) fun _ => trivial
  obtain ⟨vs, e⟩ := shape 1 (by decide) one
  obtain ⟨number, ok, rfl⟩ := Loop.answer_is (ew.symm.trans e)
  obtain ⟨n, en, hnum⟩ := readName_ok ok
  rw [e] at isw
  refine after (Loop.runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hp => ?_
  refine after (Loop.getNumber_ok hp) fun z ⟨k, ek, hk⟩ => ?_
  have hk' : number = k := by have : Val.num number = .num k := ek; injection this
  refine after (Loop.toInt32_is hk) fun q ⟨eq, _⟩ => ?_
  exact ⟨⟨⟨C, K, P, hP, r.after grows fixed tables _⟩, grows, rfl, rfl⟩, n, en.symm, by rw [eq, ← hk', hnum]⟩

theorem gives_checkOpens {P : List Code} (hP : (fun i => P[i]?) = program) {env : Env} {field list : ConLeche.Expr} {v : Val} {t : Nat} (g : Gives P (.con t [enc env, enc field, enc list]) code_5 v) : v = enc (checkOpens env field list) := by
  obtain ⟨n, g⟩ := g
  rw [hP] at g
  exact ok_5 silent (ConLeche.pureOps (.verified limit)) (silent_answers _) n env field list v g

theorem opens_is (good : Good m) {E : Env} (env : At m._runner._trees m._environment (enc E)) {field list : BitVec 32} {a b : ConLeche.Expr} (ha : At m._runner._trees field (enc a)) (hb : At m._runner._trees list (enc b)) :
    (m.Opens field list).ifReturns fun r => (Good r.2 ∧ Grows m r.2) ∧ (r.1 = true → bytesOfText E a = some b) := by
  obtain ⟨C, K, P, hP, r⟩ := good
  unfold Compiled.Diesis.Largo.Machine.Opens
  refine ask (fun _ => ?_) fun _ => trivial
  refine ask (fun _ => ?_) fun _ => trivial
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (run_gives r (vs := [enc E, enc a, enc b]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, env⟩
    | 1, _ => exact ⟨_, by simp, ha⟩
    | 2, _ => exact ⟨_, by simp, hb⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨c, fc, g⟩, grows, fixed, tables⟩
  cases code_at hP (d := code_5) fc rfl
  have ew := gives_checkOpens hP g
  refine after (Loop.runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ⟨⟨⟨C, K, P, hP, r.after grows fixed tables _⟩, grows, rfl, rfl⟩, fun one => ?_⟩
  obtain ⟨vs, e⟩ := shape 1 (by decide) (of_decide_eq_true one)
  obtain ⟨_, ok, _⟩ := Loop.answer_is (ew.symm.trans e)
  exact checkOpens_ok ok

theorem usePins_is (good : Good m) (i : BitVec 32) : (m.UsePins i).ifReturns fun k => Good k ∧ Loop.Grows m._runner._trees k._runner._trees ∧ k._environment = m._environment ∧ m._pins = 0#32 ∧ ∃ pins : List NatOpPinSet, At k._runner._trees k._pins (enc pins) := by
  obtain ⟨C, K, P, hP, r⟩ := good
  unfold Compiled.Diesis.Largo.Machine.UsePins
  refine ask (fun first => ?_) fun _ => trivial
  refine after (take_ok r.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (run_gives r (vs := [v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  cases code_at hP (d := code_1) fb rfl
  have ew := gives_readPins hP g
  refine after (Loop.runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ask (fun one => ?_) fun _ => trivial
  obtain ⟨vs, e⟩ := shape 1 (by decide) one
  obtain ⟨new, _, rfl⟩ := Loop.answer_is (ew.symm.trans e)
  rw [e] at isw
  refine after (Loop.runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hp => ?_
  exact ⟨⟨C, K, P, hP, r.after grows fixed tables _⟩, grows, rfl, first, new, hp⟩

/-- After a call that may have declared something: either nothing has changed, or the environment is the one that this check gives. -/
theorem declare_is (good : Good m) {E : Env} {pins : List NatOpPinSet} (env : At m._runner._trees m._environment (enc E)) (hp : m._pins ≠ 0#32 → At m._runner._trees m._pins (enc pins)) (i : BitVec 32) :
    (m.Declare i).ifReturns fun r => Good r.2 ∧ Loop.Grows m._runner._trees r.2._runner._trees ∧ m._pins ≠ 0#32 ∧ r.2._pins = m._pins ∧
      (r.2._environment = m._environment ∨ ∃ (d : Declaration) (E' : Env), ConLeche.checkDecl (.verified limit) (ConLeche.pureOps (.verified limit)) false pins E d = .ok E' ∧ At r.2._runner._trees r.2._environment (enc E')) ∧
      (r.1 ≠ 0#32 → r.2._environment = m._environment) := by
  obtain ⟨C, K, P, hP, r⟩ := good
  unfold Compiled.Diesis.Largo.Machine.Declare
  refine ask (fun _ => trivial) fun some => ?_
  refine ask (fun _ => ?_) fun _ => trivial
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (take_ok r.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine ask (fun _ => ?_) fun _ => trivial
  refine after (run_gives r (vs := [enc pins, enc E, v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, hp some⟩
    | 1, _ => exact ⟨_, by simp, env⟩
    | 2, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  cases code_at hP (d := code_0) fb rfl
  have ew := gives_check hP g
  refine after (Loop.runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ask (fun one => ?_) fun _ => ?_
  · obtain ⟨vs, e⟩ := shape 1 (by decide) one
    obtain ⟨new, ok, rfl⟩ := Loop.answer_is (ew.symm.trans e)
    obtain ⟨d, _, checked⟩ := check_ok ok
    rw [e] at isw
    refine after (Loop.runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hn => ?_
    refine after (Loop.accept_ok (r.after grows fixed tables m._pins) (grows.is env) (Loop.checkDecl_adds checked) hn) fun k ⟨right, t, env', pin⟩ => ?_
    refine ⟨⟨C, K, P, hP, right⟩, ?_, some, pin, .inr ⟨d, new, checked, ?_⟩, fun q => absurd rfl q⟩
    · dsimp only; rw [t]; exact grows
    · dsimp only; rw [t, env']; exact hn
  · refine after (Loop.any_ifReturns _) fun p _ => ?_
    exact ⟨⟨C, K, P, hP, r.after grows fixed tables _⟩, grows, some, rfl, .inl rfl, fun _ => rfl⟩

theorem declareAnswered_is (good : Good m) {E : Env} (env : At m._runner._trees m._environment (enc E)) {i i1 i2 i3 : BitVec 32} {v : Val} {type : ConLeche.Expr} {l : Level} {value : ConLeche.Expr}
    (h0 : At m._runner._trees i v) (h1 : At m._runner._trees i1 (enc type)) (h2 : At m._runner._trees i2 (enc l)) (h3 : At m._runner._trees i3 (enc value)) :
    (m.DeclareAnswered i i1 i2 i3).ifReturns fun r => Good r.2 ∧ Loop.Grows m._runner._trees r.2._runner._trees ∧ m._pins ≠ 0#32 ∧ r.2._pins = m._pins ∧
      (r.1 = false → r.2._environment = m._environment) ∧ (r.1 = true → ∃ d ps E', enc d = v ∧ partsOf d = some (ps, type, value) ∧
        (∀ typeOfType typeOfValue, Suits E ps type → Suits E ps value → checkPlain (given type typeOfType l value typeOfValue) E d = .ok E') ∧ At r.2._runner._trees r.2._environment (enc E')) := by
  obtain ⟨C, K, P, hP, r⟩ := good
  unfold Compiled.Diesis.Largo.Machine.DeclareAnswered
  refine ask (fun _ => trivial) fun some => ?_
  iterate 5 refine ask (fun _ => ?_) fun _ => trivial
  refine after (run_gives r (vs := [enc E, v, enc type, enc l, enc value]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, env⟩
    | 1, _ => exact ⟨_, by simp, h0⟩
    | 2, _ => exact ⟨_, by simp, h1⟩
    | 3, _ => exact ⟨_, by simp, h2⟩
    | 4, _ => exact ⟨_, by simp, h3⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  cases code_at hP (d := code_3) fb rfl
  have ew := gives_checkAnswered hP g
  refine after (Loop.runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ask (fun one => ?_) fun _ => ⟨⟨C, K, P, hP, r.after grows fixed tables _⟩, grows, some, rfl, fun _ => rfl, nofun⟩
  obtain ⟨vs, e⟩ := shape 1 (by decide) one
  obtain ⟨new, ok, rfl⟩ := Loop.answer_is (ew.symm.trans e)
  obtain ⟨d, ps, same, parts, checked⟩ := checkAnswered_ok ok
  rw [e] at isw
  refine after (Loop.runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hn => ?_
  refine after (Loop.accept_ok (r.after grows fixed tables m._pins) (grows.is env) (checkAnswered_adds ok).1 hn) fun k ⟨right, t, env', pin⟩ => ?_
  have small : i.toNat < 2 ^ 31 := by
    cases d <;> cases parts <;> (have h := same ▸ h0; simp only [At, Is, Loop.At] at h; exact h.1)
  obtain ⟨other, eo, stored⟩ := (checkAnswered_adds ok).2
  have here : Is k._runner._trees (enc new) k._environment := by rw [t, env']; exact hn
  refine after (Loop.added_ok k._adopted small) fun s only => ?_
  have adopted : Loop.Adopted k._runner._trees k._environment s := fun j l has => by
    rcases only j has with old | rfl
    · exact right.adopted j l old
    · exact ⟨other, new, by rw [t, eo]; exact grows.is h0, here, stored⟩
  refine ⟨⟨C, K, P, hP, right.fixed, right.tables, right.marks, adopted⟩, ?_, some, pin, nofun, fun _ => ⟨d, ps, new, same, parts, checked, ?_⟩⟩
  · dsimp only; rw [t]; exact grows
  · dsimp only; rw [t, env']; exact hn
end Machine
