-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Given
import Functions
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner ValueSet)

/-!
# What a machine holds

`Reachable.right`: whatever is asked of a machine, its tables stay in order, and its environment is one that con-leche's check has accepted, declaration by declaration.
-/

namespace Loop
open Machine (Val Code Does Gives program enc)
open ConLeche (Env Declaration NatOpPinSet PureRun)
abbrev Mach := Compiled.Diesis.Largo.Machine

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

variable {C : Nat → Option Nat} {K : List Val} {P : List Code} {m : Mach}

/-- Everything in the set is a declaration that this environment stores. -/
def Adopted (t : TreeTable) (e : BitVec 32) (s : ValueSet) : Prop :=
  ∀ i, i.toNat < 2 ^ 31 → Has s i → ∃ (d : Declaration) (E : Env), Is t (enc d) i ∧ Is t (enc E) e ∧ Machine.Stored E d
theorem Adopted.more {t u : TreeTable} {e : BitVec 32} {s : ValueSet} (h : Adopted t e s) (more : Grows t u) : Adopted u e s := fun i l has => by
  obtain ⟨d, E, a, b, c⟩ := h i l has; exact ⟨d, E, more.is a, more.is b, c⟩
/-- One environment after another. -/
theorem Adopted.next {t : TreeTable} {e e' : BitVec 32} {s : ValueSet} (h : Adopted t e s) {E E' : Env} (a : Is t (enc E) e) (b : Is t (enc E') e') (more : ∀ c ∈ E.consts, c ∈ E'.consts) : Adopted t e' s := fun i l has => by
  obtain ⟨d, F, x, y, z⟩ := h i l has
  cases Machine.enc_inj.mp (At.same y a)
  exact ⟨d, E', x, b, z.more more⟩

/-- The object is in order. -/
structure Right (C : Nat → Option Nat) (K : List Val) (P : List Code) (m : Mach) : Prop where
  fixed : Fixed C K (Does P) m._runner
  tables : Tables m._runner._trees K (Does P) m._runner
  marks : Marks m._runner._trees m._given
  adopted : Adopted m._runner._trees m._environment m._adopted

/-- What has been declared is an environment that con-leche's check has accepted, declaration by declaration, with these pins and no axioms but the usual ones. -/
def Accepted (m : Mach) : Prop :=
  ∃ (E : Env) (pins : List NatOpPinSet) (ds : List Declaration), Is m._runner._trees (enc E) m._environment ∧ PureRun Machine.limit false pins ds Env.empty E ∧
    (m._pins ≠ 0#32 → Is m._runner._trees (enc pins) m._pins) ∧ (m._pins = 0#32 → ds = [])

/-- One machine after another: the values stay, and so does what has been declared. -/
structure Keeps (C : Nat → Option Nat) (K : List Val) (P : List Code) (m k : Mach) : Prop where
  right : Right C K P k
  grows : Grows m._runner._trees k._runner._trees
  environment : k._environment = m._environment
  pins : k._pins = m._pins

theorem Accepted.keep {k : Mach} (h : Accepted m) (g : Keeps C K P m k) : Accepted k := by
  obtain ⟨E, pins, ds, a, r, b, c⟩ := h
  exact ⟨E, pins, ds, by rw [g.environment]; exact g.grows.is a, r, fun s => by rw [g.pins] at s ⊢; exact g.grows.is (b s), fun s => c (g.pins ▸ s)⟩

/-- The tables after a call, seen from there. -/
theorem Tables.here {T0 : TreeTable} {D : Giving} {r : Runner} (h : Tables T0 K D r) : Tables r._trees K D r := ⟨h.constants, h.trees, .refl _, h.answers, h.stack, h.index⟩
theorem Tables.with {T0 : TreeTable} {D : Giving} {r : Runner} (h : Tables T0 K D r) {t : TreeTable} (good : Good t) (grows : Grows r._trees t) : Tables t K D { r with _trees := t } :=
  ⟨fun k c e => (h.constants k c e).imp fun _ ⟨x, y⟩ => ⟨x, grows.is y⟩, good, .refl _, h.answers.more grows, h.stack, h.index.more grows⟩

/-! ### Making values -/

theorem Right.give (right : Right C K P m) {v : Val} {x : BitVec 32 × TreeTable} (made : Made m._runner._trees v x) :
    (Compiled.Diesis.Largo.Machine.Give { m with _runner := { m._runner with _trees := x.2 } } x.1).ifReturns fun y => Keeps C K P m y.2 ∧ Is y.2._runner._trees v y.1 := by
  refine Outcome.ifReturns_mono (give_ok (m := { m with _runner := { m._runner with _trees := x.2 } }) (right.marks.more made.grows) made.is) ?_
  rintro ⟨i, k⟩ ⟨rfl, g, rfl, marks⟩
  exact ⟨⟨⟨right.fixed.of_same rfl rfl rfl, right.tables.with made.good made.grows, marks, right.adopted.more made.grows⟩, made.grows, rfl, rfl⟩, made.is⟩

theorem number_keeps (right : Right C K P m) (n : BigInteger) : (m.Number n).ifReturns fun y => Keeps C K P m y.2 := by
  simp only [Compiled.Diesis.Largo.Machine.Number, Runner.Number, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  exact Outcome.ifReturns_mono (number_ok right.tables.trees n) fun x ⟨_, _, made⟩ => Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem tree1_keeps (right : Right C K P m) (t a : BitVec 32) : (m.Tree1 t a).ifReturns fun y => Keeps C K P m y.2 := by
  simp only [Compiled.Diesis.Largo.Machine.Tree1, Runner.Tree1, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks a) ?_
  rintro _ ⟨rfl, v, is⟩
  exact Outcome.ifReturns_mono (tree1_ok right.tables.trees is) fun x ⟨_, made⟩ => Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem tree2_keeps (right : Right C K P m) (t a b : BitVec 32) : (m.Tree2 t a b).ifReturns fun y => Keeps C K P m y.2 := by
  simp only [Compiled.Diesis.Largo.Machine.Tree2, Runner.Tree2, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks a) ?_
  rintro _ ⟨rfl, v, is⟩
  refine Outcome.ifReturns_mono (take_ok right.marks b) ?_
  rintro _ ⟨rfl, w, is'⟩
  exact Outcome.ifReturns_mono (tree2_ok right.tables.trees is is') fun x ⟨_, made⟩ => Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem tree_keeps (right : Right C K P m) (t : BitVec 32) (branches : Array (BitVec 32)) (few : branches.size < 2 ^ 31) : (m.Tree t branches).ifReturns fun y => Keeps C K P m y.2 := by
  unfold Compiled.Diesis.Largo.Machine.Tree
  extract_lets v1
  have vn : v1.toNat = branches.size := toNat_ofNat (by omega)
  have vn' : (BitVec.ofNat 32 branches.size).toNat = branches.size := vn
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine loop_ifReturns (fun s => s.1.toNat ≤ branches.size ∧ s.2.size = branches.size ∧ ∃ vs : List Val, vs.length = s.1.toNat ∧ Listed m._runner._trees s.2 0 vs)
    ⟨by simp, by simp [vn], [], rfl, by intro j h; simp at h⟩ ?_
  rintro ⟨x, a⟩ ⟨le, size, vs, len, listed⟩
  dsimp only at le size len listed ⊢
  unfold Compiled.Diesis.Largo.Machine.Tree.loop1
  extract_lets v2
  refine ite_ok (fun lt => ?_) fun ge => ?_
  · obtain ⟨lt, inc⟩ := slt_step lt (by omega) (by omega)
    refine ite_ok (fun _ => ?_) fun _ => trivial
    rw [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (take_ok (m := m) right.marks _) ?_
    rintro _ ⟨rfl, v, is⟩
    refine ite_ok (fun room => ?_) fun _ => trivial
    refine ⟨by dsimp only; omega, by simpa using size, vs ++ [v], by simp [inc, len], fun j h => ?_⟩
    dsimp only
    by_cases e : j < vs.length
    · rw [List.getElem_append_left e, Array.getElem?_setIfInBounds_ne (by omega)]; exact listed j e
    · have : j = x.toNat := by simp at h; omega
      subst this
      refine ⟨_, by rw [Nat.zero_add, Array.getElem?_setIfInBounds_self_of_lt room], ?_⟩
      rw [List.getElem_append_right (by omega)]; simpa using is
  · rw [slt_of (by omega) (by omega), decide_eq_true_eq] at ge
    simp only [Outcome.bind_ifReturns, Runner.Tree, Outcome.value_ifReturns]
    have an : (BitVec.ofNat 32 a.size).toNat = a.size := toNat_ofNat (by omega)
    refine Outcome.ifReturns_mono (tree_ok (t := m._runner._trees) right.tables.trees (start := 0#32) listed (by omega) (by simp; omega)) fun y ⟨_, _, made⟩ => ?_
    exact Outcome.ifReturns_mono (right.give made) fun _ h => h.1

theorem forget_keeps (right : Right C K P m) : m.Forget.ifReturns (Keeps C K P m) := by
  simp only [Compiled.Diesis.Largo.Machine.Forget, Runner.Forget, Outcome.bind_ifReturns, Outcome.value_ifReturns]
  refine Outcome.ifReturns_mono (answers_new m._runner._trees (Does P)) fun a answers => ?_
  exact ⟨⟨right.fixed.of_same rfl rfl rfl, ⟨right.tables.constants, right.tables.trees, .refl _, answers, right.tables.stack, right.tables.index⟩, right.marks, right.adopted⟩, .refl _, rfl, rfl⟩

/-! ### Checking -/

/-- One of the functions, run on values that are there. -/
theorem run_gives (right : Right C K P m) {f : BitVec 32} {values : Array (BitVec 32)} {vs : List Val} (args : Listed m._runner._trees values 0 vs) (len : vs.length = values.size) (size : values.size < 2 ^ 31) :
    (m._runner.Run f values).ifReturns fun x => ∃ w, Is x.2._trees w x.1 ∧ Does P f.toNat vs w ∧ Grows m._runner._trees x.2._trees ∧ Fixed C K (Does P) x.2 ∧ Tables x.2._trees K (Does P) x.2 :=
  Outcome.ifReturns_mono (run_ok right.fixed right.tables args len size) fun x h => by
    obtain ⟨w, is, does⟩ := h.value
    exact ⟨w, is, does, h.tables.old, h.fixed, h.tables.here⟩

theorem Right.after (right : Right C K P m) {r : Runner} (grows : Grows m._runner._trees r._trees) (fixed : Fixed C K (Does P) r) (tables : Tables r._trees K (Does P) r) (p : BitVec 32) :
    Right C K P { m with _runner := r, _pins := p } := ⟨fixed, tables, right.marks.more grows, right.adopted.more grows⟩

/-- An answer that is no error has one branch: the value. -/
theorem answer_is {ε α : Type} [Machine.Enc ε] [Machine.Enc α] {x : Except ε α} {vs : List Val} (h : enc x = .con 1 vs) : ∃ a, x = .ok a ∧ vs = [enc a] := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by injection h with _ h; exact h.symm⟩

theorem runnerTag_ok {r : Runner} (good : Good r._trees) {v : Val} {i : BitVec 32} (h : Is r._trees v i) : (r.Tag i).ifReturns fun x => ∀ n, n < 2 ^ 22 → x = BitVec.ofNat 32 n → ∃ vs, v = .con n vs := tag_ok good h
theorem runnerBranch_ok {r : Runner} (good : Good r._trees) {tag : Nat} {vs : List Val} {i : BitVec 32} (h : Is r._trees (.con tag vs) i) {j : BitVec 32} (l : j.toNat < vs.length) : (r.Branch i j).ifReturns fun x => Is r._trees vs[j.toNat] x := branch_ok good h l

/-- The environment is the new one, and the index gets its constants. -/
theorem accept_ok (right : Right C K P m) {E₀ E : Env} (before : Is m._runner._trees (enc E₀) m._environment) (more : ∀ c ∈ E₀.consts, c ∈ E.consts) {e : BitVec 32} (is : Is m._runner._trees (enc E) e) :
    (m.Accept e).ifReturns fun k => Right C K P k ∧ k._runner._trees = m._runner._trees ∧ k._environment = e ∧ k._pins = m._pins := by
  have adopted := right.adopted.next before is more
  unfold Compiled.Diesis.Largo.Machine.Accept
  have tree : enc E = .con 0 [enc E.consts, (enc E).part 1] := by cases E; rfl
  rw [tree] at is
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (runnerBranch_ok right.tables.trees is (j := 0#32) (by simp)) fun l hl => ?_
  refine Outcome.ifReturns_mono (index_ok right.tables hl) ?_
  rintro _ ⟨i, x, rfl, tables⟩
  exact ⟨⟨right.fixed.of_same rfl rfl rfl, tables, right.marks, adopted⟩, rfl, rfl, rfl⟩

theorem usePins_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) (accepted : Accepted m) (i : BitVec 32) : (m.UsePins i).ifReturns fun k => Right C K P k ∧ Accepted k := by
  obtain ⟨E, pins, ds, a, r, _, none⟩ := accepted
  unfold Compiled.Diesis.Largo.Machine.UsePins
  refine ite_ok (fun first => ?_) fun _ => trivial
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine Outcome.ifReturns_mono (run_gives right (vs := [v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  have : b = Machine.code_1 := by
    have e : P[1]? = program 1 := congrFun hP 1
    exact Option.some.inj (fb.symm.trans (e.trans rfl))
  subst this
  have ew := Machine.gives_readPins hP g
  refine Outcome.ifReturns_mono (runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ite_ok (fun one => ?_) fun _ => trivial
  obtain ⟨vs, e⟩ := shape 1 (by decide) one
  obtain ⟨new, _, rfl⟩ := answer_is (ew.symm.trans e)
  rw [e] at isw
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hp => ?_
  cases none first
  cases r
  exact ⟨right.after grows fixed tables _, Env.empty, new, [], grows.is a, .nil _, fun _ => hp, fun _ => rfl⟩

/-- con-leche's check only ever adds constants. -/
theorem checkDecl_adds {pins : List NatOpPinSet} {E E' : Env} {d : Declaration} (h : ConLeche.checkDecl (.verified Machine.limit) (ConLeche.pureOps (.verified Machine.limit)) false pins E d = .ok E') : ∀ c ∈ E.consts, c ∈ E'.consts := by
  rw [ConLeche.Cached.checkDecl_pushes h]
  exact fun c there => List.mem_append_right _ there

theorem declare_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) (accepted : Accepted m) (i : BitVec 32) : (m.Declare i).ifReturns fun k => Right C K P k.2 ∧ Accepted k.2 := by
  obtain ⟨E, pins, ds, a, r, hp, no⟩ := accepted
  unfold Compiled.Diesis.Largo.Machine.Declare
  refine ite_ok (fun _ => trivial) fun some => ?_
  simp only [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks i) ?_
  rintro _ ⟨rfl, v, is⟩
  refine Outcome.ifReturns_mono (run_gives right (vs := [enc pins, enc E, v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, hp some⟩
    | 1, _ => exact ⟨_, by simp, a⟩
    | 2, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  have : b = Machine.code_0 := by
    have e : P[0]? = program 0 := congrFun hP 0
    exact Option.some.inj (fb.symm.trans (e.trans rfl))
  subst this
  have ew := Machine.gives_check hP g
  refine Outcome.ifReturns_mono (runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ite_ok (fun one => ?_) fun _ => ?_
  · obtain ⟨vs, e⟩ := shape 1 (by decide) one
    obtain ⟨new, ok, rfl⟩ := answer_is (ew.symm.trans e)
    obtain ⟨d, _, checked⟩ := Machine.check_ok ok
    rw [e] at isw
    simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (runnerBranch_ok tables.trees isw (j := 0#32) (by simp)) fun p hn => ?_
    have next := right.after grows fixed tables m._pins
    refine Outcome.ifReturns_mono (accept_ok next (grows.is a) (checkDecl_adds checked) hn) fun k ⟨right', t, env, pin⟩ => ?_
    refine ⟨right', new, pins, ds ++ [d], ?_, r.append (.cons checked (.nil _)), fun s => ?_, fun s => ?_⟩
    · rw [t, env]; exact hn
    · rw [t, pin]; rw [pin] at s; exact grows.is (hp s)
    · rw [pin] at s; exact absurd s some
  · simp only [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (any_ifReturns _) fun p _ => ?_
    exact ⟨right.after grows fixed tables _, E, pins, ds, grows.is a, r, fun s => grows.is (hp s), no⟩

/-- Whether a declaration is stored in an environment. -/
theorem stores_right (right : Right C K P m) (hP : (fun i => P[i]?) = program) {E : Env} (a : Is m._runner._trees (enc E) m._environment) (i : BitVec 32) :
    (m.Stores i).ifReturns fun x => Keeps C K P m x.2 ∧ (x.1 = true → ∃ d : Declaration, Is m._runner._trees (enc d) i ∧ Machine.Stored E d) := by
  unfold Compiled.Diesis.Largo.Machine.Stores
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (take_ok right.marks i) ?_
  rintro i ⟨rfl, v, is⟩
  extract_lets next1
  suffices other : (next1).ifReturns fun x => Keeps C K P m x.2 ∧ (x.1 = true → ∃ d : Declaration, Is m._runner._trees (enc d) i ∧ Machine.Stored E d) by
    refine ite_ok (fun _ => other) fun pos => ?_
    have pos : i.toNat < 2 ^ 31 := by rw [slt_zero] at pos; simpa using pos
    rw [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (has_ok m._adopted pos) fun r has => ?_
    refine ite_ok (fun yes => ⟨⟨right, .refl _, rfl, rfl⟩, fun _ => ?_⟩) fun _ => other
    obtain ⟨d, F, there, here, stored⟩ := right.adopted i pos (has yes)
    cases Machine.enc_inj.mp (At.same here a)
    exact ⟨d, there, stored⟩
  simp only [next1, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (run_gives right (vs := [enc E, v]) ?_ rfl (by simp)) ?_
  · intro j h
    match j, h with
    | 0, _ => exact ⟨_, by simp, a⟩
    | 1, _ => exact ⟨_, by simp, is⟩
  rintro ⟨x, r'⟩ ⟨w, isw, ⟨b, fb, g⟩, grows, fixed, tables⟩
  have : b = Machine.code_2 := by
    have e : P[2]? = program 2 := congrFun hP 2
    exact Option.some.inj (fb.symm.trans (e.trans rfl))
  subst this
  have ew := Machine.gives_checkStored hP g
  refine Outcome.ifReturns_mono (runnerTag_ok tables.trees isw) fun y shape => ?_
  refine ⟨⟨right.after grows fixed tables _, grows, rfl, rfl⟩, fun one => ?_⟩
  obtain ⟨vs, e⟩ := shape 1 (by decide) (of_decide_eq_true one)
  obtain ⟨_, ok, _⟩ := answer_is (ew.symm.trans e)
  obtain ⟨d, rfl, there⟩ := Machine.checkStored_ok ok
  exact ⟨d, is, Machine.stores_is there⟩
end Loop
