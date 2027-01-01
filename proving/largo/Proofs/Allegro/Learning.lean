-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Registers
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! What the rules get to know of the environment: its constants and the special names. And what stays when all facts are dropped. -/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit nameNumber ask after)
variable {E : Env} {j : M} {nm : W → Name} {m : M}

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### Lists of names -/

/-- The branch of a tree that is known. -/
theorem branch0 (h : Joined E j) {i : W} {v : Machine.Val} (a : At (V j) i v) (l : 0 < v.args.length) : (j._largo.Branch i 0#32).ifReturns fun r => At (V j) r (v.part 0) := Machine.branch_is h.largo a l
theorem branch1 (h : Joined E j) {i : W} {v : Machine.Val} (a : At (V j) i v) (l : 1 < v.args.length) : (j._largo.Branch i 1#32).ifReturns fun r => At (V j) r (v.part 1) := Machine.branch_is h.largo a l
theorem branch2 (h : Joined E j) {i : W} {v : Machine.Val} (a : At (V j) i v) (l : 2 < v.args.length) : (j._largo.Branch i 2#32).ifReturns fun r => At (V j) r (v.part 2) := Machine.branch_is h.largo a l

theorem enc_nil {α : Type} [Machine.Enc α] : (enc ([] : List α)) = .con 0 [] := rfl
theorem enc_cons {α : Type} [Machine.Enc α] (x : α) (xs : List α) : enc (x :: xs) = .con 1 [enc x, enc xs] := rfl

theorem isNew_is (h : Joined E j) (name list : W) {n : Name} {ns : List Name} (hn : At (V j) name (enc n)) (hl : At (V j) list (enc ns)) : (j.IsNew name list).ifReturns fun r => r = true → n ∉ ns := by
  unfold Compiled.Diesis.Rules.Rules.IsNew
  refine loop_ifReturns (fun s => ∃ rest : List Name, At (V j) s (enc rest) ∧ (n ∉ rest → n ∉ ns)) ⟨ns, hl, id⟩ ?_
  rintro s ⟨rest, a, imp⟩
  unfold Compiled.Diesis.Rules.Rules.IsNew.loop1
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  refine ask (fun z => ?_) (fun z => ?_)
  · intro _
    cases rest with
    | nil => exact imp (by simp)
    | cons x xs => rw [enc_cons, z] at et; injection et with q _; simp at q
  cases rest with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons x xs =>
    refine after (branch0 h a (show 0 < 2 by decide)) fun q hq => ?_
    refine after (Machine.areSame_is h.largo hn hq) fun d hd => ?_
    refine ask (fun _ => nofun) (fun no => ?_)
    refine after (branch1 h a (show 1 < 2 by decide)) fun q' hq' => ?_
    refine ⟨xs, hq', fun other => imp ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => no (hd.mpr (by rw [e]; rfl)), other⟩

theorem areParameters_is (h : Joined E j) (list levels : W) {ns : List Name} (hl : At (V j) list (enc ns)) :
    (j.AreParameters list levels).ifReturns fun r => r = true → ns.Nodup ∧ ∀ nm, Agrees j nm → Lvs (table j) nm levels (ns.map .param) := by
  obtain ⟨nm0, a0⟩ := h.names
  have g0 := h.good nm0 a0
  unfold Compiled.Diesis.Rules.Rules.AreParameters
  refine loop_ifReturns (fun s => ∃ rest : List Name, At (V j) s.1 (enc rest) ∧ ((rest.Nodup ∧ ∀ nm, Agrees j nm → Lvs (table j) nm s.2 (rest.map .param)) → ns.Nodup ∧ ∀ nm, Agrees j nm → Lvs (table j) nm levels (ns.map .param))) ⟨ns, hl, id⟩ ?_
  rintro s ⟨rest, a, imp⟩
  unfold Compiled.Diesis.Rules.Rules.AreParameters.loop1
  refine after (Machine.tag_is h.largo a) fun t ⟨vs, et⟩ => ?_
  change (if t = 0#32 then (Outcome.bind (Compiled.Diesis.Rules.Rules.Term j s.2) _) else (Outcome.bind (Compiled.Diesis.Rules.Rules.Term j s.2) _)).ifReturns _
  refine ask (fun z => ?_) (fun z => ?_)
  · simp only [g0.term, kind_is, Outcome.value_bind]
    intro k
    have k := of_decide_eq_true k
    cases rest with
    | nil => exact imp ⟨List.nodup_nil, fun nm a => .nil k⟩
    | cons x xs => rw [enc_cons, z] at et; injection et with q _; simp at q
  cases rest with
  | nil => rw [enc_nil] at et; injection et with q _; exact absurd (BitVec.eq_of_toNat_eq (by simpa using q.symm)) z
  | cons x xs =>
    simp only [g0.term, kind_is, Outcome.value_bind]
    refine ask (fun k => ?_) (fun _ => nofun)
    refine after (branch0 h a (show 0 < 2 by decide)) fun q hq => ?_
    refine after (branch1 h a (show 1 < 2 by decide)) fun q' hq' => ?_
    refine ask (fun p => ?_) (fun _ => nofun)
    refine ask (fun _ => ?_) (fun _ => trivial)
    refine ask (fun e => ?_) (fun _ => nofun)
    refine after (isNew_is h q q' hq hq') fun b new => ?_
    refine ask (fun yes => ?_) (fun _ => nofun)
    simp only [Bool.and_eq_true, BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero] at p
    obtain ⟨p, low, high⟩ := p
    refine ⟨xs, hq', fun ⟨no, ls⟩ => imp ⟨List.nodup_cons.mpr ⟨new yes, no⟩, fun nm ag => ?_⟩⟩
    have r1 := range32 (node j (node j s.2).First).First; have r2 := range32 j._nameCount
    have rn := h.roomNames; have sn := h.sizeNames
    have there := ag (node j (node j s.2).First).First (by intro w; rw [w] at low; simp at low) (by omega)
    rw [e] at there
    have same := there.same hq
    have same : nm (node j (node j s.2).First).First = x := Machine.enc_inj.mp same
    exact .cons k (same ▸ .param p) (ls nm ag)

/-! ### Constants -/

/-- What has to be true of a constant that the rules get to know. -/
structure Known (T : Table) (nm : W → Name) (c : ConstantInfo) (name : W) (k : Constant) : Prop where
  isName : nm name = c.name
  kind : k.Kind = 1#32 ∨ k.Kind = 2#32
  parameters : Lvs T nm k.Levels (c.toConstantVal.levelParams.map .param)
  distinct : c.toConstantVal.levelParams.Nodup
  type : Ex T nm k.Type c.toConstantVal.type
  value : k.Kind = 2#32 → ∃ cv v h, c = .defnInfo cv v h ∧ Ex T nm k.Value v
  operation : k.Operation ≠ 0#32 → operationName k.Operation = some (nm name)

theorem learn_good {cs : Array Constant} (g : Good nm (declares E nm) E m) {c : ConstantInfo} (there : E.find? c.name = some c) {name : W} {k : Constant} (small : cs.size < 2 ^ 31)
    (set : ∀ x, Allegro.constant { m with _constants := cs } x = if x = name then k else Allegro.constant m x) (ok : Known (table m) nm c name k) : Good nm (declares E nm) E { m with _constants := cs } := by
  have found : E.find? (nm name) = some c := by rw [ok.isName]; exact there
  have ps : (declares E nm).parameters name = c.toConstantVal.levelParams := by simp only [declares, found]; rfl
  have kz : k.Kind ≠ 0#32 := by rcases ok.kind with q | q <;> rw [q] <;> decide
  have T : table { m with _constants := cs } = table m := rfl
  refine ⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, g.someFacts, g.roomFacts, g.sizeFacts, g.facts, g.firstFact, g.someRows, g.roomRows, g.sizeRows, g.firstRow, ?_, ⟨small, fun x q => ?_, fun x q => ?_, fun x q => ?_, fun x q => ?_⟩, ?_, LevelFactsOk.grow (T := table m) (m := m) (.refl _) rfl rfl (fun x q => ?_) g.kept⟩
  · cases g.rows with
    | none a b => exact .none a b
    | values a l s b c d e => exact .values a l s b c d e
    | levels a q b c d e =>
      refine .levels a ?_ b c d e
      rw [set]; split
      · exact kz
      · exact q
  · rw [set] at q ⊢; rw [T]
    split at q
    · rename_i e; subst e; rw [ite_eq_left rfl]; exact ⟨_, ok.parameters, by rw [ps]⟩
    · rename_i e; rw [ite_eq_right e]; exact g.constants.parameters x q
  · rw [set] at q ⊢; rw [T]
    split at q
    · rename_i e; subst e; rw [ite_eq_left rfl]; exact ⟨c, _, found, ps.symm, rfl, ok.type⟩
    · rename_i e; rw [ite_eq_right e]; exact g.constants.type x q
  · rw [set] at q
    split at q
    · rename_i e; subst e; rw [ps]; exact ok.distinct
    · exact g.constants.distinct x q
  · rw [set] at q ⊢; rw [T]
    split at q
    · rename_i e; subst e; rw [ite_eq_left rfl]
      obtain ⟨cv, v, w, e, x⟩ := ok.value q
      exact ⟨cv, v, w, by rw [found, e], x⟩
    · rename_i e; rw [ite_eq_right e]; exact g.constants.value x q
  · refine ⟨g.names.type, g.names.zero, g.names.successor, g.names.isTrue, g.names.isFalse, fun x q => ?_, g.names.text⟩
    rw [set] at q ⊢
    split at q
    · rename_i e; subst e; rw [ite_eq_left rfl]; exact ⟨_, ok.operation q, rfl⟩
    · rename_i e; rw [ite_eq_right e]; exact g.names.operation x q
  · rw [set]; split
    · exact kz
    · exact q

theorem setConstant_is (m : M) (name : W) (k : Constant) (pos : 0 < name.toNat) (low : name.toNat < 2 ^ 31) (size : m._constants.size < 2 ^ 31) :
    (m.SetConstant name k).ifReturns fun r => ∃ cs, r = { m with _constants := cs } ∧ cs.size < 2 ^ 31 ∧ ∀ x, Allegro.constant { m with _constants := cs } x = if x = name then k else Allegro.constant m x := by
  have at_ : ∀ (m : M) (x : W), m._constants.size < 2 ^ 31 → Allegro.constant m x = if x.toNat < m._constants.size then m._constants.getD x.toNat noConstant else noConstant := fun m x s => by
    have : (BitVec.ofNat 32 m._constants.size).toNat = m._constants.size := by rw [BitVec.toNat_ofNat]; omega
    simp only [Allegro.constant, BitVec.ult, decide_eq_true_eq, this]
  have finish : ∀ b : Array Constant, b.size < 2 ^ 31 → (∀ x : W, (if x.toNat < b.size then b.getD x.toNat noConstant else noConstant) = Allegro.constant m x) →
      (if name.toNat < b.size then .value { m with _constants := b.setIfInBounds name.toNat k } else .throws .indexOutOfRange : Outcome M).ifReturns fun r => ∃ cs, r = { m with _constants := cs } ∧ cs.size < 2 ^ 31 ∧ ∀ x, Allegro.constant { m with _constants := cs } x = if x = name then k else Allegro.constant m x := by
    intro b s same
    refine ask (fun room => ⟨_, rfl, by simpa using s, fun x => ?_⟩) (fun _ => trivial)
    rw [at_ _ _ (by simpa using s)]
    simp only [Array.size_setIfInBounds]
    rw [getD_set _ _ _ _ _ room]
    by_cases e : x = name
    · subst e; rw [ite_eq_left room, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right e, ite_eq_right (fun q => e (BitVec.eq_of_toNat_eq q)), same]
  unfold Compiled.Diesis.Rules.Rules.SetConstant
  have rs : (BitVec.ofNat 32 m._constants.size).toNat = m._constants.size := by rw [BitVec.toNat_ofNat]; omega
  extract_lets next v1
  refine ask (fun _ => ?_) (fun ge => ?_)
  · exact finish _ size fun x => (at_ m x size).symm
  refine ask (fun lt => ?_) (fun _ => trivial)
  refine ask (fun _ => trivial) (fun neg => ?_)
  refine ask (fun _ => trivial) (fun fits => ?_)
  have ge : m._constants.size ≤ name.toNat := by rw [← rs]; exact not_slt low (by rw [rs]; exact size) ge
  have small : (name * 2#32).toNat < 2 ^ 31 := slt_zero neg
  have nl : name.toNat < 2 ^ 28 := by
    have := range32 name
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, show (268435456#32).toInt = 268435456 from rfl] at lt; omega
  have v2n : (name * 2#32).toNat = name.toNat * 2 := by rw [BitVec.toNat_mul]; simp; omega
  have sz : (Dotnet.copy m._constants (0#32).toNat (Array.replicate (name * 2#32).toNat noConstant) (0#32).toNat v1.toNat).size = (name * 2#32).toNat := by
    rw [Dotnet.size_copy _ _ _ _ _ (by simp only [v1, rs]; simp) (by simp only [v1, rs, v2n, Array.size_replicate]; simp; omega)]; simp only [Array.size_replicate]
  refine finish (Dotnet.copy m._constants (0#32).toNat (Array.replicate (name * 2#32).toNat noConstant) (0#32).toNat v1.toNat) (by rw [sz]; exact small) fun x => ?_
  rw [sz, at_ m x size]
  by_cases l : x.toNat < m._constants.size
  · rw [ite_eq_left l, ite_eq_left (by omega)]
    exact getD_copy m._constants _ noConstant _ (by simp only [v1, rs]; omega) (by simp only [v1, rs]; omega) _ (by simp only [v1, rs]; exact l)
  · rw [ite_eq_right l]
    split
    · rename_i l2
      simp only [Dotnet.copy, Array.append_eq_append, Array.getD_eq_getD_getElem?]
      have v1n : v1.toNat = m._constants.size := rs
      rw [v1n, Array.getElem?_append_right (by simp only [Array.size_extract, Array.size_replicate, BitVec.toNat_ofNat]; omega), Array.getElem?_append_right (by simp only [Array.size_extract, Array.size_replicate, BitVec.toNat_ofNat]; omega)]
      simp only [Array.getElem?_extract, Array.getElem?_replicate]
      split
      · split <;> rfl
      · rfl
    · rfl
end Allegro
