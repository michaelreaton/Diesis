-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import NewRunner
import Compiled
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner Machine ValueSet)

/-!
# What the machine has given

It takes a number of 32 bits for a value only if it stands for one: a bit says that the machine has given it.
-/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- The bit for this value is set. -/
def Marked (g : Array (BitVec 32)) (i : BitVec 32) : Prop := ∃ w, g[i.toNat / 32]? = some w ∧ w.getLsbD (i.toNat % 32) = true
theorem word_of {i : BitVec 32} (h : i.toNat < 2 ^ 31) : (i.sshiftRight' 5#32).toNat = i.toNat / 32 := by
  show (i.sshiftRight 5).toNat = _
  rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem bit_of (i : BitVec 32) : ((i &&& 31#32) &&& 31#32).toNat = i.toNat % 32 := by
  rw [BitVec.and_assoc, show (31#32 &&& 31#32) = 31#32 from by decide, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem getLsbD_set (w : BitVec 32) (k : BitVec 32) (j : Nat) (h : (w ||| (1#32 <<< k)).getLsbD j = true) : w.getLsbD j = true ∨ j = k.toNat := by
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at h
  refine h.imp id fun h => ?_
  change (1#32 <<< k.toNat).getLsbD j = true at h
  rw [BitVec.getLsbD_shiftLeft] at h
  simp at h; omega

theorem test_bit (w k : BitVec 32) (h : ¬((w >>> k) &&& 1#32) = 0#32) : w.getLsbD k.toNat = true := by
  by_cases e : w.getLsbD k.toNat = true
  · exact e
  · refine absurd ?_ h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (w >>> k.toNat &&& 1#32).getLsbD i = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases z : i = 0
    · subst z; simp at e ⊢; simp [e]
    · simp [BitVec.getLsbD_one, z]

/-- Setting one more bit. -/
theorem marked_set {g : Array (BitVec 32)} {i j : BitVec 32} (h : Marked (g.setIfInBounds (i.toNat / 32) (g.getD (i.toNat / 32) 0#32 ||| (1#32 <<< ((i &&& 31#32) &&& 31#32)))) j) : Marked g j ∨ j = i := by
  obtain ⟨w, e, b⟩ := h
  by_cases same : i.toNat / 32 = j.toNat / 32
  · by_cases inside : i.toNat / 32 < g.size
    · rw [← same, Array.getElem?_setIfInBounds_self_of_lt inside] at e
      have e := Option.some.inj e
      rw [← e] at b
      rcases getLsbD_set (g.getD (i.toNat / 32) 0#32) ((i &&& 31#32) &&& 31#32) (j.toNat % 32) b with b | b
      · exact .inl ⟨_, by rw [← same]; exact getElem?_of_getD inside 0#32, b⟩
      · rw [bit_of] at b
        exact .inr (by apply BitVec.eq_of_toNat_eq; omega)
    · exact .inl ⟨w, by rw [← same] at e; rw [← same]; rw [Array.getElem?_eq_none (by simpa using inside)] at e; exact nomatch e, b⟩
  · rw [Array.getElem?_setIfInBounds_ne same] at e
    exact .inl ⟨w, e, b⟩

/-- What a set has. -/
abbrev Has (s : ValueSet) (i : BitVec 32) : Prop := Marked s._words i

/-- After adding a number a set has nothing else that is new. -/
theorem added_ok (s : ValueSet) {i : BitVec 32} (pos : i.toNat < 2 ^ 31) : (s.Add i).ifReturns fun t => ∀ j, Has t j → Has s j ∨ j = i := by
  unfold Compiled.Diesis.Largo.ValueSet.Add
  extract_lets v1 next1 v2 v3
  let v4 : Array (BitVec 32) := Array.replicate v3.toNat 0#32
  have w : v1.toNat = i.toNat / 32 := word_of pos
  have next (g : Array (BitVec 32)) (h : ∀ j, Marked g j → Has s j) : (next1 g).ifReturns fun t => ∀ j, Has t j → Has s j ∨ j = i := by
    refine ite_ok (fun _ j has => ?_) fun _ => trivial
    simp only [Has, w] at has
    exact (marked_set has).imp (h j) id
  refine ite_ok (fun _ => next _ fun _ => id) fun _ => ?_
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine ite_ok (fun _ => trivial) fun room => next _ ?_
  have v3n : v3.toNat < 2 ^ 32 := v3.isLt
  have v4n : v4.size = v3.toNat := by simp [v4]
  have v2n : v2.toNat ≤ s._words.size := by simp only [v2, BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  have room : v2.toNat ≤ v3.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq] at room; omega
  rintro j ⟨x, e, b⟩
  have old := getD_of (d := 0#32) e
  by_cases l : j.toNat / 32 < v2.toNat
  · rw [getD_copy_inside s._words (0#32).toNat v4 (0#32).toNat v2.toNat (j.toNat / 32) 0#32 (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega) (Nat.zero_le _) (by show _ < 0 + _; omega)] at old
    refine ⟨x, ?_, b⟩
    rw [← old]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.sub_zero]; exact getElem?_of_getD (by omega) 0#32
  · rw [getD_copy_outside s._words (0#32).toNat v4 (0#32).toNat v2.toNat (j.toNat / 32) 0#32 (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; omega) (.inr (by show 0 + _ ≤ _; omega))] at old
    have : x = 0#32 := by rw [← old]; simp [v4, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    subst this; simp at b

theorem has_ok (s : ValueSet) {i : BitVec 32} (pos : i.toNat < 2 ^ 31) : (s.Has i).ifReturns fun r => r = true → Has s i := by
  unfold Compiled.Diesis.Largo.ValueSet.Has
  extract_lets v1
  refine ite_ok (fun _ => ?_) fun _ => nofun
  refine ite_ok (fun inside set => ?_) fun _ => trivial
  refine ⟨s._words.getD (i.toNat / 32) 0#32, by rw [← word_of pos]; exact getElem?_of_getD inside 0#32, ?_⟩
  have := test_bit (s._words.getD v1.toNat 0#32) ((i &&& 31#32) &&& 31#32) (by simpa using set)
  rw [bit_of] at this; rw [← word_of pos]; exact this

/-- A new set has nothing. -/
theorem new_has_nothing (n : Nat) (i : BitVec 32) : ¬Marked (Array.replicate n 0#32) i := by
  rintro ⟨w, e, bit⟩
  rw [Array.getElem?_replicate] at e
  split at e
  · cases e; simp at bit
  · cases e

/-- Everything in the set stands for a value. -/
def Marks (t : TreeTable) (s : ValueSet) : Prop := ∀ i, i.toNat < 2 ^ 31 → Has s i → ∃ v, Is t v i
theorem Marks.more {t u : TreeTable} {s : ValueSet} (h : Marks t s) (more : Grows t u) : Marks u s := fun i l m => (h i l m).imp fun _ => more.is

theorem give_ok {m : Compiled.Diesis.Largo.Machine} (marks : Marks m._runner._trees m._given) {v : Val} {i : BitVec 32} (is : Is m._runner._trees v i) :
    (m.Give i).ifReturns fun x => x.1 = i ∧ ∃ g, x.2 = { m with _given := g } ∧ Marks m._runner._trees g := by
  unfold Compiled.Diesis.Largo.Machine.Give
  refine ite_ok (fun _ => ⟨rfl, m._given, rfl, marks⟩) fun pos => ?_
  have pos : i.toNat < 2 ^ 31 := by rw [slt_zero] at pos; simpa using pos
  rw [Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (added_ok m._given pos) fun g h => ⟨rfl, g, rfl, fun j l has => ?_⟩
  rcases h j has with old | rfl
  · exact marks j l old
  · exact ⟨v, is⟩

theorem take_ok {m : Compiled.Diesis.Largo.Machine} (marks : Marks m._runner._trees m._given) (i : BitVec 32) : (m.Take i).ifReturns fun j => j = i ∧ ∃ v, Is m._runner._trees v i := by
  unfold Compiled.Diesis.Largo.Machine.Take
  extract_lets next1
  refine ite_ok (fun neg => ?_) fun pos => ?_
  · refine ite_ok (fun _ => trivial) fun small => ⟨rfl, .num (~~~i).toNat, ?_⟩
    rw [slt_zero, decide_eq_true_eq] at neg
    have big : (~~~i).toNat < 2 ^ 31 := by rw [BitVec.toNat_not]; omega
    simp only [Bool.not_eq_true', Bool.not_eq_false] at small
    rw [slt_of big (by decide), decide_eq_true_eq] at small
    have := small_is m._runner._trees (x := ~~~i) (n := (~~~i).toNat) rfl small
    rwa [BitVec.not_not] at this
  · have pos : i.toNat < 2 ^ 31 := by rw [slt_zero] at pos; simpa using pos
    rw [Outcome.bind_ifReturns]
    refine Outcome.ifReturns_mono (has_ok m._given pos) fun r has => ?_
    refine ite_ok (fun _ => trivial) fun yes => ⟨rfl, marks i pos (has (by simpa using yes))⟩
end Loop
