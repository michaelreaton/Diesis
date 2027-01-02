-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Constants
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable Runner)

/-! The loop that makes the values of the program. -/
namespace Loop
open Machine (Val)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-- What is true between two steps. -/
structure Making (r : Runner) (steps : Array (BitVec 32)) (K : List Val) (at' : BitVec 32) (made : Array (BitVec 32)) (count : BitVec 32) (constants : Array (BitVec 32)) (u : Runner) : Prop where
  same : ∃ t, u = { r with _trees := t }
  good : Good u._trees
  sizes : made.size = steps.size ∧ constants.size = steps.size
  rest : ∃ (vs : List (Option Val)) (cs : List Val), at'.toNat = 4 * vs.length ∧ at'.toNat ≤ steps.size ∧ count.toNat = cs.length ∧ cs.length ≤ vs.length ∧ Stand u._trees made vs ∧ Stand u._trees constants (cs.map some) ∧
    constantsOf ((natsOf steps).drop at'.toNat) vs cs = some K

theorem makeConstants_ok {r : Runner} (good : Good r._trees) {steps : Array (BitVec 32)} (few : steps.size < 2 ^ 30) {K : List Val} (is : constantsOf (natsOf steps) [] [] = some K) :
    (r.MakeConstants steps).ifReturns fun u => ∃ t cs, u = { r with _trees := t, _constants := cs } ∧ Good t ∧ ∀ (k : Nat) (c : BitVec 32), cs[k]? = some c → ∃ v, K[k]? = some v ∧ Is t v c := by
  unfold Runner.MakeConstants
  extract_lets v1 v2
  have vn : v1.toNat = steps.size := toNat_ofNat (by omega)
  refine ite_ok (fun _ => trivial) fun _ => ?_
  refine loop_ifReturns (fun s => Making r steps K s.1 s.2.1 s.2.2.1 s.2.2.2.1 { _code := s.2.2.2.2.1, _starts := s.2.2.2.2.2.1, _counts := s.2.2.2.2.2.2.1, _remembered := s.2.2.2.2.2.2.2.1, _constants := s.2.2.2.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 })
    ⟨⟨r._trees, rfl⟩, good, ⟨by simp [v2, vn], by simp [v2, vn]⟩, [], [], rfl, by simp, rfl, Nat.le_refl _, by intro i v h; simp at h, by intro i v h; simp at h, is⟩ ?_
  intro s ⟨⟨t, same⟩, good, ⟨size1, size2⟩, vs, cs, at', inside, counted, less, stand, stand', left⟩
  unfold Runner.MakeConstants.loop1
  extract_lets t1 a1 x1 v3 v4 v5 next1 v6 v7 v8
  let v9 : Array (BitVec 32) := Array.replicate s.2.2.1.toNat 0#32
  have at3 : v3.toNat = s.1.toNat + 3 := add_small _ 3 (by omega) (by decide)
  have at1 : v4.toNat = s.1.toNat + 1 := add_small _ 1 (by omega) (by decide)
  have at2 : v5.toNat = s.1.toNat + 2 := add_small _ 2 (by omega) (by decide)
  have at4 : (s.1 + 4#32).toNat = s.1.toNat + 4 := add_small _ 4 (by omega) (by decide)
  have sn : (BitVec.ofNat 32 steps.size).toNat = steps.size := toNat_ofNat (by omega)
  refine ite_ok (fun more => ?_) fun last => ?_
  · rw [slt_of (by omega) (by omega), decide_eq_true_eq, at3, sn] at more
    rw [natsOf_drop (i := s.1.toNat) (by omega), natsOf_drop (i := s.1.toNat + 1) (by omega), natsOf_drop (i := s.1.toNat + 1 + 1) (by omega), natsOf_drop (i := s.1.toNat + 1 + 1 + 1) (by omega)] at left
    rw [show s.1.toNat + 1 + 1 + 1 + 1 = (s.1 + 4#32).toNat by omega, show s.1.toNat + 1 + 1 + 1 = v3.toNat by omega, show s.1.toNat + 1 + 1 = v5.toNat by omega, ← at1] at left
    refine ite_ok (fun _ => ?_) fun _ => trivial
    refine ite_ok (fun _ => ?_) fun _ => trivial
    refine ite_ok (fun _ => ?_) fun _ => trivial
    simp only [constantsOf] at left
    refine ite_ok (fun five => ?_) fun other => ?_
    · have five : (steps.getD s.1.toNat 0#32).toNat = 5 := by rw [show steps.getD s.1.toNat 0#32 = 5#32 from five]; rfl
      rw [ite_eq_left five] at left
      split at left
      case h_2 => cases left
      rename_i v old
      obtain ⟨p, e1, e2⟩ := stand _ _ old
      refine ite_ok (fun _ => ?_) fun _ => trivial
      refine ite_ok (fun room => ?_) fun _ => trivial
      refine ⟨⟨t, same⟩, good, ⟨size1, by simpa using size2⟩, vs ++ [none], cs ++ [v], ?_, ?_, ?_, by simp; omega, stand.skip, ?_, left⟩
      · show (s.1 + 4#32).toNat = _; rw [at4]; simp; omega
      · show (s.1 + 4#32).toNat ≤ _; omega
      · show (s.2.2.1 + 1#32).toNat = _; rw [add_small _ 1 (by omega) (by decide)]; simp; omega
      · have := stand'.push (c := p) (v := v) (by simp; omega) e2
        rw [show s.2.1.getD v7.toNat 0#32 = p from getD_of e1, counted]
        simpa using this
    · have other : ¬(steps.getD s.1.toNat 0#32).toNat = 5 := fun e => other (BitVec.eq_of_toNat_eq e)
      rw [ite_eq_right other] at left
      split at left
      case h_2 => cases left
      rename_i v made
      refine ite_ok (fun _ => ?_) fun _ => trivial
      rw [Outcome.bind_ifReturns]
      refine Outcome.ifReturns_mono (makeConstant_ok (r := { _code := s.2.2.2.2.1, _starts := s.2.2.2.2.2.1, _counts := s.2.2.2.2.2.2.1, _remembered := s.2.2.2.2.2.2.2.1, _constants := s.2.2.2.2.2.2.2.2.1, _trees := { _cells := s.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.1, _large := s.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _answers := { _cells := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _slots := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _count := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _recent := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _indexed := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _index := { _newest := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _entries := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _end := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }, _stack := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _frame := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _top := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _at := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, _result := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }) good stand made) ?_
      rintro ⟨x, u⟩ ⟨t', rfl, m⟩
      refine ite_ok (fun room => ?_) fun _ => trivial
      have place : v8.toNat = vs.length := by
        show (s.1.sshiftRight 2).toNat = _
        rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
      refine ⟨⟨t', ?_⟩, m.good, ⟨by simpa using size1, size2⟩, vs ++ [some v], cs, ?_, ?_, counted, by simp; omega, ?_, stand'.more m.grows, left⟩
      · rw [Runner.mk.injEq] at same ⊢
        exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1, same.2.2.2.2.1, rfl, same.2.2.2.2.2.2⟩
      · show (s.1 + 4#32).toNat = _; rw [at4]; simp; omega
      · show (s.1 + 4#32).toNat ≤ _; omega
      · rw [place]; exact (stand.more m.grows).push (by omega) m.is
  · refine ite_ok (fun _ => trivial) fun _ => ?_
    refine ite_ok (fun _ => trivial) fun _ => ?_
    have K' : cs = K := by
      rw [slt_of (by omega) (by omega), decide_eq_true_eq, at3, sn] at last
      have short : ((natsOf steps).drop s.1.toNat).length ≤ 3 := by simp [natsOf]; omega
      generalize (natsOf steps).drop s.1.toNat = l at left short
      match l, short with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simpa [constantsOf] using left
      | _ :: _ :: _ :: _ :: _, h => simp at h
    subst K'
    refine ⟨_, Dotnet.copy s.2.2.2.1 (0#32).toNat v9 (0#32).toNat s.2.2.1.toNat, ?_, good, fun k c e => ?_⟩
    · rw [Runner.mk.injEq] at same ⊢
      exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1, rfl, rfl, same.2.2.2.2.2.2⟩
    · have size : (Dotnet.copy s.2.2.2.1 (0#32).toNat v9 (0#32).toNat s.2.2.1.toNat).size = cs.length := by
        rw [size_copy _ _ _ _ _ (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; simp [v9])]; simp [v9, counted]
      have l : k < cs.length := by rw [← size]; exact lt_of_some e
      obtain ⟨d, e1, e2⟩ := stand' k cs[k] (by simp [l])
      refine ⟨cs[k], by simp [l], ?_⟩
      have := getD_copy_inside s.2.2.2.1 (0#32).toNat v9 (0#32).toNat s.2.2.1.toNat k 0#32
      rw [getD_of e] at this
      have := this (by show 0 + _ ≤ _; omega) (by show 0 + _ ≤ _; simp [v9]) (Nat.zero_le _) (by show k < 0 + _; omega)
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Nat.sub_zero] at this
      rw [getD_of e1] at this
      rw [this]; exact e2
end Loop
