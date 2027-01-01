-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Answers
open Dotnet
open Compiled.Diesis.Largo (TreeTable AnswerTable)

/-! What is remembered of the functions. -/
namespace Loop
open Machine (Val Prim)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Array.getD

/-! ### What is kept for a while -/


theorem place_of (f a b c : BitVec 32) : (AnswerTable.PlaceOf f a b c).ifReturns fun r => ∃ k, k < 2 ^ 18 ∧ r.toNat = k * 5 := by
  simp only [AnswerTable.PlaceOf, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (any_ifReturns _) fun _ _ => Outcome.ifReturns_mono (any_ifReturns _) fun _ _ => Outcome.ifReturns_mono (any_ifReturns _) fun h _ => ?_
  generalize h ^^^ (h >>> 15#32) = x
  have : (x &&& 262143#32).toNat < 2 ^ 18 := by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ⟨_, this, by rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat]; omega⟩

theorem recent_ok {t : TreeTable} {D : Giving} {a : AnswerTable} (good : Answers t D a) {f : BitVec 32} (small : f.toNat < 2 ^ 31) (x y z : BitVec 32) :
    (a.Recent f x y z).ifReturns fun r => r ≠ none' → Fact t D f x y z r := by
  simp only [AnswerTable.Recent, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (place_of f x y z) ?_
  rintro p ⟨k, hk, e⟩
  have p1 : (p + 1#32).toNat = k * 5 + 1 := by rw [add_small p 1 (by omega) (by decide), e]
  have p2 : (p + 2#32).toNat = k * 5 + 2 := by rw [add_small p 2 (by omega) (by decide), e]
  have p3 : (p + 3#32).toNat = k * 5 + 3 := by rw [add_small p 3 (by omega) (by decide), e]
  have p4 : (p + 4#32).toNat = k * 5 + 4 := by rw [add_small p 4 (by omega) (by decide), e]
  rw [p1, p2, p3, p4, e]
  repeat' split
  all_goals first | trivial | exact fun h => absurd rfl h | skip
  rename_i i0 e0 i1 e1 i2 e2 i3 e3 i4
  exact fun _ => good.recents k f x y z _ small (by rw [← e0]; exact getElem?_of_getD i0 _) (by rw [← e1]; exact getElem?_of_getD i1 _) (by rw [← e2]; exact getElem?_of_getD i2 _) (by rw [← e3]; exact getElem?_of_getD i3 _) (getElem?_of_getD i4 _)

theorem learnRecent_ok {t : TreeTable} {D : Giving} {a : AnswerTable} (good : Answers t D a) {f x y z v : BitVec 32} (fact : Fact t D f x y z v) :
    (a.LearnRecent f x y z v).ifReturns fun b => Answers t D b := by
  simp only [AnswerTable.LearnRecent, Outcome.bind_ifReturns]
  refine Outcome.ifReturns_mono (place_of f x y z) ?_
  rintro p ⟨k, hk, e⟩
  have p1 : (p + 1#32).toNat = k * 5 + 1 := by rw [add_small p 1 (by omega) (by decide), e]
  have p2 : (p + 2#32).toNat = k * 5 + 2 := by rw [add_small p 2 (by omega) (by decide), e]
  have p3 : (p + 3#32).toNat = k * 5 + 3 := by rw [add_small p 3 (by omega) (by decide), e]
  have p4 : (p + 4#32).toNat = k * 5 + 4 := by rw [add_small p 4 (by omega) (by decide), e]
  rw [p1, p2, p3, p4, e]
  repeat' split
  all_goals first | trivial | skip
  rename_i i0 i1 i2 i3 i4
  refine ⟨good.few, good.size, good.slots, fun j g a' b' c' d' small h0 h1 h2 h3 h4 => ?_⟩
  dsimp only at h0 h1 h2 h3 h4
  by_cases h : j = k
  · subst h
    rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt i0] at h0
    rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by simpa using i1)] at h1
    rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by simpa using i2)] at h2
    rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_self_of_lt (by simpa using i3)] at h3
    rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using i4)] at h4
    cases h1; cases h2; cases h3; cases h4
    have := inc_inj (Option.some.inj h0)
    subst this; exact fact
  · have ne (d : Nat) (c : Nat) (hd : d < 5) (hc : c < 5) : k * 5 + d ≠ j * 5 + c := by omega
    have zero (c : Nat) (hc : c < 5) : k * 5 ≠ j * 5 + c := by omega
    have go (c : Nat) (hc : c < 5) : ((((((a._recent.setIfInBounds (k * 5) (f + 1#32)).setIfInBounds (k * 5 + 1) x).setIfInBounds (k * 5 + 2) y).setIfInBounds (k * 5 + 3) z).setIfInBounds (k * 5 + 4) v))[j * 5 + c]? = a._recent[j * 5 + c]? := by
      rw [Array.getElem?_setIfInBounds_ne (ne _ _ (by decide) hc), Array.getElem?_setIfInBounds_ne (ne _ _ (by decide) hc), Array.getElem?_setIfInBounds_ne (ne _ _ (by decide) hc), Array.getElem?_setIfInBounds_ne (ne _ _ (by decide) hc), Array.getElem?_setIfInBounds_ne (zero _ hc)]
    have g0 := go 0 (by decide)
    simp only [Nat.add_zero] at g0
    rw [g0] at h0; rw [go _ (by decide)] at h1 h2 h3 h4
    exact good.recents j g a' b' c' d' small h0 h1 h2 h3 h4

theorem answers_new (t : TreeTable) (D : Giving) : AnswerTable.new.ifReturns fun a => Answers t D a := by
  refine ⟨by decide, by simp, fun k h e ne => ?_, fun k f a b c d small h0 _ _ _ _ => ?_⟩
  · simp [Array.getElem?_replicate] at e; exact absurd e.2.symm ne
  · simp [Array.getElem?_replicate] at h0
    exfalso
    have : f = 4294967295#32 := inc_inj (h0.2.symm.trans (by decide))
    subst this; revert small; decide
end Loop
