-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Session
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! The beginning and the end of a substitution. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M} {T : Table}

/-- A number and what is said come back out of the number they were packed into. -/
theorem fact_parts (k n : W) (hk : k.toNat < 32) (hn : n.toNat < 2 ^ 26 ∨ 2 ^ 32 - 2 ^ 26 ≤ n.toNat) :
    ((k ||| n <<< 5#32) &&& 31#32) = k ∧ (k ||| n <<< 5#32).sshiftRight' 5#32 = n := by
  have low : ∀ i, 5 ≤ i → k.getLsbD i = false := fun i h => by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (show 0 < 2 from Nat.two_pos) h))
  have mask : ∀ i, (31#32).getLsbD i = decide (i < 5) := fun i => by
    rw [BitVec.getLsbD, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have high : ∀ i, 26 ≤ i → i < 32 → n.getLsbD i = n.getLsbD 26 := fun i h h' => by
    rcases hn with hn | hn
    · have f : ∀ j, 26 ≤ j → n.getLsbD j = false := fun j h => by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (show 0 < 2 from Nat.two_pos) h))
      rw [f i h, f 26 (Nat.le_refl _)]
    · have f : ∀ j, 26 ≤ j → j < 32 → n.getLsbD j = true := fun j h h' => by
        have : (~~~n).getLsbD j = false := by
          rw [BitVec.getLsbD]; refine Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (show 0 < 2 from Nat.two_pos) h))
          rw [BitVec.toNat_not]; omega
        rw [BitVec.getLsbD_not] at this; simpa [h'] using this
      rw [f i h h', f 26 (Nat.le_refl _) (by decide)]
  have all : ∀ i, (k ||| n <<< 5#32).getLsbD i = (k.getLsbD i || (decide (i < 32) && !decide (i < 5) && n.getLsbD (i - 5))) := fun i => by
    rw [BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]; rfl
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, all, mask]
    by_cases h : i < 5
    · rw [decide_eq_true h]; simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_true]
    · rw [low i (by omega), decide_eq_false h, Bool.and_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have neg : (k ||| n <<< 5#32).msb = n.getLsbD 26 := by
      rw [BitVec.msb_eq_getLsbD_last, all, low _ (by decide)]; rfl
    rw [BitVec.sshiftRight_eq', BitVec.getLsbD_sshiftRight, neg, all, show (5#32).toNat = 5 from rfl, decide_eq_false (show ¬ 32 ≤ i by omega)]
    by_cases h : 5 + i < 32
    · rw [low (5 + i) (by omega), decide_eq_true h, decide_eq_false (show ¬ 5 + i < 5 by omega), show 5 + i - 5 = i by omega]; simp only [ite_eq_left h, Bool.false_or, Bool.not_false, Bool.true_and]
    · rw [ite_eq_right h, high i (by omega) hi]; rfl

theorem end_kept (g : Good nm D env m) (r : W) : Keeps nm D env m (m.End r) := by
  unfold Compiled.Diesis.Rules.Rules.End
  split
  case isFalse => exact Kept.refl g
  rename_i h
  simp only [Bool.and_eq_true, BitVec.ult, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  split
  case isFalse => trivial
  simp only [row_there]
  split
  case isFalse => exact Kept.refl g
  rename_i zero
  split
  · rename_i s
    obtain ⟨vs, v⟩ := g.values s
    have few := v.few
    have parts := fact_parts 9#32 m._valueCount (by decide) (.inl (by omega))
    refine say g _ _ _ _ fun _ => ?_
    rcases v.rows r h.1 with z | ⟨e, a, b⟩
    · exact absurd z h.2
    · rw [zero] at b
      exact .withValues (by rw [says_of]; exact parts.1) a b (by rw [number_of, parts.2]; exact v.last) rfl
  split
  · rename_i s
    obtain ⟨ks, us, v⟩ := g.levels s
    refine say g _ _ _ _ fun _ => ?_
    rcases v.rows r h.1 with z | ⟨x, a, b⟩
    · exact absurd z h.2
    · have := v.names; subst this
      exact .withLevels (by rw [says_of]; decide) v.constant v.levels v.length a b
  · exact Kept.refl g

/-- The tables stay as they are, and a new substitution begins. -/
theorem restart (g : Good nm D env m) (s u c : W) (vals : Array W) (n : W) (hn : n = 1#32) (ok : RowsOk (table m) nm D { m with _session := s, _subject := u, _valueCount := c, _values := vals, _rowCount := n }) :
    Kept nm D env m { m with _session := s, _subject := u, _valueCount := c, _values := vals, _rowCount := n } :=
  ⟨⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, g.someFacts, g.roomFacts, g.sizeFacts, g.facts, g.firstFact, by subst hn; exact Nat.le_refl 1, by subst hn; exact Nat.le_trans g.someRows g.roomRows, g.sizeRows, g.firstRow, ok,
    ⟨g.constants.size, g.constants.parameters, g.constants.type, g.constants.distinct, g.constants.value⟩, g.names.same (by rfl), LevelFactsOk.grow (T := table m) (m := m) (.refl _) rfl rfl (fun _ => id) g.kept⟩, .refl _, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem noRows {r : W} (l : r.toNat < (1#32).toNat) : r = 0#32 := BitVec.eq_of_toNat_eq (by simpa using l)

theorem Vals.values {t : W} {vs : List Expr} (h : Vals T nm t vs) : Last T nm vs.length t vs := h.last

theorem beginValues_kept (g : Good nm D env m) (t n : W) : Keeps nm D env m (m.BeginValues t n) := by
  unfold Compiled.Diesis.Rules.Rules.BeginValues
  have base := fun vals => restart g 0#32 m._subject m._valueCount vals 1#32 rfl (.none (show 0#32 ≠ 1#32 by decide) (show 0#32 ≠ 2#32 by decide))
  change (Outcome.bind (Compiled.Diesis.Rules.Rules.Term m t) _).ifReturns _
  run g
  split
  case isFalse => exact base _
  rename_i h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, BitVec.slt_eq_decide, decide_eq_false_iff_not, show (1#32).toInt = 1 from rfl, show (16777216#32).toInt = 16777216 from rfl] at h
  obtain ⟨k, pos, less, few⟩ := h
  have rn := range32 n
  have small : n.toNat ≤ 2 ^ 24 := by omega
  have walk : ∀ vals : Array W, n.toNat ≤ vals.size → Keeps nm D env m (Dotnet.loop (fun (s : BitVec 32 × Array (BitVec 32) × BitVec 32) =>
      Compiled.Diesis.Rules.Rules.BeginValues.loop1 n m._largo._runner._code m._largo._runner._starts m._largo._runner._counts m._largo._runner._remembered m._largo._runner._constants m._largo._runner._trees._cells m._largo._runner._trees._end m._largo._runner._trees._slots m._largo._runner._trees._count m._largo._runner._trees._large m._largo._runner._answers._cells m._largo._runner._answers._end m._largo._runner._answers._slots m._largo._runner._answers._count m._largo._runner._answers._recent m._largo._runner._indexed m._largo._runner._index._newest m._largo._runner._index._entries m._largo._runner._index._end m._largo._runner._stack m._largo._runner._frame m._largo._runner._top m._largo._runner._at m._largo._runner._result m._largo._given._words m._largo._environment m._largo._pins m._largo._adopted._words m._names m._nameCount m._pairs m._pairCount m._pairsKept m._unread m._nodes m._nodeCount m._nodesKept m._facts m._factCount m._levelFacts m._levelFactCount m._numbers m._numberCount m._numbersKept m._constants 0#32 m._subject m._valueCount m._rows 1#32 m._numberType m._zeroName m._successorName m._true m._textType m._false t s.1 s.2.1 s.2.2) (0#32, vals, t)) := by
    intro vals room
    refine loop_ifReturns (fun s => s.1.toNat ≤ n.toNat ∧ s.2.1.size = vals.size ∧ ∃ vs, vs.length = s.1.toNat ∧ (∀ v ∈ vs, v.looseBVarsBounded 0 = true) ∧ (∀ i (h : i < vs.length), Ex (table m) nm (s.2.1.getD i 0#32) vs[i]) ∧
      ∀ k rest, Last (table m) nm k s.2.2 rest → Last (table m) nm (vs.length + k) t (vs ++ rest)) ⟨by simp, rfl, [], rfl, by simp, by simp, fun k rest h => by simpa using h⟩ fun s h => ?_
    obtain ⟨h1, h2, vs, h3, h4, h5, h6⟩ := h
    unfold Compiled.Diesis.Rules.Rules.BeginValues.loop1
    split
    · rename_i lt
      obtain ⟨lt, up⟩ := next_nat (by omega) h1 lt
      have G := (base s.2.1).good
      change (Outcome.bind (Compiled.Diesis.Rules.Rules.Term { m with _session := 0#32, _values := s.2.1, _rowCount := 1#32 } s.2.2) _).ifReturns _
      run G
      split
      case isFalse => exact base _
      rename_i k
      simp only [Bool.or_eq_true, decide_eq_true_eq] at k
      split
      case isFalse => exact base _
      rename_i zero
      split
      case isFalse => trivial
      rename_i inside
      change kind (node m s.2.2) = 5#32 ∨ kind (node m s.2.2) = 12#32 at k
      change loose (node m (node m s.2.2).Second) = 0#32 at zero
      obtain ⟨v, x⟩ : ∃ v, Ex (table m) nm (node m s.2.2).Second v := by
        rcases k with k | k
        · obtain ⟨e, x, _⟩ := g.isTerm (t := s.2.2) (by rw [k]; decide)
          cases x with
          | app _ _ a => exact ⟨_, a⟩
          | _ => simp_all
        · obtain ⟨e, x, _⟩ := g.isValues (t := s.2.2) (.inl k)
          cases x with
          | cons _ _ a => exact ⟨_, a⟩
          | nil => simp_all
      refine ⟨by simp only [up]; omega, by simpa using h2, vs ++ [v], by simp only [up, List.length_append, h3]; rfl, ?_, ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton]
        rintro w (h | rfl)
        · exact h4 w h
        · exact (g.ok x).loose 0 (by rw [zero]; decide)
      · intro i h
        simp only [List.length_append, List.length_singleton] at h
        rw [getD_set _ _ _ _ _ inside]
        by_cases e : i = s.1.toNat
        · rw [ite_eq_left e]
          have : (vs ++ [v])[i] = v := by rw [List.getElem_append_right (by omega)]; simp
          rw [this]; exact x
        · rw [ite_eq_right e, List.getElem_append_left (by omega)]; exact h5 i (by omega)
      · intro k' rest l
        rw [List.append_assoc, List.length_append, Nat.add_assoc]
        refine h6 _ _ ?_
        rw [Nat.add_comm]; exact .succ k x l
    · rename_i lt
      have e := last_nat (by omega) h1 lt
      refine restart g 1#32 t n s.2.1 1#32 rfl (.values (vs := vs) rfl small (by simp only [h2]; exact room) ?_ h4 h5 fun r l => .inl (noRows l))
      have := h6 0 [] .zero
      simpa [h3, e] using this
  split
  · split
    · trivial
    · rename_i lt pos'
      refine walk _ ?_
      have nn := larger_nat (a := n) (b := BitVec.ofNat 32 m._values.size * 2#32) (by omega)
      rw [Array.size_replicate]
      have := slt_zero pos'
      unfold larger at this ⊢
      split at this <;> rename_i q
      · rw [ite_eq_left q]
        have := range32 (BitVec.ofNat 32 m._values.size * 2#32)
        simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at q; omega
      · rw [ite_eq_right q]; exact Nat.le_refl _
  · rename_i ge
    refine walk _ ?_
    have := range32 (BitVec.ofNat 32 m._values.size)
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat] at ge this
    have := Nat.mod_le m._values.size (2 ^ 32)
    omega

theorem beginLevels_kept (g : Good nm D env m) (t : W) : Keeps nm D env m (m.BeginLevels t) := by
  unfold Compiled.Diesis.Rules.Rules.BeginLevels
  have base := restart g 0#32 m._subject m._valueCount m._values 1#32 rfl (.none (show 0#32 ≠ 1#32 by decide) (show 0#32 ≠ 2#32 by decide))
  change (Outcome.bind (Compiled.Diesis.Rules.Rules.Term m t) _).ifReturns _
  run g
  split
  case isFalse => exact base
  rename_i k
  refine bound (hasRightLevels_is base.good _) fun b h => ?_
  cases b
  · exact base
  · obtain ⟨declared, count⟩ := h rfl
    have c : ∃ us, Lvs (table m) nm (node m t).Second us := by
      obtain ⟨e, x, _⟩ := g.isTerm (t := t) (by rw [k]; decide)
      cases x with
      | const _ l => exact ⟨_, l⟩
      | _ => simp_all
    obtain ⟨us, l⟩ := c
    exact restart g 2#32 t m._valueCount m._values 1#32 rfl (.levels (us := us) rfl declared k l (count us l) fun r l => .inl (noRows l))
end Allegro
