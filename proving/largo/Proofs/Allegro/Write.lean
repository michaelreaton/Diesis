-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.State
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-! What a new term, a new fact and a new line leave behind. -/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)
variable {nm : W → Name} {D : Declares} {env : Env} {m : M}

/-- What only the calls that declare something change. -/
def setup (m : M) := (m._constants, m._numberType, m._zeroName, m._successorName, m._true, m._false, m._nodesKept, m._numbersKept, m._largo, m._names, m._nameCount, m._pairs, m._pairCount, m._pairsKept, m._unread, m._textType, m._levelFacts, m._levelFactCount)

theorem NamesOk.same {m m' : M} (s : setup m' = setup m) (h : NamesOk nm env m) : NamesOk nm env m' := by
  simp only [setup, Prod.mk.injEq] at s
  obtain ⟨a, b, c, d, e, f, _, _, _, _, _, _, _, _, _, t, _, _⟩ := s
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x => ?_, ?_⟩
  · rw [b]; exact h.type
  · rw [c]; exact h.zero
  · rw [d]; exact h.successor
  · rw [e]; exact h.isTrue
  · rw [f]; exact h.isFalse
  · have : constant m' x = constant m x := by simp only [constant, a]
    rw [this]; exact h.operation x
  · rw [t]; exact h.text

theorem LevelFactsOk.grow {T T' : Table} (le : T.Le T') {m m' : M} (f : m'._levelFacts = m._levelFacts) (n : m'._levelFactCount = m._levelFactCount)
    (known : ∀ c, (constant m c).Kind ≠ 0#32 → (constant m' c).Kind ≠ 0#32) (h : LevelFactsOk T nm D m) : LevelFactsOk T' nm D m' := by
  refine ⟨by rw [n, f]; exact h.room, by rw [f]; exact h.size, fun i l => ?_⟩
  rw [f]
  obtain ⟨a, b, c, x, us, p, q, r, s⟩ := h.right i (n ▸ l)
  have same := le.at b (by decide)
  exact ⟨a, by rw [same]; exact b, by rw [same]; exact known _ c, x, us, p.grow le, by rw [same]; exact q.grow le, by rw [same]; exact r, by rw [same]; exact s.grow le⟩

/-- What a call leaves behind: tables in which everything holds, with all that was there, and the same constants. -/
structure Kept (nm : W → Name) (D : Declares) (env : Env) (m m' : M) : Prop where
  good : Good nm D env m'
  terms : (table m).Le (table m')
  setup : setup m' = setup m
  count : m._nodeCount.toNat ≤ m'._nodeCount.toNat
  nodes : ∀ j, j < m._nodeCount.toNat → m'._nodes.getD j nothing = m._nodes.getD j nothing
  numbers : m._numberCount.toNat ≤ m'._numberCount.toNat
  values : ∀ j, j < m._numberCount.toNat → m'._numbers.getD j (BigInteger.of 0) = m._numbers.getD j (BigInteger.of 0)

theorem Kept.refl (g : Good nm D env m) : Kept nm D env m m := ⟨g, .refl _, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
theorem Kept.trans {a b c : M} (h : Kept nm D env a b) (k : Kept nm D env b c) : Kept nm D env a c :=
  ⟨k.good, h.terms.trans k.terms, k.setup.trans h.setup, Nat.le_trans h.count k.count, fun j l => (k.nodes j (Nat.lt_of_lt_of_le l h.count)).trans (h.nodes j l),
    Nat.le_trans h.numbers k.numbers, fun j l => (k.values j (Nat.lt_of_lt_of_le l h.numbers)).trans (h.values j l)⟩
theorem Kept.constants {a b : M} (h : Kept nm D env a b) : b._constants = a._constants := congrArg (·.1) h.setup

/-! ### A fact -/

theorem say (g : Good nm D env m) (info left right subject : W) (h : says ⟨info, left, right, subject⟩ ≠ 0#32 → Says (table m) nm D env ⟨info, left, right, subject⟩) :
    (m.Say info left right subject).ifReturns fun r => Kept nm D env m r.2 := by
  rw [say_is]
  refine push_is _ _ _ _ _ g.roomFacts g.sizeFacts _ fun b small room same => ?_
  have more : (m._factCount + 1#32).toNat = m._factCount.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, by simp only [more]; omega, by simp only [more, Array.size_setIfInBounds]; omega, by simpa using small, fun f k => ?_, ?_, g.someRows, g.roomRows, g.sizeRows, g.firstRow, ?_, ?_, g.names.same (by rfl), LevelFactsOk.grow (T := table m) (m := m) (.refl _) rfl rfl (fun _ => id) g.kept⟩, .refl _, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
  · simp only [fact, BitVec.ult, more, decide_eq_true_eq] at k ⊢
    split at k
    · rename_i lt
      rw [ite_eq_left lt]
      rw [getD_set _ _ _ _ _ room] at k ⊢
      split at k
      · rename_i e; rw [ite_eq_left e]; exact h k
      · rename_i e
        rw [ite_eq_right e, same _ (by omega)]
        rw [same _ (by omega)] at k
        have := g.facts f (by simp only [fact, BitVec.ult, decide_eq_true_eq]; rw [ite_eq_left (by omega)]; exact k)
        simp only [fact, BitVec.ult, decide_eq_true_eq] at this
        rwa [ite_eq_left (by omega)] at this
    · exact absurd rfl k
  · have h0 := g.firstFact
    have s := g.someFacts
    simp only [fact, BitVec.ult, more, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod] at h0 ⊢
    rw [ite_eq_left (by omega)] at h0 ⊢
    rw [getD_set _ _ _ _ _ room, ite_eq_right (by omega), same _ (by omega)]; exact h0
  · cases g.rows with
    | none a b => exact .none a b
    | values a l s b c d e => exact .values a l s b c d e
    | levels a k b c d e => exact .levels a k b c d e
  · exact ⟨g.constants.size, g.constants.parameters, g.constants.type, g.constants.distinct, g.constants.value⟩

/-! ### A line of a substitution -/

/-- What a line has to say. -/
def LineOk (T : Table) (nm : W → Name) (D : Declares) (m : M) (x : Row) : Prop :=
  (m._session = 1#32 → ∀ vs, Last T nm m._valueCount.toNat m._subject vs → (∀ v ∈ vs, v.looseBVarsBounded 0 = true) → ∃ e, Ex T nm x.Term e ∧ Ex T nm x.Result (e.instantiateList vs x.Offset.toNat)) ∧
  (m._session = 2#32 → ∀ us, Lvs T nm (T.node m._subject).Second us → ∃ y, Is T nm x.Term y ∧ Is T nm x.Result (y.withLevels (D.parameters (T.node m._subject).First) us))

theorem addRow (g : Good nm D env m) (term offset result : W) (h : LineOk (table m) nm D m ⟨term, offset, result⟩) :
    (m.AddRow term offset result).ifReturns fun r => Kept nm D env m r.2 := by
  rw [addRow_is]
  refine push_is _ _ _ _ _ g.roomRows g.sizeRows _ fun b small room same => ?_
  have more : (m._rowCount + 1#32).toNat = m._rowCount.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have rows : ∀ r : W, r.toNat < (m._rowCount + 1#32).toNat →
      row { m with _rows := b.setIfInBounds m._rowCount.toNat ⟨term, offset, result⟩, _rowCount := m._rowCount + 1#32 } r = ⟨term, offset, result⟩ ∨
      r.toNat < m._rowCount.toNat ∧ row { m with _rows := b.setIfInBounds m._rowCount.toNat ⟨term, offset, result⟩, _rowCount := m._rowCount + 1#32 } r = row m r := by
    intro r lt
    simp only [row]
    rw [getD_set _ _ _ _ _ room]
    split
    · exact .inl rfl
    · exact .inr ⟨by omega, same _ (by omega)⟩
  refine ⟨⟨g.some, g.room, g.size, g.first, g.nodes, g.numbers, g.roomNumbers, g.sizeNumbers, g.someFacts, g.roomFacts, g.sizeFacts, g.facts, g.firstFact, by simp only [more]; omega, by simp only [more, Array.size_setIfInBounds]; omega, by simpa using small, ?_, ?_, ?_, g.names.same (by rfl), LevelFactsOk.grow (T := table m) (m := m) (.refl _) rfl rfl (fun _ => id) g.kept⟩, .refl _, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ => rfl⟩
  · have := g.someRows
    simp only [row]; rw [getD_set _ _ _ _ _ room, ite_eq_right (by simp; omega), same (0#32).toNat (show 0 < m._rowCount.toNat from this)]; exact g.firstRow
  · cases g.rows with
    | none a b => exact .none a b
    | values a l s b c d e =>
      refine .values a l s b c d fun r lt => ?_
      rcases rows r lt with q | ⟨q, q'⟩
      · rw [q]; exact .inr (h.1 a _ b c)
      · rw [q']; exact e r q
    | levels a k b c d e =>
      refine .levels a k b c d fun r lt => ?_
      rcases rows r lt with q | ⟨q, q'⟩
      · rw [q]; exact .inr (h.2 a _ c)
      · rw [q']; exact e r q
  · exact ⟨g.constants.size, g.constants.parameters, g.constants.type, g.constants.distinct, g.constants.value⟩

/-! ### A term -/

theorem RowsOk.grow {T T' : Table} (le : T.Le T') {m m' : M} (s : m'._session = m._session) (u : m'._subject = m._subject) (c : m'._valueCount = m._valueCount) (v : m'._values = m._values)
    (r : m'._rows = m._rows) (n : m'._rowCount = m._rowCount) (co : m'._constants = m._constants) (h : RowsOk T nm D m) : RowsOk T' nm D m' := by
  have same : ∀ x, row m' x = row m x := fun x => by simp only [row, r]
  cases h with
  | none a b => exact .none (s ▸ a) (s ▸ b)
  | values a z' z b w d e =>
    refine .values (s ▸ a) (c ▸ z') (by rw [c, v]; exact z) (by rw [c, u]; exact b.grow le) w (fun i h => by rw [v]; exact (d i h).grow le) fun x lt => ?_
    rw [same]
    exact (e x (n ▸ lt)).imp id fun ⟨e, p, q⟩ => ⟨e, p.grow le, q.grow le⟩
  | levels a dc b w d e =>
    have k : T'.node m._subject = T.node m._subject := le.at b (by decide)
    refine .levels (s ▸ a) (by rw [u, k]; simp only [constant, co]; exact dc) (by rw [u, k]; exact b) (by rw [u, k]; exact w.grow le) (by rw [u, k]; exact d) fun x lt => ?_
    rw [same, u, k]
    exact (e x (n ▸ lt)).imp id fun ⟨e, p, q⟩ => ⟨e, p.grow le, q.grow le⟩

theorem ConstantsOk.grow {T T' : Table} (le : T.Le T') {m m' : M} (s : m'._constants = m._constants) (h : ConstantsOk T nm D env m) : ConstantsOk T' nm D env m' := by
  have same : ∀ c, constant m' c = constant m c := fun c => by simp only [constant, s]
  refine ⟨s ▸ h.size, fun c k => ?_, fun c k => ?_, fun c k => h.distinct c (same c ▸ k), fun c k => ?_⟩ <;> rw [same] at k ⊢
  · obtain ⟨ls, a, b⟩ := h.parameters c k; exact ⟨ls, a.grow le, b⟩
  · obtain ⟨ci, ty, a, b, d, e⟩ := h.type c k; exact ⟨ci, ty, a, b, d, e.grow le⟩
  · obtain ⟨cv, v, w, a, b⟩ := h.value c k; exact ⟨cv, v, w, a, b.grow le⟩

/-- The parts of a node come back out of the number they were packed into. -/
theorem info_parts (k p l : W) (hk : k.toNat < 32) (hp : p = 0#32 ∨ p = 32#32) (hl : l.toNat ≤ 2 ^ 24) :
    (((k ||| p) ||| (l <<< 6#32)) &&& 31#32) = k ∧ (((k ||| p) ||| (l <<< 6#32)) &&& 32#32) = p ∧ ((k ||| p) ||| (l <<< 6#32)).sshiftRight' 6#32 = l := by
  have low : ∀ i, 5 ≤ i → k.getLsbD i = false := fun i h => by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (show 0 < 2 from Nat.two_pos) h))
  have high : ∀ i, 25 ≤ i → l.getLsbD i = false := fun i h => by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hl (by decide)) (Nat.pow_le_pow_right (show 0 < 2 from Nat.two_pos) h))
  have mask : ∀ i, (31#32).getLsbD i = decide (i < 5) := fun i => by
    rw [BitVec.getLsbD, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have mark : ∀ i, (32#32).getLsbD i = decide (i = 5) := fun i => by
    rw [BitVec.getLsbD, show (32#32).toNat = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
  have pbit : ∀ i, i ≠ 5 → p.getLsbD i = false := fun i h => by
    rcases hp with rfl | rfl
    · simp
    · rw [mark]; simp [h]
  have all : ∀ i, ((k ||| p) ||| (l <<< 6#32)).getLsbD i = ((k.getLsbD i || p.getLsbD i) || (decide (i < 32) && !decide (i < 6) && l.getLsbD (i - 6))) := fun i => by
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]; rfl
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, all, mask]
    by_cases h : i < 5
    · rw [pbit i (by omega), decide_eq_true h, decide_eq_true (show i < 6 by omega)]; simp only [Bool.or_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_true]
    · rw [low i (by omega), decide_eq_false h, Bool.and_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, all, mark]
    by_cases h : i = 5
    · subst h; rw [low 5 (by omega)]; simp only [Bool.false_or, show decide (5 < 6) = true from rfl, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, decide_true, Bool.and_true]
    · rw [pbit i h, decide_eq_false h, Bool.and_false]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have neg : ((k ||| p) ||| (l <<< 6#32)).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, all, low _ (by omega), pbit _ (by omega), high _ (by omega)]; rfl
    rw [BitVec.sshiftRight_eq', BitVec.getLsbD_sshiftRight, neg, all, show (6#32).toNat = 6 from rfl, decide_eq_false (show ¬ 32 ≤ i by omega)]
    by_cases h : 6 + i < 32
    · rw [low (6 + i) (by omega), pbit (6 + i) (by omega), decide_eq_true h, decide_eq_false (show ¬ 6 + i < 6 by omega), show 6 + i - 6 = i by omega]; simp only [ite_eq_left h, Bool.or_false, Bool.false_or, Bool.not_false, Bool.true_and]
    · rw [ite_eq_right h, high i (by omega)]; rfl

/-- One more large number. -/
theorem pushNumber (g : Good nm D env m) (v : BigInteger) :
    (m.Push v).ifReturns fun r => Kept nm D env m r.2 ∧ r.1.toNat < r.2._numberCount.toNat ∧ big r.2 r.1 = v := by
  rw [pushNumber_is]
  refine push_is _ _ _ _ _ g.roomNumbers g.sizeNumbers _ fun q small room old => ?_
  have one : (m._numberCount + 1#32).toNat = m._numberCount.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  generalize hm : ({ m with _numbers := q.setIfInBounds m._numberCount.toNat v, _numberCount := m._numberCount + 1#32 } : M) = m'
  have at_ : ∀ i : W, i.toNat < m._numberCount.toNat → big m' i = big m i := fun i lt => by
    subst hm; simp only [big, BitVec.ult, one, decide_eq_true_eq]
    rw [ite_eq_left (by omega), ite_eq_left lt, getD_set _ _ _ _ _ room, ite_eq_right (by omega), old _ lt]
  have nodes : ∀ t, node m' t = node m t := fun t => by subst hm; rfl
  have le : (table m).Le (table m') := fun t h => by
    refine ⟨nodes t, ?_⟩
    simp only [table, nodes, valueOf]
    split
    · rename_i nine
      split
      · rfl
      · rename_i s
        rcases g.numbers t nine with h | h
        · exact absurd h.1 s
        · rw [at_ _ h.2.1]
    · rfl
  refine ⟨⟨⟨by subst hm; exact g.some, by subst hm; exact g.room, by subst hm; exact g.size, ?_, fun t h => ?_, fun t h => ?_, ?_, ?_, ?_, ?_, ?_, fun y h => ?_, by subst hm; exact g.firstFact, ?_, ?_, ?_, ?_, ?_, ?_, g.names.same (by subst hm; rfl), g.kept.grow le (by subst hm; rfl) (by subst hm; rfl) fun _ k => by subst hm; exact k⟩, le, by subst hm; rfl,
    by subst hm; exact Nat.le_refl _, fun j l => by subst hm; rfl, by subst hm; simp only [one]; omega, fun j l => ?_⟩, by subst hm; simp only [one]; omega, ?_⟩
  · rw [nodes]; exact g.first
  · rw [nodes] at h; exact (g.nodes t h).grow le
  · rw [nodes] at h ⊢
    rcases g.numbers t h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, by subst hm; simp only [one]; omega, by rw [at_ _ h.2.1]; exact h.2.2⟩
  · subst hm; simp only [one, Array.size_setIfInBounds]; omega
  · subst hm; simpa using small
  · subst hm; exact g.someFacts
  · subst hm; exact g.roomFacts
  · subst hm; exact g.sizeFacts
  · have e : fact m' y = fact m y := by subst hm; rfl
    rw [e] at h ⊢
    exact (g.facts y h).grow le
  · subst hm; exact g.someRows
  · subst hm; exact g.roomRows
  · subst hm; exact g.sizeRows
  · subst hm; exact g.firstRow
  · exact g.rows.grow le (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl)
  · exact g.constants.grow le (by subst hm; rfl)
  · subst hm; simp only; rw [getD_set _ _ _ _ _ room, ite_eq_right (by omega), old _ l]
  · subst hm; simp only [big, BitVec.ult, one, decide_eq_true_eq]; rw [ite_eq_left (by omega), getD_set _ _ _ _ _ room, ite_eq_left rfl]

/-- What is known of the new node. -/
def Added (m' : M) (t k p l a b c f : W) (value : Nat) : Prop :=
  (kind (node m' t) = k ∧ marked (node m' t) = p ∧ loose (node m' t) = l ∧ (node m' t).First = a ∧ (node m' t).Second = b ∧ (node m' t).Third = c ∧ (node m' t).Fresh = f) ∧ (table m').value t = value

/-- A new node, whose meaning is right in a table that has it, leaves everything right. -/
theorem addNode (g : Good nm D env m) (k l p a b c f : W)
    (hk : k.toNat < 32) (hp : p = 0#32 ∨ p = 32#32) (hl : l.toNat ≤ 2 ^ 24) (value : Nat)
    (isNumber : k = 9#32 → b = 0#32 ∧ a.toNat < 2 ^ 31 ∧ value = a.toNat ∨ b ≠ 0#32 ∧ a.toNat < m._numberCount.toNat ∧ 0 ≤ (big m a).value ∧ value = (big m a).value.toNat)
    (notNumber : k ≠ 9#32 → value = 0)
    (ok : ∀ (T : Table) (t : W) (x : N), (table m).Le T → T.node t = x → T.value t = value → kind x = k → marked x = p → loose x = l → x.First = a → x.Second = b → x.Third = c → x.Fresh = f → NodeOk T nm t) :
    (m.Add k l p a b c f).ifReturns fun r => Kept nm D env m r.2 ∧ Added r.2 r.1 k p l a b c f value := by
  have parts := info_parts k p l hk hp hl
  have few : (16777216#32).slt l = false := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not]
    have := range32 l
    simp only [show (16777216#32).toInt = 16777216 from rfl]; omega
  rw [add_is _ _ _ _ _ _ _ _ few]
  refine push_is _ _ _ _ _ g.room g.size _ fun q small room old => ?_
  have one : (m._nodeCount + 1#32).toNat = m._nodeCount.toNat + 1 := by rw [BitVec.toNat_add]; simp; have := g.size; omega
  generalize hx : (⟨(k ||| p) ||| (l <<< 6#32), a, b, c, f⟩ : N) = x
  generalize hm : ({ m with _nodes := q.setIfInBounds m._nodeCount.toNat x, _nodeCount := m._nodeCount + 1#32 } : M) = m'
  have kx : kind x = k := by rw [← hx]; exact parts.1
  have at_ : ∀ t, node m' t = if t = m._nodeCount then x else node m t := by
    intro t
    subst hm
    simp only [node, BitVec.ult, one, decide_eq_true_eq]
    by_cases e : t = m._nodeCount
    · subst e; rw [ite_eq_left (by omega), ite_eq_left rfl, getD_set _ _ _ _ _ room, ite_eq_left rfl]
    · have ne : t.toNat ≠ m._nodeCount.toNat := fun h => e (BitVec.eq_of_toNat_eq h)
      rw [ite_eq_right e]
      by_cases lt : t.toNat < m._nodeCount.toNat
      · rw [ite_eq_left (by omega), ite_eq_left lt, getD_set _ _ _ _ _ room, ite_eq_right ne, old _ lt]
      · rw [ite_eq_right (by omega), ite_eq_right lt]
  have fresh : kind (node m m._nodeCount) = 0#32 := by simp [node, BitVec.ult]; rfl
  have numbers' : big m' = big m := by subst hm; rfl
  have le : (table m).Le (table m') := by
    intro t h
    have ne : t ≠ m._nodeCount := by rintro rfl; exact h fresh
    refine ⟨by simp only [table_node, at_, ite_eq_right ne], ?_⟩
    simp only [table, at_, ite_eq_right ne, numbers', valueOf]
  have was : Added m' m._nodeCount k p l a b c f value := by
    refine ⟨by rw [at_, ite_eq_left rfl]; exact ⟨kx, by rw [← hx]; exact parts.2.1, by rw [← hx]; exact parts.2.2, by rw [← hx], by rw [← hx], by rw [← hx], by rw [← hx]⟩, ?_⟩
    simp only [table, at_, ite_eq_left, numbers', valueOf, kx]
    split
    · rename_i nine
      have xa : x.First = a := by rw [← hx]
      have xb : x.Second = b := by rw [← hx]
      rw [xa, xb]
      rcases isNumber nine with h | h
      · rw [ite_eq_left h.1, h.2.2]
      · rw [ite_eq_right h.1, h.2.2.2]
    · rename_i nine; exact (notNumber nine).symm
  have new : NodeOk (table m') nm m._nodeCount := by
    obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, q8⟩ := was
    exact ok (table m') m._nodeCount _ le rfl q8 q1 q2 q3 q4 q5 q6 q7
  have sizes := g.some
  refine ⟨⟨⟨by subst hm; simp only [one]; omega, by subst hm; simp only [one, Array.size_setIfInBounds]; omega, by subst hm; simpa using small, ?_, fun t h => ?_, fun t h => ?_, by subst hm; exact g.roomNumbers, by subst hm; exact g.sizeNumbers, ?_, ?_, ?_, fun y h => ?_, by subst hm; exact g.firstFact, ?_, ?_, ?_, ?_, ?_, ?_, g.names.same (by subst hm; rfl), g.kept.grow le (by subst hm; rfl) (by subst hm; rfl) fun _ k => by subst hm; exact k⟩, le, by subst hm; rfl, by subst hm; simp only [one]; omega, fun j l => ?_, by subst hm; exact Nat.le_refl _, fun j l => by subst hm; rfl⟩, was⟩
  · rw [at_, ite_eq_right (by intro h; rw [← h] at sizes; simp at sizes)]; exact g.first
  · rw [at_] at h
    split at h
    · rename_i e; subst e; exact new
    · exact (g.nodes t h).grow le
  · rw [at_] at h ⊢
    rw [numbers', show m'._numberCount = m._numberCount by subst hm; rfl]
    split at h
    · rename_i e
      rw [ite_eq_left e, ← hx]
      rcases isNumber (kx ▸ h) with h | h
      · exact .inl ⟨h.1, h.2.1⟩
      · exact .inr ⟨h.1, h.2.1, h.2.2.1⟩
    · rename_i e
      rw [ite_eq_right e]
      exact g.numbers t h
  · subst hm; exact g.someFacts
  · subst hm; exact g.roomFacts
  · subst hm; exact g.sizeFacts
  · have e : fact m' y = fact m y := by subst hm; rfl
    rw [e] at h ⊢
    exact (g.facts y h).grow le
  · subst hm; exact g.someRows
  · subst hm; exact g.roomRows
  · subst hm; exact g.sizeRows
  · subst hm; exact g.firstRow
  · exact g.rows.grow le (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl) (by subst hm; rfl)
  · exact g.constants.grow le (by subst hm; rfl)
  · subst hm; simp only; rw [getD_set _ _ _ _ _ room, ite_eq_right (by omega), old _ l]
end Allegro

