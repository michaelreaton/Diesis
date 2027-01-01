-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Questions
import Allegro.Mixed
import Allegro.Session
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-!
What holds of the rules and the interpreter together, and that it still holds after a call that declares nothing.

A number for a name means the name of the value that was registered for it. Numbers that are not registered yet may mean anything, so what holds, holds for every way to read them.
-/

namespace Allegro
open Compiled.Diesis.Rules (Pair Constant)
open Machine (At enc limit nameNumber)

def noPair : Pair := ⟨0#32, 0#32⟩
def pair (j : M) (p : W) : Pair := if p.ult j._pairCount then j._pairs.getD p.toNat noPair else noPair
abbrev V (j : M) := j._largo._runner._trees

/-- The names of these numbers are those that were registered. -/
def Agrees (j : M) (nm : W → Name) : Prop := ∀ k : W, k ≠ 0#32 → k.toNat < j._nameCount.toNat → At (V j) (j._names.getD k.toNat 0#32) (enc (nm k))

/-- The parameters that an environment has for the constant with this number. -/
def declares (E : Env) (nm : W → Name) : Declares := ⟨fun c => ((E.find? (nm c)).map (·.toConstantVal.levelParams)).getD []⟩

/-- What is left after `Release`. -/
def released (j : M) : M :=
  { j with _pairCount := j._pairsKept, _nodeCount := j._nodesKept, _factCount := 1#32, _numberCount := j._numbersKept, _session := 0#32, _rowCount := 1#32 }

def encThing : Thing → Machine.Val
  | .term e => enc e
  | .level l => enc l
  | .levels ls => enc ls

/-- The value and the term say the same. -/
def PairOk (T : Table) (nm : W → Name) (N : Compiled.Diesis.Largo.TreeTable) (p : Pair) : Prop := ∃ x, Is T nm p.Term x ∧ At N p.Value (encThing x)

/-- What the rules keep of a constant to read more of it: its value in the environment, and the projections of a structure if somebody has shown them. -/
structure ShapeOk (E : Env) (N : Compiled.Diesis.Largo.TreeTable) (n : Name) (k : Constant) : Prop where
  all : ∃ ci, E.find? n = some ci ∧ At N k.All (enc ci)
  projections : k.Projections.slt 0#32 = false → ∃ tbl, E.findTable? n = some tbl ∧ At N k.Projections (enc tbl)

structure Joined (E : Env) (j : M) : Prop where
  largo : Machine.Good j._largo
  environment : At (V j) j._largo._environment (enc E)
  run : ∃ pins ds, MixedRun limit pins ds E ∧ (j._largo._pins ≠ 0#32 → At (V j) j._largo._pins (enc pins)) ∧ (j._largo._pins = 0#32 → ds = [])
  someNames : 1 ≤ j._nameCount.toNat
  roomNames : j._nameCount.toNat ≤ j._names.size
  sizeNames : j._names.size < 2 ^ 31
  named : ∀ k : W, k ≠ 0#32 → k.toNat < j._nameCount.toNat → ∃ n : Name, At (V j) (j._names.getD k.toNat 0#32) (enc n)
  roomPairs : j._pairCount.toNat ≤ j._pairs.size
  sizePairs : j._pairs.size < 2 ^ 31
  keptPairs : j._pairsKept.toNat ≤ j._pairCount.toNat
  keptNodes : j._nodesKept.toNat ≤ j._nodeCount.toNat
  keptNumbers : j._numbersKept.toNat ≤ j._numberCount.toNat
  /-- A pair that stays is about a term that stays. -/
  keptTerms : ∀ p : W, p.toNat < j._pairsKept.toNat → (j._pairs.getD p.toNat noPair).Term.toNat < j._nodesKept.toNat
  unread : j._unread.slt 0#32 = true ∨ ∃ cs : List ConstantInfo, At (V j) j._unread (enc cs) ∧ cs <:+ E.consts
  good : ∀ nm, Agrees j nm → Good nm (declares E nm) E j
  goodReleased : ∀ nm, Agrees j nm → Good nm (declares E nm) E (released j)
  pairs : ∀ nm, Agrees j nm → ∀ p : W, (pair j p).Term ≠ 0#32 → PairOk (table j) nm (V j) (pair j p)
  shapes : ∀ nm, Agrees j nm → ∀ c, (constant j c).Kind ≠ 0#32 → ShapeOk E (V j) (nm c) (constant j c)

variable {E E' : Env} {j : M} {nm : W → Name} {D : Declares} {env : Env}

theorem Joined.names (h : Joined E j) : ∃ nm, Agrees j nm := by
  classical
  refine ⟨fun k => if q : k ≠ 0#32 ∧ k.toNat < j._nameCount.toNat then (h.named k q.1 q.2).choose else .anonymous, fun k z l => ?_⟩
  dsimp only
  rw [dite_eq_left ⟨z, l⟩]
  exact (h.named k z l).choose_spec

/-! ### Things that stand for the same -/

theorem Ex.range {T : Table} {t : W} {e : Expr} (h : Ex T nm t e) : 1 ≤ (kind (T.node t)).toNat ∧ (kind (T.node t)).toNat ≤ 11 := by cases h <;> simp_all
theorem Lv.range {T : Table} {t : W} {l : Level} (h : Lv T nm t l) : 16 ≤ (kind (T.node t)).toNat ∧ (kind (T.node t)).toNat ≤ 20 := by cases h <;> simp_all
theorem Lvs.range {T : Table} {t : W} {l : List Level} (h : Lvs T nm t l) : kind (T.node t) = 21#32 ∨ kind (T.node t) = 22#32 := by cases h <;> simp_all

theorem Is.kind {T : Table} {t : W} {x : Thing} (h : Is T nm t x) : kind (T.node t) ≠ 0#32 := by
  intro z
  cases x with
  | term => have := Ex.range h; rw [z] at this; simp at this
  | level => have := Lv.range h; rw [z] at this; simp at this
  | levels => rcases Lvs.range h with q | q <;> rw [z] at q <;> simp at q

/-- What a term means in the larger table, it means already in the smaller one, if it is there. -/
theorem Is.back {a b : M} (g : Good nm D env a) (le : (table a).Le (table b)) {t : W} {x : Thing} (h : Is (table b) nm t x) (k : Allegro.kind (node a t) ≠ 0#32) : Is (table a) nm t x := by
  have same : node b t = node a t := (le t k).1
  cases x with
  | term e =>
    have r := Ex.range h
    simp only [table_node, same] at r
    obtain ⟨e', x', _⟩ := g.isTerm r
    cases Ex.one h (x'.grow le); exact x'
  | level l =>
    have r := Lv.range h
    simp only [table_node, same] at r
    obtain ⟨e', x', _⟩ := g.isLevel r
    cases Lv.one h (x'.grow le); exact x'
  | levels l =>
    have r := Lvs.range h
    simp only [table_node, same] at r
    obtain ⟨e', x', _⟩ := g.isLevels r
    cases Lvs.one h (x'.grow le); exact x'

/-! ### Tables that have the same in them -/

/-- All that the invariant of the rules looks at. -/
def core (m : M) :=
  (m._nodes, m._nodeCount, m._facts, m._factCount, m._numbers, m._numberCount, m._constants, m._session, m._subject, m._valueCount, m._values, m._rows, m._rowCount, m._numberType, m._zeroName, m._successorName, m._true, m._false, m._textType, m._levelFacts, m._levelFactCount)

theorem table_core {a b : M} (h : core b = core a) : table b = table a := by
  simp only [core, Prod.mk.injEq] at h
  obtain ⟨e1, e2, _, _, e3, e4, _⟩ := h
  have n : node b = node a := by funext t; simp only [node, e1, e2]
  have v : big b = big a := by funext t; simp only [big, e3, e4]
  simp only [table, n, v]

theorem Good.sameCore {a b : M} (g : Good nm D env a) (h : core b = core a) : Good nm D env b := by
  have T := table_core h
  simp only [core, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21⟩ := h
  have n : ∀ t, node b t = node a t := fun t => by simp only [node, e1, e2]
  have v : ∀ t, big b t = big a t := fun t => by simp only [big, e5, e6]
  have f : ∀ t, Allegro.fact b t = Allegro.fact a t := fun t => by simp only [Allegro.fact, e3, e4]
  have c : ∀ t, Allegro.constant b t = Allegro.constant a t := fun t => by simp only [Allegro.constant, e7]
  have r : ∀ t, row b t = row a t := fun t => by simp only [row, e12]
  refine ⟨e2 ▸ g.some, by rw [e2, e1]; exact g.room, e1 ▸ g.size, by rw [n]; exact g.first, fun t k => ?_, fun t k => ?_, by rw [e6, e5]; exact g.roomNumbers, e5 ▸ g.sizeNumbers, e4 ▸ g.someFacts, by rw [e4, e3]; exact g.roomFacts,
    e3 ▸ g.sizeFacts, fun t k => ?_, by rw [f]; exact g.firstFact, e13 ▸ g.someRows, by rw [e13, e12]; exact g.roomRows, e12 ▸ g.sizeRows, by rw [r]; exact g.firstRow, ?_, ?_, ?_, by rw [T]; exact g.kept.grow (.refl _) e20 e21 fun x k => by rw [c]; exact k⟩
  · rw [T]; exact g.nodes t (n t ▸ k)
  · rw [n] at k ⊢; rw [v, e6]; exact g.numbers t k
  · rw [f] at k ⊢; rw [T]; exact g.facts t k
  · rw [T]; exact g.rows.grow (.refl _) e8 e9 e10 e11 e12 e13 e7
  · rw [T]; exact g.constants.grow (.refl _) e7
  · refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun x k => ?_, fun k => ?_⟩
    · rw [e14] at k ⊢; exact g.names.type k
    · rw [e15] at k ⊢; exact g.names.zero k
    · rw [e16] at k ⊢; exact g.names.successor k
    · rw [e17] at k ⊢; exact g.names.isTrue k
    · rw [e18] at k ⊢; exact g.names.isFalse k
    · rw [c] at k ⊢; exact g.names.operation x k
    · rw [e19] at k ⊢; exact g.names.text k

theorem not_zero {k : W} (h : k ≠ 0#32) : k.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq (by simpa using z))
theorem constant_same {a b : M} (h : b._constants = a._constants) (t : W) : Allegro.constant b t = Allegro.constant a t := by simp only [Allegro.constant, h]
theorem node_if (m : M) (t : W) : node m t = if t.toNat < m._nodeCount.toNat then m._nodes.getD t.toNat nothing else nothing := by simp only [node, BitVec.ult, decide_eq_true_eq]
theorem big_if (m : M) (t : W) : big m t = if t.toNat < m._numberCount.toNat then m._numbers.getD t.toNat (BigInteger.of 0) else BigInteger.of 0 := by simp only [big, BitVec.ult, decide_eq_true_eq]
theorem fact_if (m : M) (t : W) : Allegro.fact m t = if t.toNat < m._factCount.toNat then m._facts.getD t.toNat noFact else noFact := by simp only [Allegro.fact, BitVec.ult, decide_eq_true_eq]
theorem pair_if (m : M) (t : W) : pair m t = if t.toNat < m._pairCount.toNat then m._pairs.getD t.toNat noPair else noPair := by simp only [pair, BitVec.ult, decide_eq_true_eq]
theorem released_node_if (t : W) : node (released j) t = if t.toNat < j._nodesKept.toNat then j._nodes.getD t.toNat nothing else nothing := node_if (released j) t
theorem released_big_if (t : W) : big (released j) t = if t.toNat < j._numbersKept.toNat then j._numbers.getD t.toNat (BigInteger.of 0) else BigInteger.of 0 := big_if (released j) t

/-- The numbers that stay mean what they did. -/
theorem released_node (kept : j._nodesKept.toNat ≤ j._nodeCount.toNat) {t : W} (h : t.toNat < j._nodesKept.toNat) : node (released j) t = node j t := by
  rw [released_node_if, node_if, ite_eq_left h, ite_eq_left (by omega)]
theorem released_none {t : W} (h : ¬t.toNat < j._nodesKept.toNat) : node (released j) t = nothing := by
  rw [released_node_if, ite_eq_right h]
theorem released_big (kept : j._numbersKept.toNat ≤ j._numberCount.toNat) {t : W} (h : t.toNat < j._numbersKept.toNat) : big (released j) t = big j t := by
  rw [released_big_if, big_if, ite_eq_left h, ite_eq_left (by omega)]

theorem released_le (g : Good nm D env (released j)) (kept : j._nodesKept.toNat ≤ j._nodeCount.toNat) (kept' : j._numbersKept.toNat ≤ j._numberCount.toNat) : (table (released j)).Le (table j) := by
  intro t k
  by_cases h : t.toNat < j._nodesKept.toNat
  · have n := released_node kept h
    refine ⟨n.symm, ?_⟩
    simp only [table, valueOf]
    rw [← n]
    split
    · rename_i nine
      split
      · rfl
      · rename_i z
        rcases g.numbers t nine with q | q
        · exact absurd q.1 z
        · rw [released_big kept' q.2.1]
    · rfl
  · exact absurd (by rw [table_node, released_none h]; rfl) k

/-- What was good to be kept is good to be kept after more has been added. -/
theorem Good.laterReleased {j' : M} (g : Good nm D env (released j)) (g' : Good nm D env j') (kn : j._nodesKept.toNat ≤ j._nodeCount.toNat) (kv : j._numbersKept.toNat ≤ j._numberCount.toNat) (s : setup j' = setup j)
    (nodes : ∀ i, i < j._nodeCount.toNat → j'._nodes.getD i nothing = j._nodes.getD i nothing) (values : ∀ i, i < j._numberCount.toNat → j'._numbers.getD i (BigInteger.of 0) = j._numbers.getD i (BigInteger.of 0))
    (more : j._nodeCount.toNat ≤ j'._nodeCount.toNat) (more' : j._numberCount.toNat ≤ j'._numberCount.toNat) : Good nm D env (released j') := by
  simp only [setup, Prod.mk.injEq] at s
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, _, _, _, _, _, _, _, s9, s10, s11⟩ := s
  have n : ∀ t, node (released j') t = node (released j) t := fun t => by
    rw [released_node_if, released_node_if, s7]
    split
    · exact nodes _ (by omega)
    · rfl
  have v : ∀ t, big (released j') t = big (released j) t := fun t => by
    rw [released_big_if, released_big_if, s8]
    split
    · exact values _ (by omega)
    · rfl
  have T : table (released j') = table (released j) := by
    have n' : node (released j') = node (released j) := funext n
    have v' : big (released j') = big (released j) := funext v
    simp only [table, n', v']
  have c : ∀ t, Allegro.constant (released j') t = Allegro.constant (released j) t := constant_same (a := released j) (b := released j') s1
  have f : Allegro.fact (released j') 0#32 = Allegro.fact j' 0#32 := by
    have := g'.someFacts
    rw [fact_if, fact_if, ite_eq_left (show (0#32).toNat < (released j')._factCount.toNat from Nat.zero_lt_one), ite_eq_left (show (0#32).toNat < _ from this)]; rfl
  refine ⟨by have := g.some; simpa only [released, s7] using this, ?_, g'.size, by rw [n]; exact g.first, fun t k => ?_, fun t k => ?_, ?_, g'.sizeNumbers, Nat.le_refl 1, Nat.le_trans g'.someFacts g'.roomFacts, g'.sizeFacts, fun t k => ?_,
    by rw [f]; exact g'.firstFact, Nat.le_refl 1, Nat.le_trans g'.someRows g'.roomRows, g'.sizeRows, g'.firstRow, .none (show 0#32 ≠ 1#32 by decide) (show 0#32 ≠ 2#32 by decide), ?_, ?_, by rw [T]; exact LevelFactsOk.grow (m := released j) (m' := released j') (.refl _) s10 s11 (fun x k => by rw [c]; exact k) g.kept⟩
  · have := g'.room; simp only [released, s7]; omega
  · rw [T]; exact g.nodes t (n t ▸ k)
  · rw [n] at k ⊢; rw [v]
    have := g.numbers t k
    simpa only [released, s8] using this
  · have := g'.roomNumbers; simp only [released, s8]; omega
  · by_cases z : t = 0#32
    · subst z; rw [f] at k; exact absurd g'.firstFact k
    · have : Allegro.fact (released j') t = noFact := by
        rw [fact_if]; exact ite_eq_right fun q => not_zero z (Nat.lt_one_iff.mp q)
      rw [this] at k; exact absurd rfl k
  · rw [T]; exact g.constants.grow (.refl _) (by simp only [released, s1])
  · refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun x k => ?_, fun k => ?_⟩
    · simp only [released, s2] at k ⊢; exact g.names.type k
    · simp only [released, s3] at k ⊢; exact g.names.zero k
    · simp only [released, s4] at k ⊢; exact g.names.successor k
    · simp only [released, s5] at k ⊢; exact g.names.isTrue k
    · simp only [released, s6] at k ⊢; exact g.names.isFalse k
    · rw [c] at k ⊢; exact g.names.operation x k
    · simp only [released, s9] at k ⊢; exact g.names.text k

/-- **After a rule everything still holds.** A rule keeps what holds for each way to read the names. -/
theorem Joined.kept {j' : M} (h : Joined E j) (k : ∀ nm, Agrees j nm → Kept nm (declares E nm) E j j') : Joined E j' := by
  obtain ⟨nm0, a0⟩ := h.names
  have k0 := k nm0 a0
  have s := k0.setup
  have s' := s
  simp only [setup, Prod.mk.injEq] at s'
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, _, _⟩ := s'
  have back : ∀ nm, Agrees j' nm → Agrees j nm := fun nm a k z l => by
    have := a k z (by rw [s11]; exact l)
    simpa only [V, s9, s10] using this
  have p : ∀ x, pair j' x = pair j x := fun x => by simp only [pair, s12, s13]
  refine ⟨by rw [s9]; exact h.largo, by simp only [V, s9]; exact h.environment, by simp only [V, s9]; exact h.run, by rw [s11]; exact h.someNames, by rw [s10, s11]; exact h.roomNames, by rw [s10]; exact h.sizeNames,
    by simp only [V, s9, s10, s11]; exact h.named, by rw [s12, s13]; exact h.roomPairs, by rw [s12]; exact h.sizePairs, by rw [s13, s14]; exact h.keptPairs, by rw [s7]; exact Nat.le_trans h.keptNodes k0.count,
    by rw [s8]; exact Nat.le_trans h.keptNumbers k0.numbers, by rw [s7, s12, s14]; exact h.keptTerms, by simp only [V, s9, s15]; exact h.unread, fun nm a => (k nm (back nm a)).good, fun nm a => ?_, fun nm a x z => ?_, fun nm a c k => ?_⟩
  · have g := h.goodReleased nm (back nm a)
    exact g.laterReleased (k nm (back nm a)).good h.keptNodes h.keptNumbers s k0.nodes k0.values k0.count k0.numbers
  · rw [p] at z ⊢
    obtain ⟨y, i, v⟩ := h.pairs nm (back nm a) x z
    exact ⟨y, i.grow (k nm (back nm a)).terms, by simp only [V, s9]; exact v⟩
  · rw [constant_same s1] at k ⊢
    simp only [V, s9]; exact h.shapes nm (back nm a) c k

theorem Joined.rule {α : Type} {x : Outcome (α × M)} (h : Joined E j) (k : ∀ nm, Agrees j nm → Keeps nm (declares E nm) E j x) : x.ifReturns fun r => Joined E r.2 := by
  cases x with
  | value r => exact h.kept k
  | throws => trivial
  | unfinished => trivial

theorem Joined.agreesBack {k : Compiled.Diesis.Largo.Machine} (h : Joined E j) (more : Loop.Grows j._largo._runner._trees k._runner._trees) (a : Agrees { j with _largo := k } nm) : Agrees j nm := fun x z l => by
  obtain ⟨n, b⟩ := h.named x z l
  have := (b.grow more).same (a x z l)
  rw [Machine.enc_inj] at this
  exact this ▸ b

/-- After a step of the interpreter, too: it leaves all values, the pins and the environment as they are. -/
theorem Joined.step {k : Compiled.Diesis.Largo.Machine} (h : Joined E j) (g : Machine.Good k) (more : Machine.Grows j._largo k) : Joined E { j with _largo := k } := by
  have up : ∀ {i : W} {v : Machine.Val}, At (V j) i v → At k._runner._trees i v := fun a => a.grow more.values
  have back : ∀ nm, Agrees { j with _largo := k } nm → Agrees j nm := fun nm => h.agreesBack more.values
  obtain ⟨pins, ds, r, q, q'⟩ := h.run
  refine ⟨g, by simp only [V, more.environment]; exact up h.environment, ⟨pins, ds, r, by simp only [V, more.pins]; exact fun s => up (q s), by simp only [more.pins]; exact q'⟩, h.someNames, h.roomNames, h.sizeNames, fun x z l => (h.named x z l).imp fun _ => up,
    h.roomPairs, h.sizePairs, h.keptPairs, h.keptNodes, h.keptNumbers, h.keptTerms, h.unread.imp id fun ⟨cs, a, b⟩ => ⟨cs, up a, b⟩, fun nm a => (h.good nm (back nm a)).sameCore rfl, fun nm a => (h.goodReleased nm (back nm a)).sameCore rfl, fun nm a x z => ?_, fun nm a c k => ?_⟩
  · obtain ⟨y, i, v⟩ := h.pairs nm (back nm a) x z
    exact ⟨y, i, up v⟩
  · obtain ⟨⟨ci, p, q⟩, r⟩ := h.shapes nm (back nm a) c k
    exact ⟨⟨ci, p, up q⟩, fun s => (r s).imp fun _ ⟨p, q⟩ => ⟨p, up q⟩⟩
end Allegro
