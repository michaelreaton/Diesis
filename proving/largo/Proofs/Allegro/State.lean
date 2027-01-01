-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Meaning
open Dotnet ConLeche ConLeche.Rules ConLeche.Expr Depth

/-!
What holds of the tables after any calls, what the methods that only read give, and what the three methods that write leave behind.
-/

namespace Allegro
open Compiled.Diesis.Rules (Row Constant)

def noRow : Row := ⟨0#32, 0#32, 0#32⟩
def noConstant : Constant := ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32⟩

def node (m : M) (t : W) : N := if t.ult m._nodeCount then m._nodes.getD t.toNat nothing else nothing
def fact (m : M) (f : W) : F := if f.ult m._factCount then m._facts.getD f.toNat noFact else noFact
def constant (m : M) (c : W) : Constant := if c.ult (BitVec.ofNat 32 m._constants.size) then m._constants.getD c.toNat noConstant else noConstant
def row (m : M) (r : W) : Row := m._rows.getD r.toNat noRow
/-- The facts that stay have negative numbers. -/
def levelFact (m : M) (f : W) : F := if (~~~f).ult m._levelFactCount then m._levelFacts.getD (~~~f).toNat noFact else noFact

/-- Which natural number a node of this kind is. -/
def big (m : M) (i : W) : BigInteger := if i.ult m._numberCount then m._numbers.getD i.toNat (BigInteger.of 0) else BigInteger.of 0
def valueOf (big : W → BigInteger) (x : N) : Nat :=
  if kind x = 9#32 then if x.Second = 0#32 then x.First.toNat else (big x.First).value.toNat else 0

def table (m : M) : Table := ⟨node m, fun t => valueOf (big m) (node m t)⟩

/-- A thing in which there are no level parameters. -/
def Plain (x : Thing) : Prop := ∀ ks us, x.withLevels ks us = x

/-- What the parts of a node say of the term. -/
structure TermOk (x : N) (e : Expr) : Prop where
  few : (loose x).toNat ≤ 2 ^ 24
  loose : ∀ k, (loose x).toNat ≤ k → e.looseBVarsBounded k = true
  small : x.Fresh.toNat < 2 ^ 31
  fresh : ∀ d, WS d e ↔ x.Fresh.toNat ≤ d
  plain : marked x = 0#32 → Plain (.term e)
  arguments : kind x = 5#32 → x.Third.toNat = e.getAppArgs.length ∧ x.Third.toNat < 2 ^ 31

/-- What a node stands for, and that its numbers are right. -/
inductive NodeOk (T : Table) (nm : W → Name) (t : W) : Prop
  | term {e} : 1 ≤ (kind (T.node t)).toNat → (kind (T.node t)).toNat ≤ 11 → Ex T nm t e → TermOk (T.node t) e → NodeOk T nm t
  | level {l} : 16 ≤ (kind (T.node t)).toNat → (kind (T.node t)).toNat ≤ 20 → Lv T nm t l → (marked (T.node t) = 0#32 → Plain (.level l)) → loose (T.node t) = 0#32 → NodeOk T nm t
  | levels {ls} : kind (T.node t) = 21#32 ∨ kind (T.node t) = 22#32 → Lvs T nm t ls → (marked (T.node t) = 0#32 → Plain (.levels ls)) → loose (T.node t) = 0#32 →
      (T.node t).Third.toNat = ls.length → ls.length < 2 ^ 31 → NodeOk T nm t
  | values {vs} : kind (T.node t) = 12#32 ∨ kind (T.node t) = 13#32 → Vals T nm t vs → (∀ v ∈ vs, v.looseBVarsBounded 0 = true) → (T.node t).Third.toNat = vs.length → vs.length < 2 ^ 31 →
      (T.node t).Fresh.toNat < 2 ^ 31 → (∀ d, (∀ v ∈ vs, WS d v) ↔ (T.node t).Fresh.toNat ≤ d) → NodeOk T nm t
  | assumes {hs} : kind (T.node t) = 23#32 ∨ kind (T.node t) = 24#32 → Assumes T nm t hs → NodeOk T nm t

theorem NodeOk.grow {T T' : Table} {nm : W → Name} {t : W} (le : T.Le T') (h : NodeOk T nm t) : NodeOk T' nm t := by
  have same : kind (T.node t) ≠ 0#32 → T'.node t = T.node t := fun k => (le t k).1
  cases h with
  | term a b e o => have s := same (by intro h; rw [h] at a; simp at a); exact .term (s ▸ a) (s ▸ b) (e.grow le) (s ▸ o)
  | level a b e o l => have s := same (by intro h; rw [h] at a; simp at a); exact .level (s ▸ a) (s ▸ b) (e.grow le) (s ▸ o) (s ▸ l)
  | levels a e o l p q => have s := same (by rcases a with a | a <;> rw [a] <;> decide); exact .levels (s ▸ a) (e.grow le) (s ▸ o) (s ▸ l) (s ▸ p) q
  | values a e c l q f w => have s := same (by rcases a with a | a <;> rw [a] <;> decide); exact .values (s ▸ a) (e.grow le) c (s ▸ l) q (s ▸ f) (s ▸ w)
  | assumes a e => have s := same (by rcases a with a | a <;> rw [a] <;> decide); exact .assumes (s ▸ a) (e.grow le)

/-- The calculation with this number, by its name. -/
def operationName (k : W) : Option Name :=
  match k with
  | 1#32 => some natAddName | 2#32 => some natSubName | 3#32 => some natMulName | 4#32 => some natPowName | 5#32 => some natBeqName | 6#32 => some natBleName
  | 7#32 => some natDivName | 8#32 => some natModName | 9#32 => some natGcdName | 10#32 => some natLandName | 11#32 => some natLorName | 12#32 => some natXorName
  | 13#32 => some natShiftLeftName | 14#32 => some natShiftRightName | _ => none

/-- What the lines of a substitution say. -/
inductive RowsOk (T : Table) (nm : W → Name) (D : Declares) (m : M) : Prop
  | none : m._session ≠ 1#32 → m._session ≠ 2#32 → RowsOk T nm D m
  | values {vs} : m._session = 1#32 → m._valueCount.toNat ≤ 2 ^ 24 → m._valueCount.toNat ≤ m._values.size → Last T nm m._valueCount.toNat m._subject vs → (∀ v ∈ vs, v.looseBVarsBounded 0 = true) →
      (∀ i (h : i < vs.length), Ex T nm (m._values.getD i 0#32) vs[i]) →
      (∀ r : W, r.toNat < m._rowCount.toNat → r = 0#32 ∨ ∃ e, Ex T nm (row m r).Term e ∧ Ex T nm (row m r).Result (e.instantiateList vs (row m r).Offset.toNat)) → RowsOk T nm D m
  | levels {us} : m._session = 2#32 → (constant m (T.node m._subject).First).Kind ≠ 0#32 → kind (T.node m._subject) = 4#32 → Lvs T nm (T.node m._subject).Second us → us.length = (D.parameters (T.node m._subject).First).length →
      (∀ r : W, r.toNat < m._rowCount.toNat → r = 0#32 ∨ ∃ x, Is T nm (row m r).Term x ∧ Is T nm (row m r).Result (x.withLevels (D.parameters (T.node m._subject).First) us)) → RowsOk T nm D m

/-- What con-leche's environment says of the constants of the machine. -/
structure ConstantsOk (T : Table) (nm : W → Name) (D : Declares) (env : Env) (m : M) : Prop where
  size : m._constants.size < 2 ^ 31
  parameters : ∀ c, (constant m c).Kind ≠ 0#32 → ∃ ls, Lvs T nm (constant m c).Levels ls ∧ ls = (D.parameters c).map .param
  /-- A constant that is declared is in the environment, with this type. -/
  type : ∀ c, (constant m c).Kind ≠ 0#32 → ∃ ci ty, env.find? (nm c) = some ci ∧ ci.toConstantVal.levelParams = D.parameters c ∧ ci.toConstantVal.type = ty ∧ Ex T nm (constant m c).Type ty
  distinct : ∀ c, (constant m c).Kind ≠ 0#32 → (D.parameters c).Nodup
  value : ∀ c, (constant m c).Kind = 2#32 → ∃ cv v h, env.find? (nm c) = some (.defnInfo cv v h) ∧ Ex T nm (constant m c).Value v

/-- The names that numbers need, and the calculations. A number that was never set is 0 and stands for nothing. -/
structure NamesOk (nm : W → Name) (env : Env) (m : M) : Prop where
  type : m._numberType ≠ 0#32 → nm m._numberType = natName ∧ natLitStored env = true
  zero : m._zeroName ≠ 0#32 → nm m._zeroName = natZeroName ∧ natLitStored env = true
  successor : m._successorName ≠ 0#32 → nm m._successorName = natSuccName ∧ natLitStored env = true
  isTrue : m._true ≠ 0#32 → nm m._true = boolTrueName
  isFalse : m._false ≠ 0#32 → nm m._false = boolFalseName
  operation : ∀ c, (constant m c).Operation ≠ 0#32 → ∃ n, operationName (constant m c).Operation = some n ∧ nm c = n
  text : m._textType ≠ 0#32 → nm m._textType = stringName ∧ strLitStored env = true ∧ strTableOk env = true

/-- A fact about the levels of a constant that stays. The constant is declared, so its parameters stay the same, too. -/
def LevelFactOk (T : Table) (nm : W → Name) (D : Declares) (m : M) (f : F) : Prop :=
  says f = 10#32 ∧ kind (T.node f.Subject) = 4#32 ∧ (constant m (T.node f.Subject).First).Kind ≠ 0#32 ∧ ∃ x us, Is T nm f.Left x ∧ Lvs T nm (T.node f.Subject).Second us ∧
    us.length = (D.parameters (T.node f.Subject).First).length ∧ Is T nm f.Right (x.withLevels (D.parameters (T.node f.Subject).First) us)

structure LevelFactsOk (T : Table) (nm : W → Name) (D : Declares) (m : M) : Prop where
  room : m._levelFactCount.toNat ≤ m._levelFacts.size
  size : m._levelFacts.size < 2 ^ 31
  right : ∀ i, i < m._levelFactCount.toNat → LevelFactOk T nm D m (m._levelFacts.getD i noFact)

/-- What holds of every table. -/
structure Good (nm : W → Name) (D : Declares) (env : Env) (m : M) : Prop where
  some : 1 ≤ m._nodeCount.toNat
  room : m._nodeCount.toNat ≤ m._nodes.size
  size : m._nodes.size < 2 ^ 31
  first : kind (node m 0#32) = 0#32
  nodes : ∀ t, kind (node m t) ≠ 0#32 → NodeOk (table m) nm t
  numbers : ∀ t, kind (node m t) = 9#32 → (node m t).Second = 0#32 ∧ (node m t).First.toNat < 2 ^ 31 ∨
    (node m t).Second ≠ 0#32 ∧ (node m t).First.toNat < m._numberCount.toNat ∧ 0 ≤ (big m (node m t).First).value
  roomNumbers : m._numberCount.toNat ≤ m._numbers.size
  sizeNumbers : m._numbers.size < 2 ^ 31
  someFacts : 1 ≤ m._factCount.toNat
  roomFacts : m._factCount.toNat ≤ m._facts.size
  sizeFacts : m._facts.size < 2 ^ 31
  facts : ∀ f, says (fact m f) ≠ 0#32 → Says (table m) nm D env (fact m f)
  firstFact : says (fact m 0#32) = 0#32
  someRows : 1 ≤ m._rowCount.toNat
  roomRows : m._rowCount.toNat ≤ m._rows.size
  sizeRows : m._rows.size < 2 ^ 31
  firstRow : (row m 0#32).Term = 0#32
  rows : RowsOk (table m) nm D m
  constants : ConstantsOk (table m) nm D env m
  names : NamesOk nm env m
  kept : LevelFactsOk (table m) nm D m

variable {nm : W → Name} {D : Declares} {env : Env} {m : M}

/-! ### Reading -/

theorem Good.term (g : Good nm D env m) (t : W) : m.Term t = .value (node m t) := by
  simp only [Compiled.Diesis.Rules.Rules.Term, node]
  split
  · rename_i h
    have := g.room
    rw [ite_eq_left (by simp only [BitVec.ult, decide_eq_true_eq] at h; omega)]; rfl
  · rfl

theorem Good.fact (g : Good nm D env m) (f : W) : m.Fact f = .value (fact m f) := by
  simp only [Compiled.Diesis.Rules.Rules.Fact, Allegro.fact]
  split
  · rename_i h
    have := g.roomFacts
    rw [ite_eq_left (by simp only [BitVec.ult, decide_eq_true_eq] at h; omega)]; rfl
  · rfl

theorem Good.levelFact (g : Good nm D env m) (f : W) : m.LevelFact f = .value (levelFact m f) := by
  simp only [Compiled.Diesis.Rules.Rules.LevelFact, Allegro.levelFact]
  split
  · rename_i h
    have := g.kept.room
    rw [ite_eq_left (by simp only [BitVec.ult, decide_eq_true_eq] at h; omega)]; rfl
  · rfl

theorem Good.constant (g : Good nm D env m) (c : W) : m.Constant c = .value (constant m c) := by
  simp only [Compiled.Diesis.Rules.Rules.Constant, Allegro.constant]
  split
  · rename_i h
    have := g.constants.size
    rw [ite_eq_left (by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega)]; rfl
  · rfl

theorem kind_is (x : N) : x.get_Kind = .value (kind x) := rfl
theorem loose_is (x : N) : x.get_Loose = .value (loose x) := rfl
theorem marked_is (x : N) : x.get_Parameters = .value (marked x) := rfl
theorem says_is (x : F) : x.get_Kind = .value (says x) := rfl
theorem number_is (x : F) : x.get_Number = .value (number x) := rfl
@[simp] theorem table_node (m : M) (t : W) : (table m).node t = node m t := rfl

/-! ### Writing -/

theorem getD_set {α : Type} (a : Array α) (i j : Nat) (x d : α) (h : i < a.size) : (a.setIfInBounds i x).getD j d = if j = i then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e, Ne.symm e]

theorem getD_copy {α : Type} (a : Array α) (n : Nat) (d : α) (c : Nat) (hc : c ≤ a.size) (hn : c ≤ n) (j : Nat) (hj : j < c) :
    (Dotnet.copy a 0 (Array.replicate n d) 0 c).getD j d = a.getD j d := by
  simp only [Dotnet.copy, Array.append_eq_append, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by simp), Array.getElem?_append_left (by simp; omega)]
  rw [show j - (Array.extract (Array.replicate n d) 0 0).size = j by simp, Array.getElem?_extract, ite_eq_left (by omega), Nat.zero_add]

/-- One more element behind the ones that count, in the same array or in one of twice the size. So all three tables of the machine grow. -/
def pushed {α β : Type} (a : Array α) (d x : α) (c : W) (make : Array α → β) : Outcome β :=
  let next (b : Array α) : Outcome β := if c.toNat < b.size then .value (make (b.setIfInBounds c.toNat x)) else .throws .indexOutOfRange
  let v1 : W := BitVec.ofNat 32 a.size
  if c = v1 then
    let v2 : W := v1 * 2#32
    if v2.slt 0#32 then .throws .overflow
    else if c.slt 0#32 then .throws .argumentOutOfRange
    else
      let v3 : Array α := Array.replicate v2.toNat d
      if v1.ult c || (BitVec.ofNat 32 v3.size).ult c then .throws .argument
      else next (Dotnet.copy a (0#32).toNat v3 (0#32).toNat c.toNat)
  else next a

theorem push_is {α β : Type} (a : Array α) (d x : α) (c : W) (make : Array α → β) (hc : c.toNat ≤ a.size) (hs : a.size < 2 ^ 31) (p : β → Prop)
    (h : ∀ b : Array α, b.size < 2 ^ 31 → c.toNat < b.size → (∀ j, j < c.toNat → b.getD j d = a.getD j d) → p (make (b.setIfInBounds c.toNat x))) :
    (pushed a d x c make).ifReturns p := by
  unfold pushed
  simp only
  split
  · split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · split
          · rename_i e o _ s r
            have small : (BitVec.ofNat 32 a.size * 2#32).toNat < 2 ^ 31 := by
              have := range32 (BitVec.ofNat 32 a.size * 2#32)
              simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero, Int.not_lt] at o
              omega
            simp only [Bool.or_eq_true, not_or, BitVec.ult, decide_eq_true_eq, Array.size_replicate, BitVec.toNat_ofNat] at s
            have many : c.toNat ≤ (BitVec.ofNat 32 a.size * 2#32).toNat := by omega
            refine h _ ?_ ?_ fun j hj => ?_
            · rw [Dotnet.size_copy _ _ _ _ _ (by simp; omega) (by simp; omega)]; simpa using small
            · exact r
            · exact getD_copy a _ d _ hc many j hj
          · trivial
  · split
    · rename_i r; exact h a hs r fun _ _ => rfl
    · trivial

theorem say_is (m : M) (info left right subject : W) :
    m.Say info left right subject = pushed m._facts noFact ⟨info, left, right, subject⟩ m._factCount fun a => (m._factCount, { m with _facts := a, _factCount := m._factCount + 1#32 }) := by
  unfold Compiled.Diesis.Rules.Rules.Say pushed Compiled.Diesis.Rules.Fact.new
  rfl

theorem addRow_is (m : M) (term offset result : W) :
    m.AddRow term offset result = pushed m._rows noRow ⟨term, offset, result⟩ m._rowCount fun a => (m._rowCount, { m with _rows := a, _rowCount := m._rowCount + 1#32 }) := by
  unfold Compiled.Diesis.Rules.Rules.AddRow pushed Compiled.Diesis.Rules.Row.new
  rfl

theorem pushNumber_is (m : M) (v : BigInteger) :
    m.Push v = pushed m._numbers (BigInteger.of 0) v m._numberCount fun a => (m._numberCount, { m with _numbers := a, _numberCount := m._numberCount + 1#32 }) := by
  unfold Compiled.Diesis.Rules.Rules.Push pushed
  rfl

theorem add_is (m : M) (k l p a b c f : W) (few : (16777216#32).slt l = false) :
    m.Add k l p a b c f = pushed m._nodes nothing ⟨(k ||| p) ||| (l <<< 6#32), a, b, c, f⟩ m._nodeCount fun q => (m._nodeCount, { m with _nodes := q, _nodeCount := m._nodeCount + 1#32 }) := by
  unfold Compiled.Diesis.Rules.Rules.Add pushed Compiled.Diesis.Rules.Node.new
  rw [few]
  rfl

end Allegro
