-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetPatterns
import DotnetDecimal
import Std.Tactic.BVDecide
import Lean.Elab.Tactic

/-!
Claims about the bits of numbers, decided by a SAT solver and checked by the kernel. The solver's refutation is replayed by a checker that is proved right here, so a proof needs no axiom beside the usual ones.

A circuit gives a number to each gate. A literal is a number too: `2 * v` is the gate `v`, and `2 * v + 1` is its opposite. The gate 0 is always false, so the literal 0 is false and the literal 1 is true.
-/

namespace Dotnet.Bits
open Lean (RArray)
noncomputable section

/-- What a gate computes. -/
inductive Gate where
  /-- The bit `i` of the input `x`. -/
  | input (x i : Nat)
  | and (a b : Nat)
  | xor (a b : Nat)

theorem pick_true {α : Type} (a b : α) : (bif true then a else b) = a := rfl
theorem pick_false {α : Type} (a b : α) : (bif false then a else b) = b := rfl
theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem lt_blt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

/-- The opposite literal. -/
def no (l : Nat) : Nat := bif Nat.beq (Nat.mod l 2) 0 then Nat.succ l else Nat.pred l

/-- The value of a literal, given the values of the gates. -/
def lit (σ : Nat → Bool) (l : Nat) : Bool := σ (l / 2) ^^ Nat.beq (l % 2) 1

theorem lit_no (σ : Nat → Bool) (l : Nat) : lit σ (no l) = !lit σ l := by
  unfold no lit
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · have a : (l + 1) / 2 = l / 2 := by omega
    have b : (l + 1) % 2 = 1 := by omega
    have c : Nat.mod l 2 = 0 := h
    simp [c, h, a, b, Nat.beq]
  · have a : (l - 1) / 2 = l / 2 := by omega
    have b : (l - 1) % 2 = 0 := by omega
    have c : Nat.mod l 2 = 1 := h
    simp [c, h, a, b, Nat.beq]

def Gate.of (env : Nat → Nat → Bool) (σ : Nat → Bool) : Gate → Bool
  | input x i => env x i
  | and a b => lit σ a && lit σ b
  | xor a b => lit σ a ^^ lit σ b

/-- The values of the gates: a gate sees only the gates before it. -/
def valueFrom (env : Nat → Nat → Bool) (g : Nat → Gate) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, v => Nat.blt 0 v && (g v).of env fun w => Nat.blt w v && valueFrom env g n w

theorem valueFrom_same (env : Nat → Nat → Bool) (g : Nat → Gate) (n : Nat) : ∀ m v, v < n → v < m → valueFrom env g n v = valueFrom env g m v := by
  induction n with
  | zero => intro m v h; omega
  | succ n ih =>
    intro m v h k
    cases m with
    | zero => omega
    | succ m =>
      rw [valueFrom, valueFrom]
      have : (fun w => Nat.blt w v && valueFrom env g n w) = fun w => Nat.blt w v && valueFrom env g m w := by
        funext w
        cases lower : Nat.blt w v with
        | false => rfl
        | true =>
          have : w < v := blt_lt lower
          rw [ih m w (by omega) (by omega)]
      rw [this]

/-- The values `σ` are those of the circuit `g`. -/
structure Runs (env : Nat → Nat → Bool) (g : Nat → Gate) (σ : Nat → Bool) : Prop where
  zero : σ 0 = false
  input : ∀ v x i, 0 < v → g v = .input x i → σ v = env x i
  and : ∀ v a b, a < 2 * v → b < 2 * v → g v = .and a b → σ v = (lit σ a && lit σ b)
  xor : ∀ v a b, a < 2 * v → b < 2 * v → g v = .xor a b → σ v = (lit σ a ^^ lit σ b)

theorem runs (env : Nat → Nat → Bool) (g : Nat → Gate) : Runs env g fun v => valueFrom env g (v + 1) v := by
  have low : ∀ v a, a < 2 * v → lit (fun w => Nat.blt w v && valueFrom env g v w) a = lit (fun w => valueFrom env g (w + 1) w) a := by
    intro v a h
    have less : a / 2 < v := by omega
    have : Nat.blt (a / 2) v = true := lt_blt less
    simp only [lit, this, Bool.true_and, valueFrom_same env g v (a / 2 + 1) (a / 2) less (by omega)]
  have pos : ∀ v, 0 < v → Nat.blt 0 v = true := fun v h => lt_blt h
  refine ⟨by simp [valueFrom, Nat.blt], ?_, ?_, ?_⟩
  · intro v x i h k; simp [valueFrom, k, Gate.of, pos v h]
  · intro v a b h h' k; simp [valueFrom, k, Gate.of, pos v (by omega), low v a h, low v b h']
  · intro v a b h h' k; simp [valueFrom, k, Gate.of, pos v (by omega), low v a h, low v b h']

/-! ### Single bits -/

/-- Checks that `r` is the literal of `a && b`. -/
def andIs (g : Nat → Gate) (a b r : Nat) : Bool :=
  bif Nat.blt r 2 then
    bif Nat.beq r 0 then Nat.beq a 0 || (Nat.beq b 0 || Nat.beq a (no b)) else Nat.beq a 1 && Nat.beq b 1
  else (Nat.beq a 1 && Nat.beq r b) || ((Nat.beq b 1 && Nat.beq r a) || ((Nat.beq a b && Nat.beq r a) ||
    (Nat.beq (Nat.mod r 2) 0 && (Nat.blt a r && (Nat.blt b r &&
      Gate.rec (motive := fun _ => Bool) (fun _ _ => false) (fun c d => (Nat.beq a c && Nat.beq b d) || (Nat.beq a d && Nat.beq b c)) (fun _ _ => false) (g (Nat.div r 2)))))))

theorem lit_zero {env g σ} (h : Runs env g σ) : lit σ 0 = false := by simp [lit, h.zero, Nat.beq]
theorem lit_one {env g σ} (h : Runs env g σ) : lit σ 1 = true := by simp [lit, h.zero, Nat.beq]

theorem lit_even (σ : Nat → Bool) (r : Nat) (h : r % 2 = 0) : lit σ r = σ (r / 2) := by simp [lit, h, Nat.beq]


theorem andIs_right {env g σ} (h : Runs env g σ) {a b r : Nat} (k : andIs g a b r = true) : lit σ r = (lit σ a && lit σ b) := by
  unfold andIs at k
  cases small : Nat.blt r 2 with
  | true =>
    rw [small, pick_true] at k
    cases zero : Nat.beq r 0 with
    | true =>
      rw [zero, pick_true] at k
      have := beq_eq zero
      subst this
      rw [lit_zero h]
      simp only [Bool.or_eq_true] at k
      rcases k with k | k | k
      · rw [beq_eq k, lit_zero h]; rfl
      · rw [beq_eq k, lit_zero h, Bool.and_false]
      · rw [beq_eq k, lit_no]; cases lit σ b <;> rfl
    | false =>
      rw [zero, pick_false] at k
      simp only [Bool.and_eq_true] at k
      have : r = 1 := by
        have := blt_lt small
        have : r ≠ 0 := by intro e; subst e; exact absurd zero (by decide)
        omega
      rw [beq_eq k.1, beq_eq k.2, this, lit_one h]; rfl
  | false =>
    rw [small, pick_false] at k
    simp only [Bool.or_eq_true, Bool.and_eq_true] at k
    rcases k with k | k | k | ⟨even, la, lb, k⟩
    · rw [beq_eq k.1, beq_eq k.2, lit_one h]; rfl
    · rw [beq_eq k.1, beq_eq k.2, lit_one h, Bool.and_true]
    · rw [← beq_eq k.1, beq_eq k.2, Bool.and_self]
    · have even : r % 2 = 0 := beq_eq even
      have la := blt_lt la
      have lb := blt_lt lb
      have twice : 2 * (r / 2) = r := by omega
      rw [lit_even σ r even]
      cases e : g (Nat.div r 2) with
      | input => rw [e] at k; cases k
      | xor => rw [e] at k; cases k
      | and c d =>
        rw [e] at k
        simp only [Bool.or_eq_true, Bool.and_eq_true] at k
        rcases k with k | k
        · rw [beq_eq k.1, beq_eq k.2]
          rw [beq_eq k.1] at la; rw [beq_eq k.2] at lb
          exact h.and (r / 2) c d (by omega) (by omega) e
        · rw [beq_eq k.1, beq_eq k.2, Bool.and_comm]
          rw [beq_eq k.1] at la; rw [beq_eq k.2] at lb
          exact h.and (r / 2) c d (by omega) (by omega) e

/-- Checks that `r` is the literal of `a ^^ b`. -/
def xorIs (g : Nat → Gate) (a b r : Nat) : Bool :=
  bif Nat.blt a 2 then Nat.beq r (bif Nat.beq a 0 then b else no b)
  else bif Nat.blt b 2 then Nat.beq r (bif Nat.beq b 0 then a else no a)
  else bif Nat.blt r 2 then (bif Nat.beq r 0 then Nat.beq a b else Nat.beq a (no b))
  else Nat.blt a (Nat.mul 2 (Nat.div r 2)) && (Nat.blt b (Nat.mul 2 (Nat.div r 2)) &&
    Gate.rec (motive := fun _ => Bool) (fun _ _ => false) (fun _ _ => false) (fun c d => Nat.beq (Nat.mod (Nat.add a (Nat.add b r)) 2) 0 &&
      ((Nat.beq (Nat.mul 2 (Nat.div a 2)) c && Nat.beq (Nat.mul 2 (Nat.div b 2)) d) || (Nat.beq (Nat.mul 2 (Nat.div a 2)) d && Nat.beq (Nat.mul 2 (Nat.div b 2)) c))) (g (Nat.div r 2)))

theorem xorIs_right {env g σ} (h : Runs env g σ) {a b r : Nat} (k : xorIs g a b r = true) : lit σ r = (lit σ a ^^ lit σ b) := by
  have small : ∀ c, Nat.blt c 2 = true → Nat.beq c 0 = false → c = 1 := by
    intro c small zero
    have := blt_lt small
    have : c ≠ 0 := by intro e; subst e; exact absurd zero (by decide)
    omega
  have two : ∀ c d, Nat.beq (Nat.mul 2 (Nat.div c 2)) d = true → lit σ c = (lit σ d ^^ Nat.beq (c % 2) 1) ∧ d ≤ c := by
    intro c d e
    have e : 2 * (c / 2) = d := beq_eq e
    subst e
    have : 2 * (c / 2) / 2 = c / 2 := by omega
    have even : 2 * (c / 2) % 2 = 0 := by omega
    refine ⟨?_, by omega⟩
    rw [lit_even σ _ even, this]; rfl
  unfold xorIs at k
  cases sa : Nat.blt a 2 with
  | true =>
    rw [sa, pick_true] at k
    rw [beq_eq k]
    cases za : Nat.beq a 0 with
    | true => rw [beq_eq za, lit_zero h, pick_true, Bool.false_xor]
    | false => rw [small a sa za, lit_one h, pick_false, lit_no, Bool.true_xor]
  | false =>
  rw [sa, pick_false] at k
  cases sb : Nat.blt b 2 with
  | true =>
    rw [sb, pick_true] at k
    rw [beq_eq k]
    cases zb : Nat.beq b 0 with
    | true => rw [beq_eq zb, lit_zero h, pick_true, Bool.xor_false]
    | false => rw [small b sb zb, lit_one h, pick_false, lit_no, Bool.xor_true]
  | false =>
  rw [sb, pick_false] at k
  cases sr : Nat.blt r 2 with
  | true =>
    rw [sr, pick_true] at k
    cases zr : Nat.beq r 0 with
    | true => rw [zr, pick_true] at k; rw [beq_eq zr, beq_eq k, lit_zero h, Bool.xor_self]
    | false => rw [zr, pick_false] at k; rw [small r sr zr, beq_eq k, lit_one h, lit_no]; cases lit σ b <;> rfl
  | false =>
  rw [sr, pick_false] at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨la, lb, k⟩ := k
  have la : a < 2 * (r / 2) := blt_lt la
  have lb : b < 2 * (r / 2) := blt_lt lb
  cases e : g (Nat.div r 2) with
  | input => rw [e] at k; cases k
  | and => rw [e] at k; cases k
  | xor c d =>
    rw [e] at k
    simp only [Bool.or_eq_true, Bool.and_eq_true] at k
    obtain ⟨even, k⟩ := k
    have even : (a + (b + r)) % 2 = 0 := beq_eq even
    have signs : Nat.beq (r % 2) 1 = (Nat.beq (a % 2) 1 ^^ Nat.beq (b % 2) 1) := by
      rcases Nat.mod_two_eq_zero_or_one a with p | p <;> rcases Nat.mod_two_eq_zero_or_one b with q | q
      · have : r % 2 = 0 := by omega
        rw [p, q, this]; rfl
      · have : r % 2 = 1 := by omega
        rw [p, q, this]; rfl
      · have : r % 2 = 1 := by omega
        rw [p, q, this]; rfl
      · have : r % 2 = 0 := by omega
        rw [p, q, this]; rfl
    have whole : lit σ r = (σ (r / 2) ^^ Nat.beq (r % 2) 1) := rfl
    rw [whole, signs]
    rcases k with ⟨p, q⟩ | ⟨p, q⟩
    · have ⟨pa, pl⟩ := two _ _ p
      have ⟨qa, ql⟩ := two _ _ q
      rw [h.xor (r / 2) c d (by omega) (by omega) e, pa, qa]
      cases lit σ c <;> cases lit σ d <;> cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
    · have ⟨pa, pl⟩ := two _ _ p
      have ⟨qa, ql⟩ := two _ _ q
      rw [h.xor (r / 2) c d (by omega) (by omega) e, pa, qa]
      cases lit σ c <;> cases lit σ d <;> cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl

/-- Checks that `r` is the literal of `a || b`. -/
def orIs (g : Nat → Gate) (a b r : Nat) : Bool := andIs g (no a) (no b) (no r)

theorem orIs_right {env g σ} (h : Runs env g σ) {a b r : Nat} (k : orIs g a b r = true) : lit σ r = (lit σ a || lit σ b) := by
  have := andIs_right h k
  rw [lit_no, lit_no, lit_no] at this
  cases x : lit σ r <;> cases y : lit σ a <;> cases z : lit σ b <;> simp_all

/-- Checks that `r` is the literal of `if s then a else b`, by way of the two halves `t` and `u`. -/
def iteIs (g : Nat → Gate) (s a b t u r : Nat) : Bool := andIs g s a t && (andIs g (no s) b u && orIs g t u r)

theorem iteIs_right {env g σ} (h : Runs env g σ) {s a b t u r : Nat} (k : iteIs g s a b t u r = true) : lit σ r = bif lit σ s then lit σ a else lit σ b := by
  simp only [iteIs, Bool.and_eq_true] at k
  rw [orIs_right h k.2.2, andIs_right h k.1, andIs_right h k.2.1, lit_no]
  cases lit σ s <;> simp

/-! ### Numbers of a fixed size, as lists of literals with the lowest bit first -/

/-- The literals `ls` are the bits of `x`. -/
structure Word (σ : Nat → Bool) {w : Nat} (ls : List Nat) (x : BitVec w) : Prop where
  size : ls.length = w
  bit : ∀ i, lit σ (ls.getD i 0) = x.getLsbD i

/-- The number that literals stand for. -/
def num (σ : Nat → Bool) : List Nat → Nat
  | [] => 0
  | l :: ls => (lit σ l).toNat + 2 * num σ ls

theorem num_bit {env g σ} (h : Runs env g σ) (ls : List Nat) : ∀ i, (num σ ls).testBit i = lit σ (ls.getD i 0) := by
  induction ls with
  | nil => intro i; simp [num, lit_zero h]
  | cons l ls ih =>
    intro i
    cases i with
    | zero => cases e : lit σ l <;> simp [num, Nat.testBit_zero, e] <;> omega
    | succ i =>
      have : num σ (l :: ls) / 2 = num σ ls := by cases e : lit σ l <;> simp [num, e] <;> omega
      rw [Nat.testBit_succ, this, ih]; simp

theorem num_lt (σ : Nat → Bool) (ls : List Nat) : num σ ls < 2 ^ ls.length := by
  induction ls with
  | nil => simp [num]
  | cons l ls ih =>
    have : (lit σ l).toNat ≤ 1 := Bool.toNat_le _
    simp only [num, List.length_cons, Nat.pow_succ]; omega

theorem Word.num {env g σ} (h : Runs env g σ) {w : Nat} {ls : List Nat} {x : BitVec w} (k : Word σ ls x) : num σ ls = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [num_bit h, k.bit, BitVec.getLsbD]

theorem Word.of_num {env g σ} (h : Runs env g σ) {w : Nat} {ls : List Nat} {x : BitVec w} (size : ls.length = w) (k : Bits.num σ ls = x.toNat) : Word σ ls x :=
  ⟨size, fun i => by rw [← num_bit h, k, BitVec.getLsbD]⟩

theorem Word.cast {σ} {w : Nat} {ls ls' : List Nat} {x y : BitVec w} (k : Word σ ls x) (e : ls = ls') (f : x = y) : Word σ ls' y := by subst e; subst f; exact k

/-- Checks that `ls` are the bits of the input `x` from `i` on. -/
def inputIs (g : Nat → Gate) (x : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, l :: ls => Nat.blt 1 l && (Nat.beq (Nat.mod l 2) 0 &&
    (Gate.rec (motive := fun _ => Bool) (fun y j => Nat.beq x y && Nat.beq i j) (fun _ _ => false) (fun _ _ => false) (g (Nat.div l 2)) && inputIs g x (Nat.succ i) ls))

theorem inputIs_right {env g σ} (h : Runs env g σ) (x : Nat) (ls : List Nat) : ∀ i, inputIs g x i ls = true → ∀ j, j < ls.length → lit σ (ls.getD j 0) = env x (i + j) := by
  induction ls with
  | nil => intro i _ j k; simp at k
  | cons l ls ih =>
    intro i k j size
    simp only [inputIs, Bool.and_eq_true] at k
    obtain ⟨pos, even, k, rest⟩ := k
    cases j with
    | succ j =>
      have := ih _ rest j (by simpa using size)
      rw [show i + (j + 1) = Nat.succ i + j by omega]
      simpa using this
    | zero =>
      have pos : 1 < l := blt_lt pos
      have even : l % 2 = 0 := beq_eq even
      cases e : g (Nat.div l 2) with
      | and => rw [e] at k; cases k
      | xor => rw [e] at k; cases k
      | input y j =>
        rw [e] at k
        simp only [Bool.and_eq_true] at k
        have := h.input (l / 2) y j (by omega) e
        rw [beq_eq k.1, Nat.add_zero, beq_eq k.2]
        simpa [lit_even σ l even] using this

theorem word_input {env g σ} (h : Runs env g σ) {w : Nat} (x : BitVec w) (n : Nat) (ls : List Nat) (e : env n = x.getLsbD) (size : Nat.beq ls.length w = true) (k : inputIs g n 0 ls = true) : Word σ ls x := by
  have size := beq_eq size
  refine ⟨size, fun i => ?_⟩
  by_cases inside : i < ls.length
  · rw [inputIs_right h n ls 0 k i inside, e, Nat.zero_add]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), BitVec.getLsbD_of_ge x i (by omega)]; exact lit_zero h

theorem is_input {env g σ} (h : Runs env g σ) (x : Bool) (n l : Nat) (e : env n = fun _ => x) (k : inputIs g n 0 [l] = true) : lit σ l = x := by
  have := inputIs_right h n [l] 0 k 0 (by simp)
  rw [e] at this; simpa using this

/-- Checks that `ls` are the bits of the number `n`. -/
def constantIs : Nat → List Nat → Bool
  | n, [] => Nat.beq n 0
  | n, l :: ls => Nat.beq l (Nat.mod n 2) && constantIs (Nat.div n 2) ls

theorem constantIs_right {env g σ} (h : Runs env g σ) (ls : List Nat) : ∀ n, constantIs n ls = true → num σ ls = n := by
  induction ls with
  | nil => intro n k; exact (beq_eq k).symm
  | cons l ls ih =>
    intro n k
    simp only [constantIs, Bool.and_eq_true] at k
    have first : l = n % 2 := beq_eq k.1
    have rest : num σ ls = n / 2 := ih _ k.2
    rw [num, rest, first]
    rcases Nat.mod_two_eq_zero_or_one n with p | p
    · rw [p, lit_zero h, Bool.toNat_false]; omega
    · rw [p, lit_one h, Bool.toNat_true]; omega

theorem word_constant {env g σ} (h : Runs env g σ) {w : Nat} (x : BitVec w) (n : Nat) (ls : List Nat) (e : x.toNat = n) (size : Nat.beq ls.length w = true) (k : constantIs n ls = true) : Word σ ls x :=
  .of_num h (beq_eq size) (by rw [constantIs_right h ls n k, e])

/-- Checks literal by literal. -/
def eachIs (p : Nat → Nat → Nat → Bool) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | a :: as, b :: bs, r :: rs => p a b r && eachIs p as bs rs
  | _, _, _ => false

theorem eachIs_right (p : Nat → Nat → Nat → Bool) (as : List Nat) : ∀ bs rs, eachIs p as bs rs = true → as.length = rs.length ∧ bs.length = rs.length ∧
    ∀ i, i < rs.length → p (as.getD i 0) (bs.getD i 0) (rs.getD i 0) = true := by
  induction as with
  | nil => intro bs rs k; cases bs <;> cases rs <;> simp_all [eachIs]
  | cons a as ih =>
    intro bs rs k
    cases bs with
    | nil => simp [eachIs] at k
    | cons b bs =>
    cases rs with
    | nil => simp [eachIs] at k
    | cons r rs =>
      simp only [eachIs, Bool.and_eq_true] at k
      obtain ⟨x, y, z⟩ := ih bs rs k.2
      refine ⟨by simp [x], by simp [y], ?_⟩
      intro i size
      cases i with
      | zero => simpa using k.1
      | succ i => simpa using z i (by simpa using size)

theorem ite_true_of {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem ite_false_of {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]

theorem getD_past (ls : List Nat) (i : Nat) (h : ls.length ≤ i) : ls.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem word_and {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (rs : List Nat) (k : eachIs (andIs g) as bs rs = true) : Word σ rs (x &&& y) := by
  obtain ⟨p, q, r⟩ := eachIs_right _ as bs rs k
  refine ⟨by rw [← p, hx.size], fun i => ?_⟩
  rw [BitVec.getLsbD_and, ← hx.bit, ← hy.bit]
  by_cases inside : i < rs.length
  · exact andIs_right h (r i inside)
  · rw [getD_past rs i (by omega), getD_past as i (by omega), getD_past bs i (by omega), lit_zero h]; rfl

theorem word_or {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (rs : List Nat) (k : eachIs (orIs g) as bs rs = true) : Word σ rs (x ||| y) := by
  obtain ⟨p, q, r⟩ := eachIs_right _ as bs rs k
  refine ⟨by rw [← p, hx.size], fun i => ?_⟩
  rw [BitVec.getLsbD_or, ← hx.bit, ← hy.bit]
  by_cases inside : i < rs.length
  · exact orIs_right h (r i inside)
  · rw [getD_past rs i (by omega), getD_past as i (by omega), getD_past bs i (by omega), lit_zero h]; rfl

theorem word_xor {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (rs : List Nat) (k : eachIs (xorIs g) as bs rs = true) : Word σ rs (x ^^^ y) := by
  obtain ⟨p, q, r⟩ := eachIs_right _ as bs rs k
  refine ⟨by rw [← p, hx.size], fun i => ?_⟩
  rw [BitVec.getLsbD_xor, ← hx.bit, ← hy.bit]
  by_cases inside : i < rs.length
  · exact xorIs_right h (r i inside)
  · rw [getD_past rs i (by omega), getD_past as i (by omega), getD_past bs i (by omega), lit_zero h]; rfl

theorem word_not {env g σ} (h : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (rs : List Nat) (k : as.map no = rs) : Word σ rs (~~~x) := by
  subst k
  refine ⟨by simp [hx.size], fun i => ?_⟩
  rw [BitVec.getLsbD_not, ← hx.bit]
  by_cases inside : i < as.length
  · have : i < w := by rw [← hx.size]; exact inside
    simp [List.getD_eq_getElem?_getD, inside, lit_no, this]
  · have : ¬ i < w := by rw [← hx.size]; exact inside
    rw [getD_past _ i (by simpa using inside), lit_zero h]; simp [this]

/-- Checks `if s then a else b` for each bit; `ws` holds the two halves of each. -/
def iteWordIs (g : Nat → Gate) (s : Nat) : List Nat → List Nat → List Nat → List Nat → Bool
  | [], [], _, [] => true
  | a :: as, b :: bs, t :: u :: ws, r :: rs => iteIs g s a b t u r && iteWordIs g s as bs ws rs
  | _, _, _, _ => false

theorem iteWordIs_right {env g σ} (h : Runs env g σ) (s : Nat) (as : List Nat) : ∀ bs ws rs, iteWordIs g s as bs ws rs = true →
    as.length = rs.length ∧ bs.length = rs.length ∧ num σ rs = bif lit σ s then num σ as else num σ bs := by
  induction as with
  | nil => intro bs ws rs k; cases bs <;> cases rs <;> simp_all [iteWordIs, num]
  | cons a as ih =>
    intro bs ws rs k
    match bs, ws, rs with
    | [], _, _ => simp [iteWordIs] at k
    | _ :: _, [], _ => simp [iteWordIs] at k
    | _ :: _, [_], _ => simp [iteWordIs] at k
    | _ :: _, _ :: _ :: _, [] => simp [iteWordIs] at k
    | b :: bs, t :: u :: ws, r :: rs =>
      simp only [iteWordIs, Bool.and_eq_true] at k
      obtain ⟨p, q, e⟩ := ih bs ws rs k.2
      refine ⟨by simp [p], by simp [q], ?_⟩
      rw [num, num, num, e, iteIs_right h k.1]
      cases lit σ s <;> rfl

theorem word_ite {env g σ} (h : Runs env g σ) {w : Nat} {c : Bool} {x y : BitVec w} {s : Nat} {as bs : List Nat} (hc : lit σ s = c) (hx : Word σ as x) (hy : Word σ bs y) (ws rs : List Nat)
    (k : iteWordIs g s as bs ws rs = true) : Word σ rs (bif c then x else y) := by
  obtain ⟨p, q, e⟩ := iteWordIs_right h s as bs ws rs k
  refine .of_num h (by rw [← p, hx.size]) ?_
  rw [e, hc, hx.num h, hy.num h]; cases c <;> rfl

theorem word_append {env g σ} (_ : Runs env g σ) {v w : Nat} {x : BitVec v} {y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (rs : List Nat) (k : bs ++ as = rs) : Word σ rs (x ++ y) := by
  subst k
  refine ⟨by simp [hx.size, hy.size]; omega, fun i => ?_⟩
  rw [BitVec.getLsbD_append, ← hx.bit, ← hy.bit]
  by_cases inside : i < w
  · simp [inside, List.getD_eq_getElem?_getD, List.getElem?_append, hy.size]
  · simp [inside, List.getD_eq_getElem?_getD, List.getElem?_append, hy.size]

/-- The first `n` of these literals; where they end, false ones. -/
def firsts : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, [] => 0 :: firsts n []
  | n + 1, l :: ls => l :: firsts n ls

theorem firsts_size (n : Nat) : ∀ ls, (firsts n ls).length = n := by
  induction n with
  | zero => intro ls; rfl
  | succ n ih => intro ls; cases ls <;> simp [firsts, ih]

theorem firsts_at (n : Nat) : ∀ ls i, (firsts n ls).getD i 0 = if i < n then ls.getD i 0 else 0 := by
  induction n with
  | zero => intro ls i; simp [firsts]
  | succ n ih =>
    intro ls i
    cases ls <;> cases i <;> simp [firsts]
    · rename_i i; have := ih [] i; simp only [List.getD_eq_getElem?_getD] at this; rw [this]; simp
    · rename_i l ls i; have := ih ls i; simp only [List.getD_eq_getElem?_getD] at this; rw [this]

theorem drop_at (ls : List Nat) (s i : Nat) : (ls.drop s).getD i 0 = ls.getD (s + i) 0 := by simp [List.getD_eq_getElem?_getD]

theorem word_extract {env g σ} (h : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (s n : Nat) (rs : List Nat) (k : firsts n (as.drop s) = rs) : Word σ rs (BitVec.extractLsb' s n x) := by
  subst k
  refine ⟨firsts_size _ _, fun i => ?_⟩
  rw [BitVec.getLsbD_extractLsb', ← hx.bit, firsts_at, drop_at]
  by_cases p : i < n <;> simp [p, lit_zero h]

theorem word_wider {env g σ} (h : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (n : Nat) (rs : List Nat) (k : firsts n as = rs) : Word σ rs (BitVec.setWidth n x) := by
  subst k
  refine ⟨firsts_size _ _, fun i => ?_⟩
  rw [BitVec.getLsbD_setWidth, ← hx.bit, firsts_at]
  by_cases p : i < n <;> simp [p, lit_zero h]

theorem word_left {env g σ} (h : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (s : Nat) (rs : List Nat) (k : firsts w (List.replicate s 0 ++ as) = rs) : Word σ rs (x <<< s) := by
  subst k
  refine ⟨firsts_size _ _, fun i => ?_⟩
  rw [BitVec.getLsbD_shiftLeft, ← hx.bit, firsts_at]
  by_cases p : i < w <;> by_cases q : i < s <;> simp [p, q, lit_zero h, List.getD_eq_getElem?_getD, List.getElem?_append]

theorem word_right {env g σ} (_ : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (s : Nat) (rs : List Nat) (k : firsts w (as.drop s) = rs) : Word σ rs (x >>> s) := by
  subst k
  refine ⟨firsts_size _ _, fun i => ?_⟩
  rw [BitVec.getLsbD_ushiftRight, ← hx.bit, firsts_at, drop_at]
  by_cases p : i < w
  · simp [p]
  · simp [p]; rw [← List.getD_eq_getElem?_getD, getD_past as (s + i) (by have := hx.size; omega)]

theorem word_signed_right {env g σ} (h : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (s : Nat) (rs : List Nat)
    (k : firsts w (as.drop s ++ List.replicate w (as.getD (Nat.pred w) 0)) = rs) : Word σ rs (x.sshiftRight s) := by
  subst k
  refine ⟨firsts_size _ _, fun i => ?_⟩
  have size := hx.size
  rw [firsts_at, BitVec.getLsbD_sshiftRight]
  by_cases p : i < w
  · by_cases q : s + i < w
    · have : i < as.length - s := by omega
      have c : ¬ w ≤ i := by omega
      rw [ite_true_of p, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop, ite_true_of this, List.getElem?_drop, ← List.getD_eq_getElem?_getD, hx.bit]
      simp [c, q]
    · have a : ¬ i < as.length - s := by omega
      have b : i - (as.length - s) < w := by omega
      have c : ¬ w ≤ i := by omega
      rw [ite_true_of p, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop, ite_false_of a, List.getElem?_replicate, ite_true_of b, Option.getD_some, hx.bit]
      simp [c, q, BitVec.msb_eq_getLsbD_last]
  · simp [p, lit_zero h]

/-- Checks a sum with a carry. `ws` holds four helpers for each bit. -/
def addIs (g : Nat → Gate) : List Nat → List Nat → Nat → List Nat → List Nat → Bool
  | [], [], _, _, [] => true
  | a :: as, b :: bs, c, x :: t :: u :: d :: ws, r :: rs => xorIs g a b x && (xorIs g x c r && (andIs g a b t && (andIs g x c u && (orIs g t u d && addIs g as bs d ws rs))))
  | _, _, _, _, _ => false

theorem addIs_right {env g σ} (h : Runs env g σ) (as : List Nat) : ∀ bs c ws rs, addIs g as bs c ws rs = true →
    as.length = rs.length ∧ bs.length = rs.length ∧ num σ rs = (num σ as + num σ bs + (lit σ c).toNat) % 2 ^ rs.length := by
  induction as with
  | nil => intro bs c ws rs k; cases bs <;> cases rs <;> simp_all [addIs, num, Nat.mod_one]
  | cons a as ih =>
    intro bs c ws rs k
    match bs, ws, rs with
    | [], _, _ => simp [addIs] at k
    | _ :: _, [], _ => simp [addIs] at k
    | _ :: _, [_], _ => simp [addIs] at k
    | _ :: _, [_, _], _ => simp [addIs] at k
    | _ :: _, [_, _, _], _ => simp [addIs] at k
    | _ :: _, _ :: _ :: _ :: _ :: _, [] => simp [addIs] at k
    | b :: bs, x :: t :: u :: d :: ws, r :: rs =>
      simp only [addIs, Bool.and_eq_true] at k
      obtain ⟨kx, kr, kt, ku, kd, k⟩ := k
      obtain ⟨p, q, e⟩ := ih bs d ws rs k
      refine ⟨by simp [p], by simp [q], ?_⟩
      have carry : lit σ d = ((lit σ a && lit σ b) || ((lit σ a ^^ lit σ b) && lit σ c)) := by
        rw [orIs_right h kd, andIs_right h kt, andIs_right h ku, xorIs_right h kx]
      have sum : lit σ r = ((lit σ a ^^ lit σ b) ^^ lit σ c) := by rw [xorIs_right h kr, xorIs_right h kx]
      have whole : num σ (a :: as) + num σ (b :: bs) + (lit σ c).toNat = (lit σ r).toNat + 2 * (num σ as + num σ bs + (lit σ d).toNat) := by
        rw [num, num, sum, carry]
        cases lit σ a <;> cases lit σ b <;> cases lit σ c <;> simp <;> omega
      rw [whole, num, e, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mod_mul]
      have small : (lit σ r).toNat < 2 := Bool.toNat_lt _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt small, Nat.zero_add]

theorem word_add {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (ws rs : List Nat) (k : addIs g as bs 0 ws rs = true) : Word σ rs (x + y) := by
  obtain ⟨p, q, e⟩ := addIs_right h as bs 0 ws rs k
  have size : rs.length = w := by rw [← p, hx.size]
  refine .of_num h size ?_
  rw [e, hx.num h, hy.num h, lit_zero h, size, BitVec.toNat_add]; rfl

theorem word_sub {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (ws rs : List Nat) (k : addIs g as (bs.map no) 1 ws rs = true) : Word σ rs (x - y) := by
  obtain ⟨p, q, e⟩ := addIs_right h as (bs.map no) 1 ws rs k
  have size : rs.length = w := by rw [← p, hx.size]
  refine .of_num h size ?_
  rw [e, hx.num h, (word_not h hy _ rfl).num h, lit_one h, size, BitVec.toNat_sub, BitVec.toNat_not]
  have := y.isLt
  congr 1; simp; omega

theorem mod_next (y n : Nat) : y % 2 ^ (n + 1) = y % 2 ^ n + 2 ^ n * (y.testBit n).toNat := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.toNat_testBit]

/-- The sum of the first `n` rows of a product. -/
def rows {w : Nat} (x y : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | n + 1 => rows x y n + bif y.getLsbD n then x <<< n else 0#w

theorem rows_eq {w : Nat} (x y : BitVec w) (n : Nat) : rows x y n = x * BitVec.ofNat w (y.toNat % 2 ^ n) := by
  induction n with
  | zero => simp [rows, Nat.mod_one]
  | succ n ih =>
    rw [rows, ih, mod_next, BitVec.ofNat_add, BitVec.mul_add, BitVec.getLsbD]
    congr 1
    cases y.toNat.testBit n with
    | false => simp
    | true =>
      simp only [Bool.cond_true, Bool.toNat_true, Nat.mul_one]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq]

theorem word_rows {σ} {w : Nat} {x y : BitVec w} {rs : List Nat} (k : Word σ rs (rows x y w)) : Word σ rs (x * y) := by
  rw [rows_eq, Nat.mod_eq_of_lt y.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq] at k; exact k

theorem word_row_start {env g σ} (h : Runs env g σ) {w : Nat} (x y : BitVec w) (rs : List Nat) (k : List.replicate w 0 = rs) : Word σ rs (rows x y 0) := by
  subst k
  exact ⟨by simp, fun i => by by_cases p : i < w <;> simp [rows, List.getD_eq_getElem?_getD, p, lit_zero h]⟩

theorem word_row_none {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {bs rs : List Nat} {n : Nat} (k : Word σ rs (rows x y n)) (hy : Word σ bs y) (z : Nat.beq (bs.getD n 0) 0 = true) : Word σ rs (rows x y (n + 1)) := by
  have : y.getLsbD n = false := by rw [← hy.bit, beq_eq z, lit_zero h]
  rw [rows, this]; simpa using k

/-- Checks the bits of `a` kept only where `s` holds. -/
def rowIs (g : Nat → Gate) (s : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, r :: rs => andIs g s a r && rowIs g s as rs
  | _, _ => false

theorem rowIs_right {env g σ} (h : Runs env g σ) (s : Nat) (as : List Nat) : ∀ rs, rowIs g s as rs = true → as.length = rs.length ∧ num σ rs = bif lit σ s then num σ as else 0 := by
  induction as with
  | nil => intro rs k; cases rs <;> simp_all [rowIs, num]
  | cons a as ih =>
    intro rs k
    cases rs with
    | nil => simp [rowIs] at k
    | cons r rs =>
      simp only [rowIs, Bool.and_eq_true] at k
      obtain ⟨p, e⟩ := ih rs k.2
      refine ⟨by simp [p], ?_⟩
      rw [num, num, e, andIs_right h k.1]
      cases lit σ s <;> simp

theorem word_row {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs ls : List Nat} {n : Nat} (k : Word σ ls (rows x y n)) (hx : Word σ as x) (hy : Word σ bs y) (ps ws rs : List Nat)
    (row : rowIs g (bs.getD n 0) (firsts w (List.replicate n 0 ++ as)) ps = true) (sum : addIs g ls ps 0 ws rs = true) : Word σ rs (rows x y (n + 1)) := by
  refine word_add h k ?_ ws rs sum
  obtain ⟨p, e⟩ := rowIs_right h _ _ _ row
  refine .of_num h (by rw [← p, firsts_size]) ?_
  rw [e, hy.bit, (word_left h hx n _ rfl).num h]
  cases y.getLsbD n <;> simp

/-! ### Yes or no -/

/-- Checks that `r` holds when `c` and all of `ds` do. `cs` holds the steps between. -/
def allIs (g : Nat → Gate) : List Nat → List Nat → Nat → Nat → Bool
  | [], _, c, r => Nat.beq c r
  | d :: ds, e :: cs, c, r => andIs g c d e && allIs g ds cs e r
  | _ :: _, [], _, _ => false

theorem allIs_right {env g σ} (h : Runs env g σ) (ds : List Nat) : ∀ cs c r, allIs g ds cs c r = true → lit σ r = (lit σ c && ds.all (lit σ)) := by
  induction ds with
  | nil => intro cs c r k; rw [← beq_eq k]; simp
  | cons d ds ih =>
    intro cs c r k
    cases cs with
    | nil => simp [allIs] at k
    | cons e cs =>
      simp only [allIs, Bool.and_eq_true] at k
      rw [ih cs e r k.2, andIs_right h k.1]; simp [Bool.and_assoc]

theorem is_equal {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (ds cs : List Nat) (r : Nat)
    (k : eachIs (xorIs g) as bs ds = true) (l : allIs g (ds.map no) cs 1 r = true) : lit σ r = (x == y) := by
  have xor := word_xor h hx hy ds k
  rw [allIs_right h _ cs 1 r l, lit_one h, Bool.true_and, Bool.eq_iff_iff, beq_iff_eq]
  constructor
  · intro all
    have : x ^^^ y = 0#w := by
      apply BitVec.eq_of_getLsbD_eq
      intro i inside
      rw [← xor.bit, BitVec.getLsbD_zero]
      have size : i < ds.length := by rw [xor.size]; exact inside
      have := List.all_eq_true.mp all (no ds[i]) (List.mem_map_of_mem (List.getElem_mem size))
      rw [lit_no] at this
      simpa [List.getD_eq_getElem?_getD, size] using this
    exact BitVec.xor_eq_zero_iff.mp this
  · intro same
    subst same
    rw [List.all_eq_true]
    intro d mem
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, size, rfl⟩ := List.getElem_of_mem inside
    have := xor.bit i
    rw [lit_no]
    simpa [List.getD_eq_getElem?_getD, size] using this

/-- Checks which of two numbers is less, from the lowest bit on; `ws` holds four helpers for each bit. -/
def lessIs (g : Nat → Gate) : List Nat → List Nat → Nat → List Nat → Nat → Bool
  | [], [], c, _, r => Nat.beq c r
  | a :: as, b :: bs, c, x :: t :: u :: d :: ws, r => xorIs g a b x && (iteIs g x b c t u d && lessIs g as bs d ws r)
  | _, _, _, _, _ => false

theorem lessIs_right {env g σ} (h : Runs env g σ) (as : List Nat) : ∀ bs c ws r, lessIs g as bs c ws r = true →
    lit σ r = (decide (num σ as < num σ bs) || (decide (num σ as = num σ bs) && lit σ c)) := by
  induction as with
  | nil => intro bs c ws r k; cases bs <;> simp_all [lessIs, num]
  | cons a as ih =>
    intro bs c ws r k
    match bs, ws with
    | [], _ => simp [lessIs] at k
    | _ :: _, [] => simp [lessIs] at k
    | _ :: _, [_] => simp [lessIs] at k
    | _ :: _, [_, _] => simp [lessIs] at k
    | _ :: _, [_, _, _] => simp [lessIs] at k
    | b :: bs, x :: t :: u :: d :: ws =>
      simp only [lessIs, Bool.and_eq_true] at k
      rw [ih bs d ws r k.2.2, iteIs_right h k.2.1, xorIs_right h k.1, num, num, Bool.eq_iff_iff]
      cases lit σ a <;> cases lit σ b <;> cases lit σ c <;> simp <;> try omega

theorem is_less {env g σ} (h : Runs env g σ) {w : Nat} {x y : BitVec w} {as bs : List Nat} (hx : Word σ as x) (hy : Word σ bs y) (ws : List Nat) (r : Nat)
    (k : lessIs g as bs 0 ws r = true) : lit σ r = x.ult y := by
  rw [lessIs_right h as bs 0 ws r k, hx.num h, hy.num h, lit_zero h]; simp [BitVec.ult]

theorem is_bit {env g σ} (_ : Runs env g σ) {w : Nat} {x : BitVec w} {as : List Nat} (hx : Word σ as x) (i r : Nat) (k : Nat.beq (as.getD i 0) r = true) : lit σ r = x.getLsbD i := by rw [← hx.bit, beq_eq k]
theorem is_true {env g σ} (h : Runs env g σ) : lit σ 1 = true := lit_one h
theorem is_false {env g σ} (h : Runs env g σ) : lit σ 0 = false := lit_zero h
theorem is_not {env g σ} (_ : Runs env g σ) {a : Nat} {x : Bool} (hx : lit σ a = x) (r : Nat) (k : Nat.beq (no a) r = true) : lit σ r = !x := by rw [← beq_eq k, lit_no, hx]
theorem is_and {env g σ} (h : Runs env g σ) {a b : Nat} {x y : Bool} (hx : lit σ a = x) (hy : lit σ b = y) (r : Nat) (k : andIs g a b r = true) : lit σ r = (x && y) := by rw [andIs_right h k, hx, hy]
theorem is_or {env g σ} (h : Runs env g σ) {a b : Nat} {x y : Bool} (hx : lit σ a = x) (hy : lit σ b = y) (r : Nat) (k : orIs g a b r = true) : lit σ r = (x || y) := by rw [orIs_right h k, hx, hy]
theorem is_xor {env g σ} (h : Runs env g σ) {a b : Nat} {x y : Bool} (hx : lit σ a = x) (hy : lit σ b = y) (r : Nat) (k : xorIs g a b r = true) : lit σ r = (x ^^ y) := by rw [xorIs_right h k, hx, hy]
theorem is_same {env g σ} (h : Runs env g σ) {a b : Nat} {x y : Bool} (hx : lit σ a = x) (hy : lit σ b = y) (r : Nat) (k : xorIs g a b (no r) = true) : lit σ r = (x == y) := by
  have := xorIs_right h k
  rw [lit_no, hx, hy] at this
  cases x <;> cases y <;> simp_all
theorem is_ite {env g σ} (h : Runs env g σ) {s a b : Nat} {c x y : Bool} (hc : lit σ s = c) (hx : lit σ a = x) (hy : lit σ b = y) (t u r : Nat) (k : iteIs g s a b t u r = true) : lit σ r = bif c then x else y := by rw [iteIs_right h k, hc, hx, hy]

/-! ### The refutation of the solver, replayed

A set of literals is a number, one bit for each literal: `4 ^ v` stands for the gate `v` and `2 * 4 ^ v` for its opposite. A clause is a set of literals, at least one of them true. -/

/-- One literal of the set is true. -/
def Holds (σ : Nat → Bool) (clause : Nat) : Prop := ∃ l, clause.testBit l = true ∧ lit σ l = true
/-- All literals of the set are false. -/
def AllFalse (σ : Nat → Bool) (f : Nat) : Prop := ∀ l, f.testBit l = true → lit σ l = false

/-- Clauses that lead to a contradiction, one after the other. -/
inductive Hints where
  /-- All literals of the clause are known to be false. -/
  | last (clause : Nat)
  /-- All but the gate `v`, so that one is true. -/
  | up (v clause : Nat) (rest : Hints)
  /-- All but the opposite of the gate `v`, so the gate is false. -/
  | down (v clause : Nat) (rest : Hints)

/-- Goes through the hints, with the literals `f` known to be false. -/
def follow (hints : Hints) (f : Nat) : Bool :=
  Hints.rec (motive := fun _ => Nat → Bool) (fun clause f => Nat.beq (Nat.lor clause f) f)
    (fun v clause _ rest f => bif Nat.beq (Nat.lor clause f) (Nat.lor f (Nat.pow 4 v)) then rest (Nat.lor f (Nat.mul 2 (Nat.pow 4 v))) else false)
    (fun v clause _ rest f => bif Nat.beq (Nat.lor clause f) (Nat.lor f (Nat.mul 2 (Nat.pow 4 v))) then rest (Nat.lor f (Nat.pow 4 v)) else false) hints f

/-- The clauses of the hints all hold. -/
def Known (σ : Nat → Bool) (hints : Hints) : Prop :=
  Hints.rec (motive := fun _ => Prop) (fun clause => Holds σ clause) (fun _ clause _ rest => Holds σ clause ∧ rest) (fun _ clause _ rest => Holds σ clause ∧ rest) hints

theorem known_last {σ : Nat → Bool} (clause : Nat) (h : Holds σ clause) : Known σ (.last clause) := h
theorem known_up {σ : Nat → Bool} (v clause : Nat) (rest : Hints) (h : Holds σ clause) (k : Known σ rest) : Known σ (.up v clause rest) := ⟨h, k⟩
theorem known_down {σ : Nat → Bool} (v clause : Nat) (rest : Hints) (h : Holds σ clause) (k : Known σ rest) : Known σ (.down v clause rest) := ⟨h, k⟩

theorem up_bit (v l : Nat) : (4 ^ v).testBit l = decide (l = 2 * v) := by
  rw [show 4 ^ v = 2 ^ (2 * v) by rw [Nat.pow_mul], Nat.testBit_two_pow, Bool.eq_iff_iff]; simp; omega
theorem down_bit (v l : Nat) : (2 * 4 ^ v).testBit l = decide (l = 2 * v + 1) := by
  rw [show 2 * 4 ^ v = 2 ^ (2 * v + 1) by rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm], Nat.testBit_two_pow, Bool.eq_iff_iff]; simp; omega
theorem lit_up (σ : Nat → Bool) (v : Nat) : lit σ (2 * v) = σ v := by rw [lit_even σ _ (by omega)]; congr 1; omega
theorem lit_down (σ : Nat → Bool) (v : Nat) : lit σ (2 * v + 1) = !σ v := by
  have : no (2 * v) = 2 * v + 1 := by
    have : Nat.mod (2 * v) 2 = 0 := by show 2 * v % 2 = 0; omega
    simp only [no, this]; rfl
  rw [← this, lit_no, lit_up]

theorem AllFalse.or {σ f f'} (h : AllFalse σ f) (h' : AllFalse σ f') : AllFalse σ (f ||| f') := by
  intro l s
  rw [Nat.testBit_or, Bool.or_eq_true] at s
  exact s.elim (h l) (h' l)
theorem allFalse_up {σ : Nat → Bool} {v : Nat} (h : σ v = false) : AllFalse σ (4 ^ v) := by
  intro l s; rw [up_bit] at s; rw [of_decide_eq_true s, lit_up, h]
theorem allFalse_down {σ : Nat → Bool} {v : Nat} (h : σ v = true) : AllFalse σ (2 * 4 ^ v) := by
  intro l s; rw [down_bit] at s; rw [of_decide_eq_true s, lit_down, h]; rfl

/-- What a clause says when all of its literals but those in `one` are known to be false. -/
theorem Holds.left {σ f clause one} (h : Holds σ clause) (falses : AllFalse σ f) (k : Nat.beq (Nat.lor clause f) (Nat.lor f one) = true) : ∃ l, one.testBit l = true ∧ lit σ l = true := by
  obtain ⟨l, mem, yes⟩ := h
  have k : clause ||| f = f ||| one := beq_eq k
  have : (clause ||| f).testBit l = true := by rw [Nat.testBit_or, mem, Bool.true_or]
  rw [k, Nat.testBit_or, Bool.or_eq_true] at this
  rcases this with s | s
  · rw [falses l s] at yes; cases yes
  · exact ⟨l, s, yes⟩

theorem follow_right {σ} (hints : Hints) : ∀ f, Known σ hints → AllFalse σ f → follow hints f = true → False := by
  induction hints with
  | last clause =>
    intro f h falses k
    have k : Nat.beq (Nat.lor clause f) (Nat.lor f 0) = true := by rw [show Nat.lor f 0 = f from Nat.or_zero f]; exact k
    obtain ⟨l, s, _⟩ := Holds.left h falses k
    rw [Nat.zero_testBit] at s; cases s
  | up v clause rest ih =>
    intro f h falses k
    have k : (bif Nat.beq (Nat.lor clause f) (Nat.lor f (4 ^ v)) then follow rest (f ||| 2 * 4 ^ v) else false) = true := k
    cases e : Nat.beq (Nat.lor clause f) (Nat.lor f (4 ^ v)) with
    | false => rw [e] at k; cases k
    | true =>
      rw [e] at k
      obtain ⟨l, s, yes⟩ := h.1.left falses e
      rw [up_bit] at s; rw [of_decide_eq_true s, lit_up] at yes
      exact ih _ h.2 (falses.or (allFalse_down yes)) k
  | down v clause rest ih =>
    intro f h falses k
    have k : (bif Nat.beq (Nat.lor clause f) (Nat.lor f (2 * 4 ^ v)) then follow rest (f ||| 4 ^ v) else false) = true := k
    cases e : Nat.beq (Nat.lor clause f) (Nat.lor f (2 * 4 ^ v)) with
    | false => rw [e] at k; cases k
    | true =>
      rw [e] at k
      obtain ⟨l, s, yes⟩ := h.1.left falses e
      rw [down_bit] at s; rw [of_decide_eq_true s, lit_down] at yes
      exact ih _ h.2 (falses.or (allFalse_up (by simpa using yes))) k

/-- A clause that follows from others: with its literals false, they lead to a contradiction. -/
theorem learnt {σ : Nat → Bool} {start : Nat} (falses : AllFalse σ start) (clause : Nat) (hints : Hints) (known : Known σ hints) (k : follow hints (Nat.lor start clause) = true) : Holds σ clause := by
  apply Classical.byContradiction
  intro none
  refine follow_right hints _ known (falses.or fun l s => ?_) k
  cases e : lit σ l with
  | false => rfl
  | true => exact (none ⟨l, s, e⟩).elim

/-- The set with the literal `l` alone. -/
def only (l : Nat) : Nat := Nat.shiftLeft 1 l

/-- Whether a clause is one of those that say what the gate `v` computes. -/
def ruleIs (g : Nat → Gate) (v : Nat) (clause : Nat) : Bool :=
  Gate.rec (motive := fun _ => Bool) (fun _ _ => false)
    (fun a b => Nat.blt a (Nat.mul 2 v) && (Nat.blt b (Nat.mul 2 v) &&
      (Nat.beq clause (Nat.lor (Nat.mul 2 (Nat.pow 4 v)) (only a)) || (Nat.beq clause (Nat.lor (Nat.mul 2 (Nat.pow 4 v)) (only b)) ||
        Nat.beq clause (Nat.lor (Nat.pow 4 v) (Nat.lor (only (no a)) (only (no b))))))))
    (fun a b => Nat.blt a (Nat.mul 2 v) && (Nat.blt b (Nat.mul 2 v) &&
      ((Nat.beq clause (Nat.lor (Nat.pow 4 v) (Nat.lor (only a) (only (no b)))) || Nat.beq clause (Nat.lor (Nat.pow 4 v) (Nat.lor (only (no a)) (only b)))) ||
       (Nat.beq clause (Nat.lor (Nat.mul 2 (Nat.pow 4 v)) (Nat.lor (only a) (only b))) || Nat.beq clause (Nat.lor (Nat.mul 2 (Nat.pow 4 v)) (Nat.lor (only (no a)) (only (no b)))))))) (g v)

theorem only_bit (l m : Nat) : (only l).testBit m = decide (m = l) := by
  rw [show only l = 2 ^ l by show 1 <<< l = _; rw [Nat.shiftLeft_eq, Nat.one_mul], Nat.testBit_two_pow, Bool.eq_iff_iff]; simp; omega
theorem holds_only {σ l} (h : lit σ l = true) : Holds σ (only l) := ⟨l, by rw [only_bit]; simp, h⟩
theorem holds_up {σ v} (h : σ v = true) : Holds σ (Nat.pow 4 v) := ⟨2 * v, (up_bit v _).trans (by simp), by rw [lit_up, h]⟩
theorem holds_down {σ v} (h : σ v = false) : Holds σ (Nat.mul 2 (Nat.pow 4 v)) := ⟨2 * v + 1, (down_bit v _).trans (by simp), by rw [lit_down, h]; rfl⟩
theorem Holds.first {σ c d} (h : Holds σ c) : Holds σ (Nat.lor c d) := by
  obtain ⟨l, mem, yes⟩ := h; exact ⟨l, by rw [show Nat.lor c d = c ||| d from rfl, Nat.testBit_or, mem, Bool.true_or], yes⟩
theorem Holds.second {σ c d} (h : Holds σ d) : Holds σ (Nat.lor c d) := by
  obtain ⟨l, mem, yes⟩ := h; exact ⟨l, by rw [show Nat.lor c d = c ||| d from rfl, Nat.testBit_or, mem, Bool.or_true], yes⟩

theorem rule {env g σ} (h : Runs env g σ) (v : Nat) (clause : Nat) (k : ruleIs g v clause = true) : Holds σ clause := by
  unfold ruleIs at k
  have nots : ∀ l, lit σ l = false → lit σ (no l) = true := by intro l e; rw [lit_no, e]; rfl
  cases e : g v with
  | input => rw [e] at k; cases k
  | and a b =>
    rw [e] at k
    simp only [Bool.or_eq_true, Bool.and_eq_true] at k
    obtain ⟨la, lb, k⟩ := k
    have value := h.and v a b (blt_lt la) (blt_lt lb) e
    rcases k with k | k | k <;> rw [beq_eq k] <;> cases ea : lit σ a <;> cases eb : lit σ b <;> rw [ea, eb] at value <;>
      first
      | exact (holds_down value).first
      | exact (holds_up value).first
      | exact (holds_only ea).second
      | exact (holds_only eb).second
      | exact (holds_only (nots _ ea)).first.second
      | exact (holds_only (nots _ eb)).second.second
  | xor a b =>
    rw [e] at k
    simp only [Bool.or_eq_true, Bool.and_eq_true] at k
    obtain ⟨la, lb, k⟩ := k
    have value := h.xor v a b (blt_lt la) (blt_lt lb) e
    rcases k with (k | k) | (k | k) <;> rw [beq_eq k] <;> cases ea : lit σ a <;> cases eb : lit σ b <;> rw [ea, eb] at value <;>
      first
      | exact (holds_down value).first
      | exact (holds_up value).first
      | exact (holds_only ea).first.second
      | exact (holds_only eb).second.second
      | exact (holds_only (nots _ ea)).first.second
      | exact (holds_only (nots _ eb)).second.second

theorem allFalse_none (σ : Nat → Bool) : AllFalse σ 0 := by intro l s; rw [Nat.zero_testBit] at s; cases s
/-- A claim is true, so the opposite of its literal is false. -/
theorem allFalse_claim {σ : Nat → Bool} {l f f' : Nat} {x : Bool} (is : lit σ l = x) (yes : x = true) (h : AllFalse σ f) (k : Nat.beq (Nat.lor f (only (no l))) f' = true) : AllFalse σ f' := by
  rw [← beq_eq k]
  refine h.or fun m s => ?_
  rw [only_bit] at s; rw [of_decide_eq_true s, lit_no, is, yes]; rfl

theorem refuted {σ : Nat → Bool} {start : Nat} (falses : AllFalse σ start) (hints : Hints) (known : Known σ hints) (k : follow hints start = true) : False := follow_right hints _ known falses k

/-- A circuit whose values cannot exist leads to a contradiction. -/
theorem close (env : Nat → Nat → Bool) (g : Nat → Gate) (h : ∀ σ, Runs env g σ → False) : False := h _ (runs env g)

/-- What `n` steps of a shift by the bits of `y` give, where `f` shifts. -/
def stage {v w : Nat} (f : BitVec w → Nat → BitVec w) (x : BitVec w) (y : BitVec v) : Nat → BitVec w
  | 0 => x
  | n + 1 => bif y.getLsbD n then f (stage f x y n) (Nat.pow 2 n) else stage f x y n

theorem stage_eq {v w : Nat} (f : BitVec w → Nat → BitVec w) (x : BitVec w) (y : BitVec v) (none : f x 0 = x) (two : ∀ a b, f (f x a) b = f x (a + b)) (n : Nat) :
    stage f x y n = f x (y.toNat % 2 ^ n) := by
  induction n with
  | zero => rw [stage, Nat.pow_zero, Nat.mod_one, none]
  | succ n ih =>
    rw [stage, ih, mod_next, two, BitVec.getLsbD]
    cases y.toNat.testBit n <;> simp <;> rfl

theorem word_stage_none {env g σ} (h : Runs env g σ) {v w : Nat} {f : BitVec w → Nat → BitVec w} {x : BitVec w} {y : BitVec v} {bs rs : List Nat} {n : Nat} (k : Word σ rs (stage f x y n)) (hy : Word σ bs y)
    (z : Nat.beq (bs.getD n 0) 0 = true) : Word σ rs (stage f x y (n + 1)) := by
  have : y.getLsbD n = false := by rw [← hy.bit, beq_eq z, lit_zero h]
  rw [stage, this]; exact k

theorem word_stage {env g σ} (h : Runs env g σ) {v w : Nat} {f : BitVec w → Nat → BitVec w} {x : BitVec w} {y : BitVec v} {as bs ls : List Nat} {n : Nat} (k : Word σ as (stage f x y n)) (hy : Word σ bs y)
    (moved : Word σ ls (f (stage f x y n) (Nat.pow 2 n))) (ws rs : List Nat) (ok : iteWordIs g (bs.getD n 0) ls as ws rs = true) : Word σ rs (stage f x y (n + 1)) :=
  word_ite h (hy.bit n) moved k ws rs ok

theorem word_left_by {σ} {v w : Nat} {x : BitVec w} {y : BitVec v} {rs : List Nat} (k : Word σ rs (stage (fun x n => x <<< n) x y v)) : Word σ rs (x <<< y) := by
  rw [stage_eq _ _ _ (by simp) (by intro a b; simp [BitVec.shiftLeft_add]), Nat.mod_eq_of_lt y.isLt] at k; exact k
theorem word_right_by {σ} {v w : Nat} {x : BitVec w} {y : BitVec v} {rs : List Nat} (k : Word σ rs (stage (fun x n => x >>> n) x y v)) : Word σ rs (x >>> y) := by
  rw [stage_eq _ _ _ (by simp) (by intro a b; simp [BitVec.shiftRight_add]), Nat.mod_eq_of_lt y.isLt] at k; exact k
theorem word_signed_right_by {σ} {v w : Nat} {x : BitVec w} {y : BitVec v} {rs : List Nat} (k : Word σ rs (stage BitVec.sshiftRight x y v)) : Word σ rs (x.sshiftRight' y) := by
  rw [stage_eq _ _ _ (by simp) (by intro a b; rw [BitVec.sshiftRight_add]), Nat.mod_eq_of_lt y.isLt] at k; exact k

/-- What division means, as a claim about bits. -/
theorem quotient {w : Nat} (x y : BitVec w) : ((y == 0#w && ((x / y == 0#w) && (x % y == x))) ||
    ((x % y).ult y && (BitVec.setWidth (w + w) (x / y) * BitVec.setWidth (w + w) y + BitVec.setWidth (w + w) (x % y) == BitVec.setWidth (w + w) x))) = true := by
  by_cases zero : y = 0#w
  · subst zero; simp
  · have pos : 0 < y.toNat := by
      apply Nat.pos_of_ne_zero; intro e; exact zero (BitVec.eq_of_toNat_eq (by simpa using e))
    have less : (x % y).ult y = true := by
      rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_umod]; exact Nat.mod_lt _ pos
    have same : BitVec.setWidth (w + w) (x / y) * BitVec.setWidth (w + w) y + BitVec.setWidth (w + w) (x % y) = BitVec.setWidth (w + w) x := by
      apply BitVec.eq_of_toNat_eq
      have grow : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by decide) (by omega)
      have hx := x.isLt
      have hy := y.isLt
      have hq : x.toNat / y.toNat ≤ x.toNat := Nat.div_le_self _ _
      have hr : x.toNat % y.toNat ≤ x.toNat := Nat.mod_le _ _
      have whole : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_umod,
        Nat.mod_eq_of_lt (a := x.toNat / y.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega), Nat.mod_eq_of_lt (a := x.toNat % y.toNat) (by omega), Nat.mod_add_mod, whole]
    rw [less, same]; simp

theorem word_turned {σ} {w : Nat} {x y : BitVec w} {rs : List Nat} (k : Word σ rs (y * x)) : Word σ rs (x * y) := by rw [BitVec.mul_comm]; exact k

theorem against {σ : Nat → Bool} {l m : Nat} {x y : Bool} (is : lit σ l = x) (yes : x = true) (is' : lit σ m = y) (yes' : y = true) (k : Nat.beq (no l) m = true) : False := by
  rw [← beq_eq k, lit_no, is, yes] at is'; rw [← is'] at yes'; cases yes'

theorem trivial_ {env g σ} (h : Runs env g σ) {x : Bool} (is : lit σ 0 = x) (yes : x = true) : False := by rw [← is, lit_zero h] at yes; cases yes

end
end Dotnet.Bits

/-! ### The tactic -/

namespace Dotnet.Bits.Make
open Lean Meta

/-- The gates made so far, with what is known about each part of the claim. -/
structure Made where
  /-- 0: an input, 1: and, 2: xor. -/
  gates : Array (Nat × Nat × Nat) := #[(0, 0, 0)]
  found : Std.HashMap (Nat × Nat × Nat) Nat := {}
  inputs : Array Expr := #[]
  words : Std.HashMap Expr (List Nat × Expr) := {}
  bools : Std.HashMap Expr (Nat × Expr) := {}
  lists : Std.HashMap (List Nat) Expr := {}
  divided : Std.HashSet (Expr × Expr) := {}
  /-- Claims that hold and help, with their proofs. -/
  facts : Array (Expr × Expr) := #[]

structure Names where
  env : Expr
  gates : Expr
  values : Expr
  runs : Expr

abbrev M := ReaderT Names (StateRefT Made MetaM)

def no (l : Nat) : Nat := if l % 2 == 0 then l + 1 else l - 1
def nat (n : Nat) : Expr := mkRawNatLit n
def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def gate (key : Nat × Nat × Nat) : M Nat := do
  let made ← get
  if let some v := made.found[key]? then return v
  let v := made.gates.size
  set { made with gates := made.gates.push key, found := made.found.insert key v }
  return v

def both (a b : Nat) : M Nat := do
  if a == 0 || b == 0 || a == no b then return 0
  if a == 1 then return b
  if b == 1 || a == b then return a
  return 2 * (← gate (1, min a b, max a b))

def other (a b : Nat) : M Nat := do
  if a < 2 then return if a == 0 then b else no b
  if b < 2 then return if b == 0 then a else no a
  if a == b then return 0
  if a == no b then return 1
  let c := a / 2 * 2
  let d := b / 2 * 2
  return 2 * (← gate (2, min c d, max c d)) + (a + b) % 2

def either (a b : Nat) : M Nat := return no (← both (no a) (no b))

/-- `if s then a else b`: its two halves and the result. -/
def pick (s a b : Nat) : M (Nat × Nat × Nat) := do
  let t ← both s a
  let u ← both (no s) b
  return (t, u, ← either t u)

def picks (s : Nat) (as bs : List Nat) : M (List Nat × List Nat) := do
  let mut ws := #[]
  let mut rs := #[]
  for a in as, b in bs do
    let (t, u, r) ← pick s a b
    ws := ws.push t |>.push u
    rs := rs.push r
  return (ws.toList, rs.toList)

def sum (as bs : List Nat) (carry : Nat) : M (List Nat × List Nat) := do
  let mut c := carry
  let mut ws := #[]
  let mut rs := #[]
  for a in as, b in bs do
    let x ← other a b
    rs := rs.push (← other x c)
    let t ← both a b
    let u ← both x c
    c ← either t u
    ws := ws ++ #[x, t, u, c]
  return (ws.toList, rs.toList)

/-- A list of literals as a term. -/
def list (ls : List Nat) : M Expr := do
  if let some e := (← get).lists[ls]? then return e
  let e ← match ls with
    | [] => pure (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
    | l :: ls => return mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (nat l) (← list ls)
  modify fun made => { made with lists := made.lists.insert ls e }
  return e

def firsts (n : Nat) (ls : List Nat) : List Nat := ls.take n ++ List.replicate (n - ls.length) 0
def same (ls : List Nat) : M Expr := return mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) (← list ls)

/-- The number of a new input, with the literals of its bits. -/
def input (value : Expr) (size : Nat) : M (Nat × List Nat) := do
  let x := (← get).inputs.size
  modify fun made => { made with inputs := made.inputs.push value }
  let mut ls := #[]
  for i in [0:size] do ls := ls.push (2 * (← gate (0, x, i)))
  return (x, ls.toList)

/-- Uses a lemma about the circuit; the arguments that are left out follow from the others. -/
def by_ (lemma_ : Name) (args : Array (Option Expr)) : M Expr := do
  let names ← read
  let mut e ← mkConstWithFreshMVarLevels lemma_
  let mut type ← inferType e
  let mut left := (args.toList : List (Option Expr))
  let mut open_ := #[]
  -- The first three are the inputs, the gates and their values, which follow from the fact that the circuit runs.
  let mut first := true
  while type.isForall do
    let .forallE _ domain body info := type | break
    if info.isExplicit then
      if first && lemma_ != ``word_rows && lemma_ != ``word_left_by && lemma_ != ``word_right_by && lemma_ != ``word_signed_right_by then
        e := mkApp e names.runs
        unless ← isDefEq domain (← inferType names.runs) do throwError "the circuit does not fit {lemma_}"
        type := body.instantiate1 names.runs
        first := false
      else
        match left with
        | [] => break
        | some arg :: rest =>
          left := rest
          -- The checks are left to the kernel; everything else says which numbers are meant.
          unless arg == yes || arg.isAppOf ``Eq.refl do
            unless ← isDefEq domain (← inferType arg) do throwError "{lemma_} does not fit{indentExpr domain}\nand{indentExpr (← inferType arg)}"
          e := mkApp e arg
          type := body.instantiate1 arg
        | none :: rest => left := rest; break
    else
      let arg ← mkFreshExprMVar domain
      open_ := open_.push arg
      e := mkApp e arg
      type := body.instantiate1 arg
  instantiateMVars e

mutual
/-- The literals of a number and the proof that they are its bits. -/
partial def word (x : Expr) (size : Nat) : M (List Nat × Expr) := do
  if let some known := (← get).words[x]? then return known
  let result ← wordNew x size
  if result.1.length != size then throwError "{x} has {result.1.length} bits in place of {size}"
  modify fun made => { made with words := made.words.insert x result }
  return result

partial def wordNew (x : Expr) (size : Nat) : M (List Nat × Expr) := do
  let one (lemma_ : Name) (a : Expr) (f : List Nat → List Nat) (more : Array Expr := #[]) : M (List Nat × Expr) := do
    let (as, ha) ← word a (← sizeOf a)
    let rs := f as
    return (rs, ← by_ lemma_ (#[some ha] ++ more.map some ++ #[some (← list rs), some (← same rs)]))
  let two (lemma_ : Name) (a b : Expr) (f : Nat → Nat → M Nat) : M (List Nat × Expr) := do
    let (as, ha) ← word a size
    let (bs, hb) ← word b size
    let mut rs := #[]
    for a in as, b in bs do rs := rs.push (← f a b)
    return (rs.toList, ← by_ lemma_ #[ha, hb, ← list rs.toList, yes])
  let shift (f : Expr) (step last : Name) (a b : Expr) (move : List Nat → Nat → List Nat) : M (List Nat × Expr) := do
    let count ← sizeOf b
    let (as, ha) ← word a size
    let (bs, hb) ← word b count
    let mut now := as
    let mut proof := ha
    -- The steps start at the number itself.
    let start := mkAppN (mkConst ``stage) #[nat count, nat size, f, a, b, nat 0]
    proof ← mkExpectedTypeHint proof (mkAppN (mkConst ``Word) #[(← read).values, nat size, ← list now, start])
    for n in [0:count] do
      let s := bs.getD n 0
      if s == 0 then
        proof ← by_ ``word_stage_none #[proof, hb, yes]
      else
        let ls := move now (2 ^ n)
        let moved ← by_ step #[proof, nat (2 ^ n), ← list ls, ← same ls]
        let (ws, rs) ← picks s ls now
        let names ← read
        proof := mkAppN (mkConst ``word_stage) #[names.env, names.gates, names.values, names.runs, nat count, nat size, f, a, b, ← list now, ← list bs, ← list ls, nat n, proof, hb, moved, ← list ws, ← list rs, yes]
        now := rs
      proof ← mkExpectedTypeHint proof (mkAppN (mkConst ``Word) #[(← read).values, nat size, ← list now, mkAppN (mkConst ``stage) #[nat count, nat size, f, a, b, nat (n + 1)]])
    return (now, mkAppN (mkConst last) #[(← read).values, nat count, nat size, a, b, ← list now, proof])
  let shape (name : Name) : MetaM Expr :=
    withLocalDeclD `x (mkApp (mkConst ``BitVec) (nat size)) fun x => withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[x, n] (← mkAppM name #[x, n])
  match x.getAppFnArgs with
  | (``BitVec.ofNat, #[_, n]) =>
    if let some n := n.nat? <|> n.rawNatLit? then
      let n := n % 2 ^ size
      let ls := (List.range size).map fun i => if n.testBit i then 1 else 0
      return (ls, ← by_ ``word_constant #[x, nat n, some (← list ls), mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n), yes, yes])
  | (``HAnd.hAnd, #[_, _, _, _, a, b]) => return ← two ``word_and a b both
  | (``HOr.hOr, #[_, _, _, _, a, b]) => return ← two ``word_or a b either
  | (``HXor.hXor, #[_, _, _, _, a, b]) => return ← two ``word_xor a b other
  | (``Complement.complement, #[_, _, a]) => return ← one ``word_not a (·.map no)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (as, ha) ← word a size
    let (bs, hb) ← word b size
    let (ws, rs) ← sum as bs 0
    return (rs, ← by_ ``word_add #[ha, hb, ← list ws, ← list rs, yes])
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    let (as, ha) ← word a size
    let (bs, hb) ← word b size
    let (ws, rs) ← sum as (bs.map no) 1
    return (rs, ← by_ ``word_sub #[ha, hb, ← list ws, ← list rs, yes])
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let (as, ha) ← word a size
    let (bs, hb) ← word b size
    -- The rows go over the second factor, so the one with fewer open bits is to stand there.
    if (as.filter (· != 0)).length < (bs.filter (· != 0)).length then
      let (rs, h) ← word (← mkMul b a) size
      return (rs, mkAppN (mkConst ``word_turned) #[(← read).values, nat size, a, b, ← list rs, h])
    let mut now := List.replicate size 0
    let mut proof ← by_ ``word_row_start #[a, b, ← list now, ← same now]
    for n in [0:size] do
      let s := bs.getD n 0
      if s == 0 then
        proof ← by_ ``word_row_none #[proof, hb, yes]
      else
        let mut row := #[]
        for a in firsts size (List.replicate n 0 ++ as) do row := row.push (← both s a)
        let (ws, rs) ← sum now row.toList 0
        proof ← by_ ``word_row #[proof, ha, hb, ← list row.toList, ← list ws, ← list rs, yes, yes]
        now := rs
      proof ← mkExpectedTypeHint proof (mkAppN (mkConst ``Word) #[(← read).values, nat size, ← list now, mkAppN (mkConst ``rows) #[nat size, a, b, nat (n + 1)]])
    return (now, mkAppN (mkConst ``word_rows) #[(← read).values, nat size, a, b, ← list now, proof])
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    unless (← get).divided.contains (a, b) do
      modify fun made => { made with divided := made.divided.insert (a, b) }
      -- The width as it stands in the claim, so that the parts of the fact are found again.
      let proof := mkApp3 (mkConst ``quotient) (← whnfR (← inferType a)).appArg! a b
      let type ← inferType proof
      let some (_, claim, _) := type.eq? | throwError "a fact about a division has another form"
      modify fun made => { made with facts := made.facts.push (claim, proof) }
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let (as, ha) ← word a (← sizeOf a)
    let (bs, hb) ← word b (← sizeOf b)
    let rs := bs ++ as
    return (rs, ← by_ ``word_append #[ha, hb, ← list rs, ← same rs])
  | (``BitVec.extractLsb', #[_, start, n, a]) =>
    if let (some start, some n) := (← number start, ← number n) then
      return ← one ``word_extract a (fun as => firsts n (as.drop start)) #[nat start, nat n]
  | (``BitVec.setWidth, #[_, _, a]) | (``BitVec.zeroExtend, #[_, _, a]) => return ← one ``word_wider a (firsts size) #[nat size]
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) =>
    if let some n ← number b then return ← one ``word_left a (fun as => firsts size (List.replicate (min n size) 0 ++ as)) #[nat n]
    if (← isWord b) then return ← shift (← shape ``HShiftLeft.hShiftLeft) ``word_left ``word_left_by a b fun as n => firsts size (List.replicate (min n size) 0 ++ as)
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, b]) =>
    if let some n ← number b then return ← one ``word_right a (fun as => firsts size (as.drop n)) #[nat n]
    if (← isWord b) then return ← shift (← shape ``HShiftRight.hShiftRight) ``word_right ``word_right_by a b fun as n => firsts size (as.drop n)
  | (``BitVec.sshiftRight, #[_, a, b]) =>
    if let some n ← number b then return ← one ``word_signed_right a (signed size n) #[nat n]
  | (``BitVec.sshiftRight', #[_, _, a, b]) =>
    return ← shift (mkApp (mkConst ``BitVec.sshiftRight) (nat size)) ``word_signed_right ``word_signed_right_by a b fun as n => signed size n as
  | (``cond, #[_, c, a, b]) =>
    let (s, hc) ← bool c
    let (as, ha) ← word a size
    let (bs, hb) ← word b size
    let (ws, rs) ← picks s as bs
    return (rs, ← by_ ``word_ite #[hc, ha, hb, ← list ws, ← list rs, yes])
  | _ => pure ()
  let (n, ls) ← input (mkApp2 (mkConst ``BitVec.getLsbD) (nat size) x) size
  let env ← mkFreshExprMVar none
  let _ := env
  return (ls, ← by_ ``word_input #[x, nat n, ← list ls, mkApp2 (mkConst ``Eq.refl [1]) (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) (mkApp2 (mkConst ``BitVec.getLsbD) (nat size) x), yes, yes])
where
  signed (size n : Nat) (as : List Nat) : List Nat := firsts size (as.drop n ++ List.replicate size (as.getD (size - 1) 0))
  number (e : Expr) : MetaM (Option Nat) := do
    unless (← whnfR (← inferType e)).isConstOf ``Nat do return none
    return (← instantiateMVars e).nat? <|> e.rawNatLit?
  isWord (e : Expr) : MetaM Bool := return (← whnfR (← inferType e)).isAppOfArity ``BitVec 1

/-- The number of bits, known as a number. -/
partial def sizeOf (x : Expr) : MetaM Nat := do
  let type ← whnfR (← inferType x)
  unless type.isAppOfArity ``BitVec 1 do throwError "not a number of a fixed size:{indentExpr x}"
  match ← evalNat (← instantiateMVars type.appArg!) with
  | some n => return n
  | none => throwError "the number of bits is not known:{indentExpr x}"

/-- The literal of a yes or no and the proof that it is. -/
partial def bool (x : Expr) : M (Nat × Expr) := do
  if let some known := (← get).bools[x]? then return known
  let result ← boolNew x
  modify fun made => { made with bools := made.bools.insert x result }
  return result

partial def boolNew (x : Expr) : M (Nat × Expr) := do
  let two (lemma_ : Name) (a b : Expr) (f : Nat → Nat → M Nat) : M (Nat × Expr) := do
    let (a, ha) ← bool a
    let (b, hb) ← bool b
    let r ← f a b
    return (r, ← by_ lemma_ #[ha, hb, nat r, yes])
  let less (a b : Expr) : M (Nat × Expr) := do
    let size ← sizeOf a
    let (as, ha) ← word a size
    let (bs, hb) ← word b size
    let mut c := 0
    let mut ws := #[]
    for a in as, b in bs do
      let x ← other a b
      let (t, u, d) ← pick x b c
      ws := ws ++ #[x, t, u, d]
      c := d
    return (c, ← by_ ``is_less #[ha, hb, ← list ws.toList, nat c, yes])
  match x.getAppFnArgs with
  | (``Bool.true, #[]) => return (1, ← by_ ``is_true #[])
  | (``Bool.false, #[]) => return (0, ← by_ ``is_false #[])
  | (``Bool.not, #[a]) =>
    let (a, ha) ← bool a
    return (no a, ← by_ ``is_not #[ha, nat (no a), yes])
  | (``Bool.and, #[a, b]) => return ← two ``is_and a b both
  | (``Bool.or, #[a, b]) => return ← two ``is_or a b either
  | (``Bool.xor, #[a, b]) => return ← two ``is_xor a b other
  | (``BEq.beq, #[type, _, a, b]) =>
    if type.isConstOf ``Bool then return ← two ``is_same a b fun a b => return no (← other a b)
    if type.isAppOfArity ``BitVec 1 then
      let size ← sizeOf a
      let (as, ha) ← word a size
      let (bs, hb) ← word b size
      let mut ds := #[]
      for a in as, b in bs do ds := ds.push (← other a b)
      let mut c := 1
      let mut cs := #[]
      for d in ds do
        c ← both c (no d)
        cs := cs.push c
      return (c, ← by_ ``is_equal #[ha, hb, ← list ds.toList, ← list cs.toList, nat c, yes, yes])
  | (``BitVec.ult, #[_, a, b]) => return ← less a b
  | (``BitVec.getLsbD, #[_, a, i]) =>
    if let some i := i.nat? <|> i.rawNatLit? then
      let (as, ha) ← word a (← sizeOf a)
      let r := as.getD i 0
      return (r, ← by_ ``is_bit #[ha, nat i, nat r, yes])
  | (``cond, #[_, c, a, b]) =>
    let (s, hc) ← bool c
    let (a, ha) ← bool a
    let (b, hb) ← bool b
    let (t, u, r) ← pick s a b
    return (r, ← by_ ``is_ite #[hc, ha, hb, nat t, nat u, nat r, yes])
  | _ => pure ()
  let value := mkLambda `i .default (mkConst ``Nat) x
  let (n, ls) ← input value 1
  let l := ls.headD 0
  return (l, ← by_ ``is_input #[x, nat n, nat l, mkApp2 (mkConst ``Eq.refl [1]) (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) value, yes])
end

/-! #### The solver and its refutation -/

register_option Dotnet.bits.show : Bool := { defValue := false, descr := "says how large the refutation of `bit_by_bit` is" }

/-- The clauses that say what the gate `v` computes. -/
def rules (v : Nat) : Nat × Nat × Nat → List (List Nat)
  | (1, a, b) => [[2 * v + 1, a], [2 * v + 1, b], [2 * v, no a, no b]]
  | (2, a, b) => [[2 * v, a, no b], [2 * v, no a, b], [2 * v + 1, a, b], [2 * v + 1, no a, no b]]
  | _ => []

/-- The gates that these literals depend on. -/
def needed (gates : Array (Nat × Nat × Nat)) (roots : List Nat) : Array Bool := Id.run do
  let mut marks := Array.replicate gates.size false
  for l in roots do marks := marks.set! (l / 2) true
  for i in [0:gates.size] do
    let v := gates.size - 1 - i
    if marks[v]! then
      let (kind, a, b) := gates[v]!
      if kind != 0 then marks := (marks.set! (a / 2) true).set! (b / 2) true
  return marks

/-- A clause of the solver: from which clauses it follows. -/
structure Learnt where
  clause : List Nat
  hints : List Nat
deriving Inhabited

def readRefutation (text : String) : Except String (Array (Nat × Learnt)) := do
  let mut found := #[]
  for line in text.splitOn "\n" do
    let parts := (line.splitOn " ").filter (· != "")
    match parts with
    | [] => continue
    | _ :: "d" :: _ => continue
    | id :: rest =>
      let some id := id.toNat? | throw s!"not a clause: {line}"
      let mut clause := #[]
      let mut hints := #[]
      let mut second := false
      for part in rest do
        if part == "0" then
          if second then break
          second := true
        else if second then
          let some hint := part.toNat? | throw s!"a step of another kind: {line}"
          hints := hints.push hint
        else
          let some l := part.toInt? | throw s!"not a literal: {line}"
          clause := clause.push (if l < 0 then 2 * l.natAbs + 1 else 2 * l.natAbs)
      found := found.push (id, { clause := clause.toList, hints := hints.toList })
  return found

def solver : IO System.FilePath := do
  let beside := (← IO.appPath).parent.getD "." / "cadical"
  let beside := beside.withExtension System.FilePath.exeExtension
  return if ← beside.pathExists then beside else "cadical"

/-- An array as a balanced tree. -/
partial def tree (type : Expr) (items : Array Expr) (low : Nat) (high : Nat) : Expr :=
  if high ≤ low + 1 then mkApp2 (mkConst ``RArray.leaf [0]) type items[low]!
  else
    let half := (low + high) / 2
    mkApp4 (mkConst ``RArray.branch [0]) type (nat half) (tree type items low half) (tree type items half high)

/-- One step of a refutation: a clause, and from which it follows, each with the literal that it leaves open. -/
structure Move where
  clause : List Nat
  /-- The gate whose rule it is, or 0. -/
  gate : Nat := 0
  /-- The clauses that the solver names for it. -/
  named : List Nat := []
  hints : List (Nat × Option Nat) := []
deriving Inhabited

/-- Goes through the hints as the kernel will do. Gives back which literal each of them leaves open, and only the hints that are needed. -/
def propagate (clauses : Array Move) (start clause : List Nat) (hints : List Nat) : Except String (List (Nat × Option Nat)) := do
  let mut false_ : Std.HashSet Nat := {}
  for l in start do false_ := false_.insert l
  for l in clause do false_ := false_.insert l
  -- From which hint a literal is known to be false.
  let mut source : Std.HashMap Nat Nat := {}
  let mut moves : Array (Nat × Option Nat) := #[]
  let mut ended := false
  for hint in hints do
    match clauses[hint]!.clause.filter (!false_.contains ·) with
    | [] => moves := moves.push (hint, none); ended := true; break
    | [l] =>
      unless false_.contains (no l) do
        source := source.insert (no l) moves.size
        moves := moves.push (hint, some l)
        false_ := false_.insert (no l)
    | _ => throw "the solver's refutation has a gap"
  unless ended do throw "a step of the solver's refutation has no end"
  let mut used := Array.replicate moves.size false
  used := used.set! (moves.size - 1) true
  for back in [0:moves.size] do
    let i := moves.size - 1 - back
    if used[i]! then
      let (hint, open_) := moves[i]!
      for l in clauses[hint]!.clause do
        if some l != open_ then if let some j := source[l]? then used := used.set! j true
  let mut result := #[]
  for i in [0:moves.size] do if used[i]! then result := result.push moves[i]!
  return result.toList

/-- Finds a refutation: the clauses it needs, in order. The last one is empty. -/
def refute (gates : Array (Nat × Nat × Nat)) (roots : List Nat) (seconds : Nat) : MetaM (Array Move) := do
  let marks := needed gates roots
  let mut clauses : Array Move := roots.toArray.map fun l => { clause := [l] }
  for v in [1:gates.size] do
    if marks[v]! then for clause in rules v gates[v]! do clauses := clauses.push { clause, gate := v }
  let show_ (l : Nat) : String := if l % 2 == 0 then toString (l / 2) else s!"-{l / 2}"
  let mut lines := #[s!"p cnf {gates.size} {clauses.size}"]
  for { clause, .. } in clauses do lines := lines.push (" ".intercalate (clause.map show_) ++ " 0")
  let text ← IO.FS.withTempFile fun file problem => IO.FS.withTempFile fun _ answer => do
    file.putStr ("\n".intercalate lines.toList ++ "\n")
    file.flush
    let out ← Tactic.BVDecide.External.runInterruptible seconds
      { cmd := (← solver).toString, args := #[problem.toString, answer.toString, "--unsat", "--lrat", "--no-binary", "--quiet"] }
    match out with
    | .timeout => throwError "the solver found no answer within {seconds} seconds"
    | .success out =>
      if out.stdout.startsWith "s SATISFIABLE" then throwError "the claim is false for some values, or it needs more than its bits"
      unless out.stdout.startsWith "s UNSATISFIABLE" do throwError "the solver failed: {out.stdout} {out.stderr}"
      IO.FS.readFile answer
  let given := clauses.size
  let mut place : Std.HashMap Nat Nat := {}
  for i in [0:given] do place := place.insert (i + 1) i
  let start := roots.map no
  for (id, step) in ← ofExcept (readRefutation text) do
    let mut hints := #[]
    for hint in step.hints do
      let some i := place[hint]? | throwError "the solver's refutation uses a clause that is not there"
      hints := hints.push i
    place := place.insert id clauses.size
    clauses := clauses.push { clause := step.clause, named := hints.toList }
    if step.clause.isEmpty then break
  unless clauses.back!.clause.isEmpty do throwError "the solver's refutation has no end"
  -- Backwards from the end, only the clauses that are needed, each with the hints that it needs.
  let mut used := Array.replicate clauses.size false
  used := used.set! (clauses.size - 1) true
  for back in [0:clauses.size - given] do
    let i := clauses.size - 1 - back
    if used[i]! then
      let hints ← ofExcept (propagate clauses start clauses[i]!.clause clauses[i]!.named)
      clauses := clauses.modify i fun move => { move with hints }
      for (hint, _) in hints do used := used.set! hint true
  let mut result := #[]
  let mut now := Array.replicate clauses.size 0
  for i in [0:clauses.size] do
    if used[i]! then
      now := now.set! i result.size
      let move := clauses[i]!
      result := result.push { move with hints := move.hints.map fun (hint, l) => (now[hint]!, l) }
  if Dotnet.bits.show.get (← getOptions) then
    let count := result.foldl (fun n move => n + move.hints.length) 0
    logInfo m!"{result.size} clauses, {count} hints"
  return result

/-- The set of these literals as a number. -/
def set (ls : List Nat) : Nat := ls.foldl (fun f l => f ||| (1 <<< l)) 0

/-- The refutation as a proof of `False`. -/
def replay (names : Names) (start : Nat) (falses : Expr) (moves : Array Move) : Expr := Id.run do
  let values := names.values
  let start := nat start
  let sets := moves.map fun move => nat (set move.clause)
  let holds := mkApp (mkConst ``Holds) values
  let last := mkConst ``Hints.last
  let up := mkConst ``Hints.up
  let down := mkConst ``Hints.down
  let knownLast := mkApp (mkConst ``known_last) values
  let knownUp := mkApp (mkConst ``known_up) values
  let knownDown := mkApp (mkConst ``known_down) values
  -- What is known to be false stands first, then the clauses.
  let hints (at_ : Nat) (list : List (Nat × Option Nat)) : Expr × Expr := list.foldr (init := (default, default)) fun (hint, open_) (rest, known) =>
    let clause := sets[hint]!
    let proof := mkBVar (at_ - 1 - hint)
    match open_ with
    | none => (mkApp last clause, mkApp2 knownLast clause proof)
    | some l =>
      let v := nat (l / 2)
      if l % 2 == 0 then (mkApp3 up v clause rest, mkApp5 knownUp v clause rest proof known) else (mkApp3 down v clause rest, mkApp5 knownDown v clause rest proof known)
  let mut proofs := #[]
  let learnt := mkApp (mkConst ``learnt) values
  for i in [0:moves.size] do
    let move := moves[i]!
    if i + 1 == moves.size then
      let (list, known) := hints i move.hints
      proofs := proofs.push (mkAppN (mkConst ``refuted) #[values, start, mkBVar i, list, known, yes])
    else if move.gate != 0 then proofs := proofs.push (mkAppN (mkConst ``rule) #[names.env, names.gates, values, names.runs, nat move.gate, sets[i]!, yes])
    else
      let (list, known) := hints i move.hints
      proofs := proofs.push (mkApp6 learnt start (mkBVar i) sets[i]! list known yes)
  let mut body := proofs.back!
  for back in [1:moves.size] do
    let i := moves.size - 1 - back
    body := mkLet `clause (mkApp holds sets[i]!) proofs[i]! body (nondep := true)
  return mkLet `falses (mkApp2 (mkConst ``AllFalse) values start) falses body (nondep := true)

/-- Closes a goal `False` from the hypotheses of the form `b = true`. -/
def closeGoal (goal : MVarId) (seconds : Nat) : MetaM Unit := goal.withContext do
  let mut claims := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some (_, a, b) := (← instantiateMVars decl.type).eq? then
      if b.isConstOf ``Bool.true then claims := claims.push (a, decl.toExpr)
  let toNat ← mkArrow (mkConst ``Nat) (mkConst ``Bool)
  let envType ← mkArrow (mkConst ``Nat) toNat
  let gatesType ← mkArrow (mkConst ``Nat) (mkConst ``Gate)
  let proof ← withLocalDeclD `env envType fun env => withLocalDeclD `gates gatesType fun g => withLocalDeclD `values toNat fun values => do
    withLocalDeclD `runs (mkApp3 (mkConst ``Runs) env g values) fun h => do
      let started ← IO.monoMsNow
      let (roots, made) ← (do
        let mut roots : Array (Nat × Expr × Expr) := #[]
        for (claim, proof) in claims do
          let (l, is) ← bool claim
          roots := roots.push (l, ← instantiateMVars is, proof)
        let mut next := 0
        while next < (← get).facts.size do
          let (claim, proof) := (← get).facts[next]!
          let (l, is) ← bool claim
          roots := roots.push (l, ← instantiateMVars is, proof)
          next := next + 1
        pure (roots.filter (·.1 != 1))
        : M _).run { env, gates := g, values, runs := h } |>.run {}
      let finish (inner : Expr) (made : Made) : MetaM Expr := do
        let items := made.gates.map fun (kind, a, b) => mkApp2 (mkConst (if kind == 0 then ``Gate.input else if kind == 1 then ``Gate.and else ``Gate.xor)) (nat a) (nat b)
        let inputs := if made.inputs.isEmpty then #[mkLambda `i .default (mkConst ``Nat) (mkConst ``Bool.false)] else made.inputs
        let gatesTree := mkApp2 (mkConst ``RArray.get [0]) (mkConst ``Gate) (tree (mkConst ``Gate) items 0 items.size)
        let envTree := mkApp2 (mkConst ``RArray.get [0]) toNat (tree toNat inputs 0 inputs.size)
        let whole ← mkLambdaFVars #[values, h] inner
        let whole := (whole.abstract #[env, g]).instantiateRev #[envTree, gatesTree]
        return mkApp3 (mkConst ``close) envTree gatesTree whole
      if let some (_, is, proof) := roots.find? (·.1 == 0) then
        return ← finish (← mkAppM ``trivial_ #[h, is, proof]) made
      let start := roots.toList.map (·.1)
      for i in [0:roots.size], (l, is, proof) in roots do
        if let some (_, is', proof') := (roots.extract (i + 1) roots.size).find? (·.1 == no l) then
          return ← finish (← mkAppM ``against #[is, proof, is', proof', yes]) made
      let circuit ← IO.monoMsNow
      let moves ← refute made.gates start seconds
      let solved ← IO.monoMsNow
      -- Only the claims that the refutation looks at.
      let looked := moves.foldl (fun f move => f ||| set move.clause) 0
      let mut falses := mkApp (mkConst ``allFalse_none) values
      let mut mask := 0
      for (l, is, proof) in roots do
        if looked.testBit (no l) then
          let some (_, x, _) := (← inferType proof).eq? | throwError "a claim has another form"
          let next := mask ||| (1 <<< no l)
          falses := mkAppN (mkConst ``allFalse_claim) #[values, nat l, nat mask, nat next, x, is, proof, falses, yes]
          mask := next
      if Dotnet.bits.show.get (← getOptions) then
        logInfo m!"{made.gates.size} gates, circuit {circuit - started} ms, solver {solved - circuit} ms"
      finish (replay { env, gates := g, values, runs := h } mask falses moves) made
  goal.assign proof

end Dotnet.Bits.Make

/-- Proves a claim about numbers of a fixed size, bit by bit: a SAT solver finds the proof and the kernel checks it. It needs no axiom beside the usual ones. -/
elab "bit_by_bit" : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| bv_normalize))
  for goal in ← Lean.Elab.Tactic.getGoals do Dotnet.Bits.Make.closeGoal goal 60
  Lean.Elab.Tactic.setGoals []

/-! ### From claims about methods to claims about bits -/

namespace Dotnet
theorem int_le {w : Nat} (x : BitVec w) (c : Int) (h : (BitVec.ofInt w c).toInt = c) : (c ≤ x.toInt) = ((BitVec.ofInt w c).sle x = true) := by rw [BitVec.sle_iff_toInt_le, h]
theorem int_lt {w : Nat} (x : BitVec w) (c : Int) (h : (BitVec.ofInt w c).toInt = c) : (c < x.toInt) = ((BitVec.ofInt w c).slt x = true) := by rw [BitVec.slt_iff_toInt_lt, h]
theorem le_int {w : Nat} (x : BitVec w) (c : Int) (h : (BitVec.ofInt w c).toInt = c) : (x.toInt ≤ c) = (x.sle (BitVec.ofInt w c) = true) := by rw [BitVec.sle_iff_toInt_le, h]
theorem lt_int {w : Nat} (x : BitVec w) (c : Int) (h : (BitVec.ofInt w c).toInt = c) : (x.toInt < c) = (x.slt (BitVec.ofInt w c) = true) := by rw [BitVec.slt_iff_toInt_lt, h]
theorem nat_le {w : Nat} (x : BitVec w) (c : Nat) (h : (BitVec.ofNat w c).toNat = c) : (c ≤ x.toNat) = ((BitVec.ofNat w c).ule x = true) := by rw [BitVec.ule_iff_toNat_le, h]
theorem nat_lt {w : Nat} (x : BitVec w) (c : Nat) (h : (BitVec.ofNat w c).toNat = c) : (c < x.toNat) = ((BitVec.ofNat w c).ult x = true) := by rw [BitVec.ult_iff_toNat_lt, h]
theorem le_nat {w : Nat} (x : BitVec w) (c : Nat) (h : (BitVec.ofNat w c).toNat = c) : (x.toNat ≤ c) = (x.ule (BitVec.ofNat w c) = true) := by rw [BitVec.ule_iff_toNat_le, h]
theorem lt_nat {w : Nat} (x : BitVec w) (c : Nat) (h : (BitVec.ofNat w c).toNat = c) : (x.toNat < c) = (x.ult (BitVec.ofNat w c) = true) := by rw [BitVec.ult_iff_toNat_lt, h]

/-- Limits given as plain numbers become limits of fixed-size ones. -/
macro "limits" : tactic => `(tactic|
  (try simp only [← BitVec.sle_iff_toInt_le, ← BitVec.slt_iff_toInt_lt, ← BitVec.ule_iff_toNat_le, ← BitVec.ult_iff_toNat_lt] at *
   try simp (disch := decide) only [int_le, int_lt, le_int, lt_int, nat_le, nat_lt, le_nat, lt_nat] at *))

macro "way_by_way" : tactic => `(tactic|
  ((try simp only [Outcome.value_bind, Outcome.throws_bind]) <;> (repeat' (split <;> try simp only [Outcome.value_bind, Outcome.throws_bind])) <;>
   (try simp only [Outcome.value.injEq, Outcome.throws.injEq, reduceCtorEq, Prod.mk.injEq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq])))
/-- Counts of bits become sums of single bits and choices between known numbers. -/
macro "counts" : tactic => `(tactic|
  (simp only [BitOperations.popCount32, BitOperations.popCount64, BitOperations.leadingZeros32, BitOperations.leadingZeros64, BitOperations.trailingZeros32, BitOperations.trailingZeros64] at *
   simp only [BitOperations.ones, BitOperations.zerosAbove, BitOperations.zerosBelow, Nat.reduceAdd, Nat.reducePow, Nat.reduceSub, Nat.zero_add] at *))
/-! ### Tables in the code -/

end Dotnet

namespace Dotnet.Table
open Lean Meta Simp

/-- What stands at a place of a list, asked bit by bit: the bits `b` are those of the place, from the highest one down. -/
def pick {α : Type} (d : α) (b : Nat → Bool) : Nat → List α → α
  | _, [] => d
  | 0, a :: _ => a
  | k + 1, a :: as => bif b k then pick d b k ((a :: as).drop (2 ^ k)) else pick d b k ((a :: as).take (2 ^ k))

/-- The same for a place with more bits than the list has places. -/
def above {α : Type} (d : α) (b : Nat → Bool) (n : Nat) (low : α) : Nat → α
  | 0 => low
  | m + 1 => bif b (n + m) then d else above d b n low m

theorem mod_two_pow_succ (x k : Nat) : x % 2 ^ (k + 1) = x % 2 ^ k + (bif x.testBit k then 2 ^ k else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> rw [h] <;> simp

theorem pick_eq {α : Type} (d : α) (x : Nat) : ∀ k (l : List α), pick d x.testBit k l = if l.length ≤ x % 2 ^ k then d else l.getD (x % 2 ^ k) d := by
  intro k
  induction k with
  | zero => intro l; cases l <;> simp [pick, Nat.mod_one]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [pick]
    | cons a as =>
      rw [pick, mod_two_pow_succ]
      have small : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      cases x.testBit k with
      | true =>
        simp only [Bits.pick_true, ih, List.length_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm (2 ^ k)]
        congr 1
        simp only [eq_iff_iff]; omega
      | false =>
        simp only [Bits.pick_false, ih, List.length_take, List.getD_eq_getElem?_getD, Nat.add_zero, List.getElem?_take, small, ite_true]
        congr 1
        simp only [eq_iff_iff]; omega

theorem pick_right {α : Type} (d : α) (x : Nat) (k : Nat) (l : List α) : pick d x.testBit k l = l.getD (x % 2 ^ k) d := by
  rw [pick_eq]
  split
  · rename_i h; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
  · rfl

theorem above_right {α : Type} (d low : α) (x n : Nat) : ∀ m, above d x.testBit n low m = if x % 2 ^ (n + m) < 2 ^ n then low else d := by
  intro m
  induction m with
  | zero => simp [above, Nat.mod_lt _ (Nat.two_pow_pos n)]
  | succ m ih =>
    rw [above, ← Nat.add_assoc, mod_two_pow_succ, ih]
    have : 2 ^ n ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by decide) (by omega)
    cases x.testBit (n + m) with
    | true => simp only [Bits.pick_true]; split
              · omega
              · rfl
    | false => simp only [Bits.pick_false, Nat.add_zero]

/-- Reading a table is a choice by the bits of the place. -/
theorem read {α : Type} {w : Nat} (t : Array α) (l : List α) (x : BitVec w) (d r : α) (n m : Nat) (is : t = l.toArray) (wide : Nat.beq (n + m) w = true) (long : Nat.ble l.length (2 ^ n) = true)
    (k : above d x.getLsbD n (pick d x.getLsbD n l) m = r) : t.getD x.toNat d = r := by
  subst is
  have wide : n + m = w := Nat.eq_of_beq_eq_true wide
  have long : l.length ≤ 2 ^ n := Nat.le_of_ble_eq_true long
  have small : x.toNat < 2 ^ (n + m) := by rw [wide]; exact x.isLt
  have bits : x.getLsbD = x.toNat.testBit := by funext i; exact (BitVec.testBit_toNat x).symm
  rw [← k, bits, pick_right, above_right, Nat.mod_eq_of_lt small]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]
  · rename_i h; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem joined {α : Type} {a b : Array α} {l m r : List α} (ha : a = l.toArray) (hb : b = m.toArray) (k : l ++ m = r) : a.append b = r.toArray := by
  subst ha hb k; simp [Array.append_eq_append]

theorem size {α : Type} {t : Array α} {l : List α} (n : Nat) (is : t = l.toArray) (k : Nat.beq l.length n = true) : t.size = n := by
  subst is; simpa using Nat.eq_of_beq_eq_true k

/-- The parts of a table in the code, with the proof that they are the list. -/
partial def parts? (type : Expr) (t : Expr) : MetaM (Option (Array Expr × Expr × Expr)) := do
  match t.getAppFnArgs with
  | (``List.toArray, #[_, l]) =>
    let some (_, all) := l.listLit? | return none
    return some (all.toArray, l, mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Array [0]) type) t)
  | (``Array.append, #[_, a, b]) =>
    let some (as, l, ha) ← parts? type a | return none
    let some (bs, m, hb) ← parts? type b | return none
    let all := as ++ bs
    if all.size > 4096 then return none
    let r ← mkListLit type all.toList
    let same := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) type) r
    return some (all, r, mkAppN (mkConst ``joined) #[type, a, b, l, m, r, ha, hb, same])
  | _ => return none

def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- How many places a table in the code has. -/
simproc_decl tableSize (Array.size _) := fun e => do
  let (``Array.size, #[type, t]) := e.getAppFnArgs | return .continue
  let some (all, l, is) ← parts? type t | return .continue
  let n := mkNatLit all.size
  return .done { expr := n, proof? := some (mkAppN (mkConst ``size) #[type, t, l, n, is, yes]) }

/-- A read from a table in the code. The highest bits come first, and those that no place of the table has lead to what is there beside it. -/
simproc_decl tableRead (Array.getD _ _ _) := fun e => do
  let (``Array.getD, #[type, t, i, d]) := e.getAppFnArgs | return .continue
  let (``BitVec.toNat, #[w, x]) := i.getAppFnArgs | return .continue
  let some width ← getNatValue? w | return .continue
  let some (all, l, is) ← parts? type t | return .continue
  if all.size > 1024 then return .continue
  let n := min width (if all.size ≤ 1 then 0 else (all.size - 1).log2 + 1)
  if all.size > 2 ^ n then return .continue
  let bit k := mkApp3 (mkConst ``BitVec.getLsbD) w x (mkNatLit k)
  let choose k a b := mkApp4 (mkConst ``cond [1]) type (bit k) a b
  let rec tree (k : Nat) (all : Array Expr) : Expr := if h : all.size = 0 then d else match k with
    | 0 => all[0]
    | k + 1 => choose k (tree k (all.extract (2 ^ k) all.size)) (tree k (all.extract 0 (2 ^ k)))
  let r := (List.range (width - n)).foldl (fun low m => choose (n + m) d low) (tree n all)
  let same := mkApp2 (mkConst ``Eq.refl [1]) type r
  return .done { expr := r, proof? := some (mkAppN (mkConst ``read) #[type, w, t, l, x, d, r, mkNatLit n, mkNatLit (width - n), is, yes, yes, same]) }
end Dotnet.Table

namespace Dotnet
/-- What a method reads from a table in its code becomes a choice by the bits of the place. -/
macro "tables" : tactic => `(tactic| simp only [Table.tableSize, Table.tableRead] at *)
/-- What white space is becomes comparisons of numbers. -/
macro "white_space" : tactic => `(tactic| simp only [Unicode.isWhiteSpace] at *)
macro "by_its_bits" : tactic => `(tactic| ((try simp only [Outcome.value_bind, Outcome.throws_bind]) <;> (try tables) <;> way_by_way <;> (try limits) <;> (first | done | ((try white_space) <;> (try counts) <;> bit_by_bit))))

theorem Text.is_null (t : Text) : (t = .null) = (t.isNull = true) := by cases t <;> simp
theorem Text.is_empty (t : Text) (small : t.units.size < 2147483648) : (t = .of #[]) = (t.isNull = false ∧ BitVec.ofNat 32 t.units.size = 0#32) := by
  cases t with
  | null => simp
  | of units =>
    simp only [Text.units] at small
    simp only [Text.of.injEq, Text.isNull, true_and, Text.units, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod, ← Array.size_eq_zero_iff, eq_iff_iff]
    omega
/-- For claims about texts: every question that the methods ask is answered both ways, and what is left is about numbers. -/
macro "by_its_texts" : tactic => `(tactic|
  (way_by_way <;> (try simp only [Bool.not_eq_true, Bool.not_eq_true', Text.is_null] at *) <;>
    (try simp (disch := assumption) only [Text.is_empty] at *) <;>
    first
    | done
    | (simp_all; done)
    | (simp only [eq_comm]; done)
    | ((try simp_all) <;> (repeat' split) <;> (try simp_all) <;> first | done | (simp only [eq_comm]; done) | by_its_bits)))

/-- For claims about texts that are compared without regard to case: every question becomes one about single characters, each with a name. -/
macro "by_its_characters" : tactic => `(tactic| (in_any_case; try sizes_in_bits; try characters; first | (equal_texts; by_its_bits) | by_its_bits | by_its_texts))


theorem and_int {w : Nat} (x c : BitVec w) (small : 2 * c.toNat < 2 ^ w) : (x &&& c).toInt = (x &&& c).toNat := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_and]
  have : x.toNat &&& c.toNat ≤ c.toNat := Nat.and_le_right
  split <;> omega

theorem overflow32 (x y : BitVec 32) : x.sdivOverflow y = (decide (x.toInt = -2147483648) && decide (y.toInt = -1)) := by
  rw [BitVec.sdivOverflow_eq]; simp only [← BitVec.toInt_inj]; rfl
theorem overflow64 (x y : BitVec 64) : x.sdivOverflow y = (decide (x.toInt = -9223372036854775808) && decide (y.toInt = -1)) := by
  rw [BitVec.sdivOverflow_eq]; simp only [← BitVec.toInt_inj]; rfl

/-- A quotient lies between two numbers when the number divided lies between their products. -/
theorem quotient_most {a b : Int} (c : Int) (pos : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have := Int.ediv_le_ediv pos h; rwa [Int.mul_ediv_cancel _ (by omega)] at this
theorem quotient_least {a b : Int} (c : Int) (pos : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have := Int.ediv_le_ediv pos h; rwa [Int.mul_ediv_cancel _ (by omega)] at this

/-- A mask with the highest bit off gives a number that is not negative. -/
macro "masks" : tactic => `(tactic| try simp (disch := decide) only [overflow32, overflow64, ← BitVec.toInt_inj, and_int] at *)

namespace Quotients
open Lean Meta Elab Tactic
def prove (claim : Expr) : TacticM (Option Expr) := do
  let goal ← mkFreshExprMVar claim
  let before ← getGoals
  try
    setGoals [goal.mvarId!]
    evalTactic (← `(tactic| omega))
    setGoals before
    return some (← instantiateMVars goal)
  catch _ => setGoals before; return none
def add (fact : Expr) : TacticM Unit := liftMetaTactic fun g => do
  let (_, g) ← (← g.assert `between (← inferType fact) fact).intro1P
  return [g]
end Quotients

open Lean Meta Elab Tactic in
/-- Adds what is known of each quotient of two numbers that are both unknown: between which of the numbers in the claim it lies. -/
elab "quotients" : tactic => withMainContext do
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  let numbers ← IO.mkRef (#[0] : Array Int)
  let note (type : Expr) : MetaM Unit := do
    (← instantiateMVars type).forEach fun e => do
      if e.hasLooseBVars then return
      if let some n := e.int? then unless (← numbers.get).contains n do numbers.modify (·.push n)
      if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 0).isConstOf ``Int then
        let (a, b) := (e.getArg! 4, e.getArg! 5)
        if b.int?.isNone && !(← found.get).contains (a, b) then found.modify (·.push (a, b))
  note (← getMainTarget)
  for d in ← getLCtx do unless d.isImplementationDetail do note d.type
  for (a, b) in ← found.get do
    let some pos ← Quotients.prove (← mkAppM ``LT.lt #[mkIntLit 0, b]) | continue
    for c in ← numbers.get do
      let c := toExpr c
      let product ← mkAppM ``HMul.hMul #[c, b]
      if let some h ← Quotients.prove (← mkAppM ``LE.le #[a, product]) then Quotients.add (← mkAppOptM ``quotient_most #[a, b, c, pos, h])
      if let some h ← Quotients.prove (← mkAppM ``LE.le #[product, a]) then Quotients.add (← mkAppOptM ``quotient_least #[a, b, c, pos, h])
macro "both_ways" : tactic => `(tactic| first | refine Bool.eq_iff_iff.mpr ?_ | skip)
/-- For claims about sums, limits and division by known numbers. -/
macro "by_its_numbers" : tactic => `(tactic| (way_by_way <;> numbers))
theorem set_same {α : Type} {a b : Array α} {i j : Nat} {x y : α} (arrays : a = b) (places : i = j) (values : x = y) : a.setIfInBounds i x = b.setIfInBounds j y := by
  rw [arrays, places, values]
theorem push_same {α : Type} {a b : Array α} {x y : α} (arrays : a = b) (values : x = y) : a.push x = b.push y := by rw [arrays, values]
theorem read_same {α : Type} {a b : Array α} {i j : Nat} {h : i < a.size} {k : j < b.size} (arrays : a = b) (places : i = j) : a.getInternal i h = b.getInternal j k := by subst arrays; subst places; rfl
theorem same_below {w n : Nat} {x y : BitVec w} (below : x.toNat < n) (above : ¬ y.toNat < n) (same : x = y) : False := by subst same; exact above below
/-- Arrays are the same when the same values were written to the same places, one after the other. What is read is the same when the places are. -/
macro "part_by_part" : tactic => `(tactic|
  repeat' (first | rfl | (with_reducible refine And.intro ?_ ?_) | (with_reducible refine set_same ?_ ?_ ?_) | (with_reducible refine push_same ?_ ?_) | (with_reducible refine read_same ?_ ?_) |
    (with_reducible refine congrArg BitVec.toNat ?_)))
/-- For two methods that write to arrays or read from them, with values and places that are calculated in two ways. -/
macro "by_its_places" : tactic => `(tactic| (way_by_way <;> part_by_part <;> first | by_its_bits | by_its_numbers | (with_reducible refine same_below ‹_› ‹_› ?_; by_its_bits)))
theorem getD_reversed {α : Type} (a : Array α) (i : Nat) (d : α) : a.reverse.getD i d = if i < a.size then a.getD (a.size - 1 - i) d else d := by
  simp only [Array.getD_eq_getD_getElem?]
  split
  · next h => rw [Array.getElem?_reverse h]
  · next h => rw [Array.getElem?_eq_none (by simpa using h)]; rfl
theorem copy_whole {α : Type} (a into : Array α) (n : Nat) (h : n = a.size) (g : into.size = n) : copy a 0 into 0 n = a := by
  rw [copy_all a 0 n into g]; subst h; simp
/-- `getD`, kept whole from a tactic that would look inside and find two cases. -/
@[irreducible] def valueAt {α : Type} (a : Array α) (d : α) (i : Nat) : α := a.getD i d
theorem getD_is {α : Type} (a : Array α) (i : Nat) (d : α) : a.getD i d = valueAt a d i := by unfold valueAt; rfl
/-- For arrays that were sorted, turned round or copied: how long they are, and what stands where in one that was turned round. -/
macro "by_its_order" : tactic => `(tactic|
  (simp (disch := (simp only [Array.size_replicate, BitVec.toNat_ofNat, Nat.reducePow] <;> omega)) only [size_sortBy, Array.size_reverse, size_copy, Array.size_replicate, getD_reversed, copy_whole, BitVec.reduceToNat] <;>
    (try simp only [getD_is]) <;> way_by_way <;> first | rfl | numbers | (refine congrArg (valueAt _ _) ?_; numbers)))
/-- The same with masks, claims of the form "if and only if", and division by unknown numbers. -/
macro "by_its_quotients" : tactic => `(tactic|
  (way_by_way <;> masks <;> both_ways <;> (try as_numbers) <;> (repeat' split) <;> (try as_numbers) <;> (try omega) <;> ranges <;> unwrap <;> (repeat' split) <;> (try omega) <;>
    quotients <;> (try unwrap) <;> (repeat' split) <;> omega))
open Lean Meta Elab Tactic in
/-- `look_at_every x (low) count k with every_case`: the goal for each number of the `count` ones from `low` on. The kernel looks at them. -/
elab "look_at_every " x:ident low:term:max count:num k:num " with " rule:ident : tactic => withMainContext do
  let some (_, claim, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? | throwError "The goal is no equation."
  let condition ← Term.exprToSyntax (← mkLambdaFVars #[← getFVarId x >>= fun v => pure (mkFVar v)] claim)
  evalTactic (← `(tactic| (refine $rule $condition $low $count $k (by decide) ?_ $x (by omega) (by omega); decide +kernel)))
/-- For two folds over the same elements that build up the same: the same step, and the same beginning. -/
macro "steps_agree" : tactic => `(tactic|
  first
  | rfl
  | (refine folds_same (fun s x => ?_) _ ?_ <;> first | rfl | by_its_bits | by_its_numbers | by_its_places)
  | by_its_bits)
theorem neg_nat {w : Nat} (x : BitVec w) (h : x.toNat ≠ 0) : (-x).toNat = 2 ^ w - x.toNat := by
  rw [BitVec.toNat_neg, Nat.mod_eq_of_lt]; have := x.isLt; omega
theorem rest_and_one {w : Nat} (x d k : BitVec w) (h : d.toNat ≠ 0) (fits : d.toNat - 1 + k.toNat < 2 ^ w) : (x % d + k).toNat = x.toNat % d.toNat + k.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_umod, Nat.mod_eq_of_lt]
  have := Nat.mod_lt x.toNat (Nat.pos_of_ne_zero h); omega
/-- For remainders by a number that is not known, when it is the same on both sides: what is taken away or added in whole numbers of it does not matter. -/
macro "by_its_rests" : tactic => `(tactic|
  (way_by_way <;> (repeat' (refine Decidable.or_iff_not_imp_left.mpr fun _ => ?_)) <;> (try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.zero_mod] at *) <;> ranges <;>
    (try simp (disch := first | assumption | omega | (simp only [BitVec.toNat_ofNat]; omega)) only [BitVec.toNat_umod, neg_nat, rest_and_one, ← Nat.mod_eq_sub_mod, Nat.mod_add_mod, Nat.add_mod_mod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]) <;> first | rfl | omega))

open Lean Meta Elab Tactic in
/-- Replaces each `BitVec` local `let` binding with a variable and its `toNat`/`toInt` equations (in topological order) so repeated uses are not copied. -/
elab "freeze_lets" : tactic => do
  let mut g ← getMainGoal
  let fvars ← g.withContext do
    let mut ids := #[]
    for d in ← getLCtx do
      if !d.isImplementationDetail && d.isLet then ids := ids.push d.fvarId
    pure ids
  for id in fvars do
    g ← g.withContext do
      let some d := (← getLCtx).find? id | return g
      let some val := d.value? | return g
      if (← instantiateMVars d.type).isAppOfArity ``BitVec 1 then
        let fv := mkFVar id
        let eqNat ← mkEq (← mkAppM ``BitVec.toNat #[fv]) (← mkAppM ``BitVec.toNat #[val])
        let (_, g) ← (← g.assert (d.userName.appendAfter "_nat") eqNat (← mkEqRefl (← mkAppM ``BitVec.toNat #[fv]))).intro1P
        let eqInt ← mkEq (← mkAppM ``BitVec.toInt #[fv]) (← mkAppM ``BitVec.toInt #[val])
        let (_, g) ← (← g.assert (d.userName.appendAfter "_int") eqInt (← mkEqRefl (← mkAppM ``BitVec.toInt #[fv]))).intro1P
        return g
      else return g
  for id in fvars.reverse do
    g ← g.withContext do
      let some d := (← getLCtx).find? id | return g
      if d.isLet && (← instantiateMVars d.type).isAppOfArity ``BitVec 1 then g.clearValue id
      else return g
  replaceMainGoal [g]

open Lean Meta Elab Tactic in
/-- Adds the plain unsigned and signed bounds (without disjunctions) for every fixed-size number named in the goal or context. -/
elab "bv_bounds" : tactic => withMainContext do
  let atoms ← IO.mkRef (#[] : Array Expr)
  let note (type : Expr) : MetaM Unit := do
    (← instantiateMVars type).forEach fun e => do
      if (e.isAppOfArity ``BitVec.toInt 2 || e.isAppOfArity ``BitVec.toNat 2) && !e.hasLooseBVars then
        unless (← atoms.get).any (·.appArg! == e.appArg!) do atoms.modify (·.push e)
  note (← getMainTarget)
  for d in ← getLCtx do
    unless d.isImplementationDetail do note d.type
  for a in ← atoms.get do
    let some w ← getNatValue? (← instantiateMVars a.appFn!.appArg!) | continue
    let found := match w with | 8 => some ``bounds8 | 16 => some ``bounds16 | 32 => some ``bounds32 | 64 => some ``bounds64 | _ => none
    let some theorem_ := found | continue
    liftMetaTactic fun g => do
      let proof := mkApp (mkConst theorem_) a.appArg!
      return [(← (← g.assert `bound (← inferType proof) proof).intro1P).2]

/-- For claims with chains of local `let` definitions and 62-bit packed values (such as `DateTime`): keeps `let` bindings linear and decides each branch as plain numbers. -/
macro "by_its_steps" : tactic => `(tactic| (
  (try extract_lets)
  freeze_lets
  (try simp (config := { zetaDelta := true }) only at *)
  way_by_way
  all_goals first
    | rfl
    | ((try extract_lets)
       freeze_lets
       (try simp (config := { zetaDelta := true }) only at *)
       (try simp only [xor_shl2_eq_zero, low64_62, high64_62, toInt_low64_62, shr62_setWidth32_toNat, shr62_setWidth32_toInt] at *)
       (try as_numbers)
       (try simp only [low64_62, high64_62, toInt_low64_62, shr62_setWidth32_toNat, shr62_setWidth32_toInt, Nat.reducePow] at *)
       bv_bounds
       first
       | omega
       | ((try simp (disch := omega) only [fits8, fits16, fits32, fits64] at *)
          first
          | omega
          | ((try simp (disch := omega) only [toInt_eq_toNat_64, toInt_eq_toNat_32, toInt_eq_toNat_nonneg_64, toInt_eq_toNat_nonneg_32, toNat_or_and_high62, toNat_or_shl62, kind_mask_nat, kind_mask_toInt, fits8, fits16, fits32, fits64] at *)
             first
             | omega
             | ((try simp (disch := omega) only [toInt_eq_toNat_64, toInt_eq_toNat_32, toInt_eq_toNat_nonneg_64, toInt_eq_toNat_nonneg_32, kind_mask_nat, kind_mask_toInt] at *)
                first
                | omega
                | ((try (repeat' split)) <;> omega)))))))
/-- For lists that grow by one element at their end: a loop over the longer list is the one over the shorter list and one step more. -/
syntax "grown" "[" Lean.Parser.Tactic.simpLemma,* "]" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "grown" "[" Lean.Parser.Tactic.simpLemma,* "]" "at" ident : tactic
macro_rules
  | `(tactic| grown [$names,*] [$facts,*]) => `(tactic|
      ((try simp (disch := first | assumption | (simp; done) | (simp only [Array.size_push]; omega)) only [$names,*, $facts,*, List.drop_zero, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Array.size_push, List.size_toArray, List.length_nil, Outcome.value_bind, Outcome.throws_bind, Outcome.bind_ite, Outcome.returns_ite, Outcome.value_returns, Outcome.throws_returns, Outcome.value.injEq,
          decide_eq_true_eq, decide_true, ite_true, and_true, true_and, Nat.le_refl])))
  | `(tactic| grown [$names,*] at $h:ident) => `(tactic|
      (try simp (disch := first | assumption | (simp; done)) only [$names,*, List.drop_zero, Outcome.value_bind, Outcome.throws_bind, Outcome.value.injEq, decide_eq_true_eq] at $h:ident))
/-- What is left of a round after that, one branch and one fact after the other. -/
macro "grown_rest" : tactic => `(tactic|
  ((repeat' (first | split | refine And.intro ?_ ?_)) <;> first | rfl | assumption | omega | (simp; done) | by_its_bits | by_its_numbers))

/-! ### Two runs side by side -/

/-- What holds of the results of two calls, if both return. -/
def Both {α β : Type} (x : Outcome α) (y : Outcome β) (claim : α → β → Prop) : Prop := x.ifReturns fun a => y.ifReturns (claim a)

namespace Both
variable {α β γ δ : Type}
theorem value {a : α} {b : β} {q : α → β → Prop} (h : q a b) : Both (.value a) (.value b) q := h
theorem throws {x : Exn} {y : Outcome β} {q : α → β → Prop} : Both (.throws x) y q := trivial
theorem unfinished {y : Outcome β} {q : α → β → Prop} : Both .unfinished y q := trivial
theorem all {y : Outcome β} {r : β → Prop} (h : ∀ b, r b) : y.ifReturns r := by cases y <;> simp [h]
theorem second_throws {x : Outcome α} {e : Exn} {q : α → β → Prop} : Both x (.throws e) q := all fun _ => trivial
theorem second_unfinished {x : Outcome α} {q : α → β → Prop} : Both x .unfinished q := all fun _ => trivial
theorem first_value {a : α} {y : Outcome β} {q : α → β → Prop} (h : y.ifReturns (q a)) : Both (.value a) y q := h
theorem second_value {x : Outcome α} {b : β} {q : α → β → Prop} (h : x.ifReturns fun a => q a b) : Both x (.value b) q := h
theorem same_if {c d : Prop} [Decidable c] [Decidable d] {x y : Outcome α} {z w : Outcome β} {q : α → β → Prop} (same : c = d)
    (yes : c → Both x z q) (no : ¬c → Both y w q) : Both (if c then x else y) (if d then z else w) q := by
  subst same; by_cases h : c <;> simp only [h, ite_true, ite_false]
  · exact yes h
  · exact no h
theorem first_if {c : Prop} [Decidable c] {x y : Outcome α} {z : Outcome β} {q : α → β → Prop} (yes : c → Both x z q) (no : ¬c → Both y z q) :
    Both (if c then x else y) z q := by
  by_cases h : c <;> simp only [h, ite_true, ite_false]
  · exact yes h
  · exact no h
theorem second_if {d : Prop} [Decidable d] {x : Outcome α} {z w : Outcome β} {q : α → β → Prop} (yes : d → Both x z q) (no : ¬d → Both x w q) :
    Both x (if d then z else w) q := by
  by_cases h : d <;> simp only [h, ite_true, ite_false]
  · exact yes h
  · exact no h
theorem same_call {x y : Outcome γ} {f : γ → Outcome α} {g : γ → Outcome β} {q : α → β → Prop} (same : x = y) (next : ∀ a, Both (f a) (g a) q) : Both (x.bind f) (y.bind g) q := by
  subst same; cases x with
  | value a => exact next a
  | throws e => trivial
  | unfinished => trivial
theorem call {x : Outcome γ} {y : Outcome δ} {f : γ → Outcome α} {g : δ → Outcome β} {q : α → β → Prop} (h : Both x y fun a b => Both (f a) (g b) q) : Both (x.bind f) (y.bind g) q :=
  two_bind (middle := fun a b => Both (f a) (g b) q) h fun _ _ h => h
theorem call_same {x y : Outcome γ} {f : γ → Outcome α} {g : γ → Outcome β} {q : α → β → Prop} (h : Both x y fun a b => a = b) (next : ∀ a, Both (f a) (g a) q) : Both (x.bind f) (y.bind g) q :=
  two_bind (middle := fun a b => a = b) h fun a _ h => h ▸ next a
/-- What a method gives in both runs, said once by a theorem of its own. -/
theorem known_call {x : Outcome γ} {y : Outcome δ} {f : γ → Outcome α} {g : δ → Outcome β} {q : α → β → Prop} {r : γ → δ → Prop} (h : Both x y r) (next : ∀ a b, r a b → Both (f a) (g b) q) : Both (x.bind f) (y.bind g) q :=
  two_bind h next
theorem known_result {x : Outcome α} {y : Outcome β} {q r : α → β → Prop} (h : Both x y r) (next : ∀ a b, r a b → q a b) : Both x y q :=
  Outcome.ifReturns_mono h fun a h => Outcome.ifReturns_mono h fun b h => next a b h
theorem first_call {x : Outcome γ} {f : γ → Outcome α} {y : Outcome β} {q : α → β → Prop} (h : x.ifReturns fun a => Both (f a) y q) : Both (x.bind f) y q := by
  unfold Both; rw [Outcome.bind_ifReturns]; exact h
theorem second_call {x : Outcome α} {y : Outcome γ} {f : γ → Outcome β} {q : α → β → Prop} (h : y.ifReturns fun a => Both x (f a) q) : Both x (y.bind f) q := by
  cases x with
  | value a => simp only [Both, Outcome.value_ifReturns, Outcome.bind_ifReturns] at *; exact h
  | throws e => trivial
  | unfinished => trivial
/-- Two runs that have nothing to do with each other any more. -/
theorem apart {x : Outcome α} {y : Outcome β} {q : α → β → Prop} {p : α → Prop} (first : x.ifReturns p) (second : ∀ a, p a → y.ifReturns (q a)) : Both x y q :=
  Outcome.ifReturns_mono first second

theorem alone_if {c : Prop} [Decidable c] {x y : Outcome α} {r : α → Prop} (yes : c → x.ifReturns r) (no : ¬c → y.ifReturns r) : (if c then x else y).ifReturns r :=
  (returns_if c x y r).mpr ⟨yes, no⟩
theorem alone_call {x : Outcome γ} {f : γ → Outcome α} {r : α → Prop} (h : x.ifReturns fun a => (f a).ifReturns r) : (x.bind f).ifReturns r := by
  rw [Outcome.bind_ifReturns]; exact h
end Both

namespace Side
variable {σ τ β γ : Type}
/-- One of the facts in a relation, with its number. -/
def fact (_ : Nat) (p : Prop) : Prop := p
theorem of_fact {k : Nat} {p : Prop} (h : p) : fact k p := h
def isDone : Step σ β → Prop
  | .next _ => False
  | .done _ => True
def isNext : Step σ β → Prop
  | .next _ => True
  | .done _ => False
/-- After a round of each while both go on: they belong together, or the first one has come to its end. -/
def together (belong ahead : σ → τ → Prop) (s : σ) (t : τ) : Step σ β → Step τ γ → Prop
  | .next s', .next t' => belong s' t'
  | .next _, .done _ => False
  | .done _, .next t' => ahead s t'
  | .done _, .done _ => ahead s t
/-- After a round of the second one, when the first one is at its end. -/
def behind (ahead : σ → τ → Prop) (claim : β → γ → Prop) (s : σ) : Step σ β → Step τ γ → Prop
  | .next _, _ => True
  | .done _, .next t' => ahead s t'
  | .done b, .done c => claim b c
/-- After a round of each when they end in the same round. -/
def beside (belong : σ → τ → Prop) (claim : β → γ → Prop) : Step σ β → Step τ γ → Prop
  | .next s', .next t' => belong s' t'
  | .done b, .done c => claim b c
  | _, _ => False
/-- What has to be true when both are left: nothing is asked while one of them goes on. -/
def ends (claim : β → γ → Prop) : Step σ β → Step τ γ → Prop
  | .done b, .done c => claim b c
  | _, _ => True
/-- After a round of a loop that is looked at alone. -/
def alone (always : σ → Prop) (claim : β → Prop) : Step σ β → Prop
  | .next s => always s
  | .done b => claim b

theorem apart_done {ρ : Type} {x : Outcome (Step σ β)} {y : Outcome ρ} {q : Step σ β → ρ → Prop} (first : x.ifReturns isDone) (second : ∀ b, y.ifReturns (q (.done b))) : Both x y q :=
  Both.apart first fun a h => by cases a with
    | next s => exact h.elim
    | done b => exact second b
theorem all_done {y : Outcome (Step τ γ)} {r : Step τ γ → Prop} (first : y.ifReturns isDone) (second : ∀ c, r (.done c)) : y.ifReturns r :=
  Outcome.ifReturns_mono first fun a h => by cases a with
    | next s => exact h.elim
    | done b => exact second b

theorem behind_next {x : Outcome (Step σ β)} {y : Outcome (Step τ γ)} {ahead : σ → τ → Prop} {claim : β → γ → Prop} {s : σ} (h : x.ifReturns isNext) : Both x y (behind ahead claim s) :=
  Both.apart h fun a h => by cases a with
    | next s => exact Both.all fun _ => trivial
    | done b => exact h.elim

/-- When nothing is asked about the results, it is enough that both are at their end. What follows the loop is then looked at once for each, and not for both together. -/
theorem behind_done {x : Outcome (Step σ β)} {y : Outcome (Step τ γ)} {ahead : σ → τ → Prop} {s : σ} (h : x.ifReturns isDone) (k : y.ifReturns isDone) :
    Both x y (behind ahead (fun _ _ => True) s) :=
  Both.apart h fun a h => by cases a with
    | next s => exact h.elim
    | done b => exact all_done k fun _ => trivial
theorem beside_done {x : Outcome (Step σ β)} {y : Outcome (Step τ γ)} {belong : σ → τ → Prop} (h : x.ifReturns isDone) (k : y.ifReturns isDone) :
    Both x y (beside belong fun _ _ => True) :=
  Both.apart h fun a h => by cases a with
    | next s => exact h.elim
    | done b => exact all_done k fun _ => trivial

theorem loops_beside {one : σ → Outcome (Step σ β)} {two : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop} (belong : σ → τ → Prop) (before : belong s t)
    (each : ∀ s t, belong s t → Both (one s) (two t) (beside belong claim)) : Both (loop one s) (loop two t) claim := by
  refine loop_beside belong before fun s t h => Outcome.ifReturns_mono (each s t h) fun x h => Outcome.ifReturns_mono h fun y h => ?_
  cases x <;> cases y <;> simp_all [beside]

theorem loops_longer {short : σ → Outcome (Step σ β)} {long : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop} (belong ahead : σ → τ → Prop) (before : belong s t)
    (first : ∀ s t, belong s t → Both (short s) (long t) (together belong ahead s t))
    (rest : ∀ s t, ahead s t → Both (short s) (long t) (behind ahead claim s)) : Both (loop short s) (loop long t) claim := by
  have later : ∀ s b, short s = .value (.done b) → ∀ t, ahead s t → (loop long t).ifReturns (claim b) := fun s b e t h =>
    loop_ifReturns (ahead s) h fun t h => by
      have now := rest s t h
      rw [e] at now
      refine Outcome.ifReturns_mono now fun y h => ?_
      cases y <;> exact h
  refine loop_and_longer belong (fun b t => (loop long t).ifReturns (claim b)) before ?_ ?_
  · intro s t h
    have now := first s t h
    unfold Both at now
    cases e : short s with
    | throws x => trivial
    | unfinished => trivial
    | value x =>
      rw [e] at now
      simp only [Outcome.value_ifReturns] at now ⊢
      cases e' : long t with
      | throws x => trivial
      | unfinished => trivial
      | value y =>
        rw [e'] at now
        simp only [Outcome.value_ifReturns] at now ⊢
        refine ⟨fun s' a t' b => ?_, fun s' a c b => ?_, fun b a => ?_⟩
        · subst a b; exact now
        · subst a b; exact now
        · subst a
          cases y with
          | next t' => rw [loop_eq, e']; exact later s b e t' now
          | done c => exact later s b e t now
  · intro b t h
    rw [loop_eq, Outcome.bind_ifReturns] at h
    refine Outcome.ifReturns_mono h fun y h => ⟨fun t' a => ?_, fun c a => ?_⟩ <;> (subst a; exact h)

theorem both_facts {α δ : Type} {x : Outcome α} {y : Outcome δ} {p q r : α → δ → Prop} (h : Both x y p) (k : Both x y q) (both : ∀ a b, p a b → q a b → r a b) : Both x y r := by
  cases x with
  | value a => cases y with
    | value b => exact both a b h k
    | throws e => trivial
    | unfinished => trivial
  | throws e => trivial
  | unfinished => trivial

/-- The rounds first, and the end when their relation is known. -/
theorem beside_then {one : σ → Outcome (Step σ β)} {two : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop} (belong : σ → τ → Prop) (before : belong s t)
    (each : ∀ s t, belong s t → Both (one s) (two t) (beside belong fun _ _ => True)) (last : ∀ s t, belong s t → Both (one s) (two t) (ends claim)) :
    Both (loop one s) (loop two t) claim :=
  loops_beside belong before fun s t h => both_facts (each s t h) (last s t h) fun x y => by cases x <;> cases y <;> simp_all [beside, ends]

theorem longer_then {short : σ → Outcome (Step σ β)} {long : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop} (belong ahead : σ → τ → Prop) (before : belong s t)
    (first : ∀ s t, belong s t → Both (short s) (long t) (together belong ahead s t))
    (rest : ∀ s t, ahead s t → Both (short s) (long t) (behind ahead (fun _ _ => True) s))
    (last : ∀ s t, ahead s t → Both (short s) (long t) (ends claim)) : Both (loop short s) (loop long t) claim :=
  loops_longer belong ahead before first fun s t h => both_facts (rest s t h) (last s t h) fun x y => by cases x <;> cases y <;> simp_all [behind, ends]

theorem ends_next {x : Outcome (Step σ β)} {y : Outcome (Step τ γ)} {claim : β → γ → Prop} (h : x.ifReturns isNext) : Both x y (ends claim) :=
  Both.apart h fun a h => by cases a with
    | next s => exact Both.all fun _ => trivial
    | done b => exact h.elim
theorem ends_second_next {x : Outcome (Step σ β)} {y : Outcome (Step τ γ)} {claim : β → γ → Prop} (h : y.ifReturns isNext) : Both x y (ends claim) :=
  Both.all fun a => Outcome.ifReturns_mono h fun b h => by cases b with
    | next s => cases a <;> trivial
    | done b => exact h.elim

theorem loop_alone' {round : σ → Outcome (Step σ β)} {s : σ} {claim : β → Prop} (always : σ → Prop) (before : always s)
    (each : ∀ s, always s → (round s).ifReturns (alone always claim)) : (loop round s).ifReturns claim :=
  loop_ifReturns always before fun s h => Outcome.ifReturns_mono (each s h) fun y h => by cases y <;> exact h

theorem same_ite {α : Type} {c d : Prop} {i : Decidable c} {j : Decidable d} {x y z w : α} (h : c = d) (yes : x = z) (no : y = w) : @ite α c i x y = @ite α d j z w := by
  subst h yes no; congr
theorem same_decide {c d : Prop} {i : Decidable c} {j : Decidable d} (h : c = d) : @decide c i = @decide d j := by subst h; congr
theorem not_same {c d : Prop} (h : c = d) (n : ¬c) : ¬d := h ▸ n
theorem read {α : Type} {b a : Array α} {i j : Nat} {d : α} (h : b.toList <+: a.toList) (same : i = j) (within : i < b.size) : b.getD i d = a.getD j d := same ▸ first_getD h i d within
theorem set_both {α : Type} {b a : Array α} {i j : Nat} {x y : α} (h : b.toList <+: a.toList) (same : i = j) (as : x = y) : (b.setIfInBounds i x).toList <+: (a.setIfInBounds j y).toList :=
  same ▸ as ▸ first_set h i x
/-- Two elements may be set in either order. -/
theorem sets_turned {α : Type} {r r' : Array α} {i j i' j' : Nat} {x y x' y' : α} (same : r = r') (one : i = j') (two : j = i') (first : x = y') (second : y = x') (other : i ≠ j) :
    (r.setIfInBounds i x).setIfInBounds j y = (r'.setIfInBounds i' x').setIfInBounds j' y' := by
  subst same one two first second; exact Array.setIfInBounds_comm _ _ other
theorem as_first {α : Type} {b a : Array α} (h : b = a) : b.toList <+: a.toList := h ▸ List.prefix_refl _
theorem filled {α : Type} {n m : Nat} {x y : α} (h : n ≤ m) (as : x = y) : (Array.replicate n x).toList <+: (Array.replicate m y).toList := as ▸ first_replicate h x
theorem nothing {α : Type} {a : Array α} : (#[] : Array α).toList <+: a.toList := List.nil_prefix
theorem either {α : Type} {c : Prop} [Decidable c] {b x y : Array α} (yes : b.toList <+: x.toList) (no : b.toList <+: y.toList) : b.toList <+: (if c then x else y).toList := by split <;> assumption
/-- One more is no overflow for a number that is below another one. -/
theorem one_up {x : Int} {y m : BitVec 32} (h : x ≤ y.toInt) (below : y.slt m = true) : x ≤ (y + 1#32).toInt := by
  rw [BitVec.slt_iff_toInt_lt] at below
  have := @BitVec.toInt_lt 32 m; have := @BitVec.le_toInt 32 y
  rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> simp <;> omega
theorem at_least {n : Nat} {x : BitVec 32} (h : (n : Int) ≤ x.toInt) : n ≤ x.toNat := by
  have := range32 x; omega
theorem small_size {α β : Type} {a : Array α} {v : BitVec 32} {d : β} (h : a.size = (Array.replicate v.toNat d).size) (n : ¬v.slt 0#32 = true) : a.size < 2147483648 := by
  rw [BitVec.slt_iff_toInt_lt] at n; have := range32 v; rw [Array.size_replicate] at h; simp at n; omega
theorem first_value_if {α β : Type} {c : Prop} [Decidable c] {x y : α} {o : Outcome β} {q : α → β → Prop} (h : Both (if c then .value x else .value y) o q) : Both (.value (if c then x else y)) o q := by
  split at h <;> simp_all
theorem second_value_if {α β : Type} {d : Prop} [Decidable d] {z w : β} {o : Outcome α} {q : α → β → Prop} (h : Both o (if d then .value z else .value w) q) : Both o (.value (if d then z else w)) q := by
  split at h <;> simp_all
theorem value_if {α β : Type} {c d : Prop} [Decidable c] [Decidable d] {x y : α} {z w : β} {q : α → β → Prop}
    (h : Both (if c then .value x else .value y) (if d then .value z else .value w) q) : Both (.value (if c then x else y)) (.value (if d then z else w)) q :=
  first_value_if (second_value_if h)
theorem len_nat {n : Nat} (h : n < 2147483648) : (BitVec.ofNat 32 n).toNat = n := by simp; omega
theorem len_int {n : Nat} (h : n < 2147483648) : (BitVec.ofNat 32 n).toInt = n := by rw [BitVec.toInt_eq_toNat_cond, len_nat h]; omega
theorem cut_size {α : Type} (a : Array α) (n : Nat) : (a.extract 0 n).size = min n a.size := by simp
end Side

/-! ### Two methods that do the same -/

/-- Both calls end in the same way: with results of which the claim holds, or with the same exception, or never. -/
def Alike {α β : Type} (x : Outcome α) (y : Outcome β) (claim : α → β → Prop) : Prop :=
  match x, y with
  | .value a, .value b => claim a b
  | .throws e, .throws f => e = f
  | .unfinished, .unfinished => True
  | _, _ => False

namespace Alike
variable {α β γ δ : Type}
theorem same {x y : Outcome α} (h : Alike x y fun a b => a = b) : x = y := by
  cases x <;> cases y <;> simp_all [Alike]
theorem value {a : α} {b : β} {q : α → β → Prop} (h : q a b) : Alike (.value a) (.value b) q := h
theorem throws {e : Exn} {q : α → β → Prop} : Alike (.throws e) (.throws e) q := rfl
theorem unfinished {q : α → β → Prop} : Alike .unfinished .unfinished q := trivial
theorem same_if {c d : Prop} [Decidable c] [Decidable d] {x y : Outcome α} {z w : Outcome β} {q : α → β → Prop} (same : c = d)
    (yes : c → Alike x z q) (no : ¬c → Alike y w q) : Alike (if c then x else y) (if d then z else w) q := by
  subst same; by_cases h : c <;> simp only [h, ite_true, ite_false]
  · exact yes h
  · exact no h
theorem first_if {c : Prop} [Decidable c] {x y : Outcome α} {z : Outcome β} {q : α → β → Prop} (yes : c → Alike x z q) (no : ¬c → Alike y z q) :
    Alike (if c then x else y) z q := by
  by_cases h : c <;> simp only [h, ite_true, ite_false]
  · exact yes h
  · exact no h
theorem second_if {d : Prop} [Decidable d] {x : Outcome α} {z w : Outcome β} {q : α → β → Prop} (yes : d → Alike x z q) (no : ¬d → Alike x w q) :
    Alike x (if d then z else w) q := by
  by_cases h : d <;> simp only [h, ite_true, ite_false]
  · exact yes h
  · exact no h
theorem same_call {x y : Outcome γ} {f : γ → Outcome α} {g : γ → Outcome β} {q : α → β → Prop} (same : x = y) (next : ∀ a, Alike (f a) (g a) q) : Alike (x.bind f) (y.bind g) q := by
  subst same; cases x with
  | value a => exact next a
  | throws e => rfl
  | unfinished => trivial
theorem call {x : Outcome γ} {y : Outcome δ} {f : γ → Outcome α} {g : δ → Outcome β} {q : α → β → Prop} (h : Alike x y fun a b => Alike (f a) (g b) q) : Alike (x.bind f) (y.bind g) q := by
  cases x <;> cases y <;> first | exact h | exact h.elim
theorem call_same {x y : Outcome γ} {f : γ → Outcome α} {g : γ → Outcome β} {q : α → β → Prop} (h : Alike x y fun a b => a = b) (next : ∀ a, Alike (f a) (g a) q) : Alike (x.bind f) (y.bind g) q :=
  same_call h.same next
end Alike

namespace Side
variable {σ τ β γ : Type}
/-- After a round of each, when only the states matter. -/
def kept (belong : σ → τ → Prop) : Step σ β → Step τ γ → Prop
  | .next s', .next t' => belong s' t'
  | _, _ => True

theorem when_true {c : Prop} [Decidable c] (h : c) {α : Sort _} {x y : α} : (if c then x else y) = x := by simp [h]
theorem when_false {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} {x y : α} : (if c then x else y) = y := by simp [h]
theorem either_way {c : Prop} [Decidable c] {p : Prop} (yes : c → p) (no : ¬c → p) : p := if h : c then yes h else no h

theorem rounds_alike {one : σ → Outcome (Step σ β)} {two : τ → Outcome (Step τ γ)} {claim : β → γ → Prop} (belong : σ → τ → Prop)
    (each : ∀ s t, belong s t → Alike (one s) (two t) (beside belong claim)) (n : Nat) (s : σ) (t : τ) (before : belong s t) : Alike (rounds n one s) (rounds n two t) claim := by
  induction n generalizing s t with
  | zero => trivial
  | succ n ih =>
    have now := each s t before
    simp only [rounds]
    cases e : one s <;> cases e' : two t <;> simp only [e, e', Alike] at now
    case value.value a b =>
      cases a <;> cases b <;> simp only [beside] at now
      case next.next => exact ih _ _ now
      case done.done => exact now
    case throws.throws => exact now
    case unfinished.unfinished => trivial
end Side

/-- What comes after a loop as a part of its last round. -/
def Side.into {σ α β : Type} (next : α → Outcome β) : Step σ α → Outcome (Step σ β)
  | .next s => .value (.next s)
  | .done a => (next a).bind fun b => .value (.done b)

/-- A loop with something after it is a loop that does this in its last round. -/
theorem loop_then {σ α β : Type} (round : σ → Outcome (Step σ α)) (s : σ) (next : α → Outcome β) :
    (loop round s).bind next = loop (fun s => (round s).bind (Side.into next)) s := by
  have all : ∀ n s, (rounds n round s).bind next = rounds n (fun s => (round s).bind (Side.into next)) s := fun n => by
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s; simp only [rounds]
      cases e : round s with
      | throws x => rfl
      | unfinished => rfl
      | value a => cases a with
        | next t => simpa [Side.into] using ih t
        | done b => simp only [Outcome.value_bind, Side.into]; cases next b <;> rfl
  by_cases h : ∃ n, (rounds n round s).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h, all n s]
    by_cases k : (rounds n (fun s => (round s).bind (Side.into next)) s).ended
    · exact (loop_of_rounds n k).symm
    · rw [loop_forever]
      · cases e : rounds n (fun s => (round s).bind (Side.into next)) s <;> simp_all [Outcome.ended]
      · rintro ⟨m, ends⟩
        rw [← rounds_more ends n, Nat.add_comm, ← all, rounds_more h m, all] at ends
        exact k ends
  · rw [loop_forever h, loop_forever]; · rfl
    rintro ⟨n, ends⟩
    rw [← all] at ends
    refine h ⟨n, ?_⟩
    cases e : rounds n round s <;> simp_all [Outcome.ended]

/-- Two loops do the same if their variables belong together before the first round and after every one, and both end in the same round, with results that belong together or with the same exception. -/
theorem loop_alike {σ τ β γ : Type} {one : σ → Outcome (Step σ β)} {two : τ → Outcome (Step τ γ)} {s : σ} {t : τ} {claim : β → γ → Prop} (belong : σ → τ → Prop) (before : belong s t)
    (each : ∀ s t, belong s t → Alike (one s) (two t) (Side.beside belong claim)) : Alike (loop one s) (loop two t) claim := by
  have all := fun n => Side.rounds_alike belong each n s t before
  have ends : ∀ n, (rounds n one s).ended = (rounds n two t).ended := fun n => by
    have := all n
    cases e : rounds n one s <;> cases e' : rounds n two t <;> simp_all [Alike, Outcome.ended]
  by_cases h : ∃ n, (rounds n one s).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h, loop_of_rounds n (ends n ▸ h)]; exact all n
  · rw [loop_forever h, loop_forever fun ⟨n, k⟩ => h ⟨n, (ends n).symm ▸ k⟩]; trivial

namespace Side
section
open Lean Meta Elab Tactic
structure Work where
  /-- The first number of the facts of each loop, by the way to it. -/
  loops : Std.HashMap String Nat := {}
  /-- Facts that turned out not to hold before each round. -/
  dropped : Std.HashSet Nat := {}
  /-- The loops of which one goes on longer than the other, by the way to them. -/
  longer : Std.HashSet String := {}
  talk : Bool := false
  /-- What is known of the methods that are called, by name and by what is the same in both runs. -/
  methods : Std.HashMap String (Option Expr) := {}
/-- The two ways to turn conditions into plain ones about numbers, made once. -/
structure Tools where
  light : Simp.Context
  lightProcs : Simp.SimprocsArray
  deep : Simp.Context
  deepProcs : Simp.SimprocsArray
  /-- Whether equal numbers are looked for by calculation too. -/
  exact : Bool := false
  /-- Whether more facts are looked for: between which numbers an index lies. -/
  wide : Bool := false
abbrev N := ReaderT Tools MetaM
abbrev M := StateRefT Work N

/-- As many facts as one relation may have. -/
def room : Nat := 256

def say (text : Unit → MetaM MessageData) : M Unit := do
  if (← get).talk then IO.eprintln s!"SAY {← (← addMessageContextFull (← text ())).toString}"

partial def tidy (e : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars e) (post := fun e => do
    let e := e.headBeta
    match e with
    | .proj _ i v =>
      let v := v.consumeMData
      if v.isAppOfArity ``Prod.mk 4 then return .visit (v.getArg! (2 + i))
      return .done e
    | .mdata _ e => return .done e
    | _ =>
      let f := e.getAppFn
      if let .const n _ := f then
        if let some info ← getProjectionFnInfo? n then
          if !info.fromClass && e.getAppNumArgs ≥ info.numParams + 1 then
            let v := (e.getArg! info.numParams).consumeMData
            if let some c ← isConstructorApp? v then
              if v.getAppNumArgs == c.numParams + c.numFields then
                return .visit (mkAppN (v.getArg! (c.numParams + info.i)) (e.getAppArgs.extract (info.numParams + 1) e.getAppNumArgs))
      return .done e)

/-- A let is its value here. -/
partial def head (e : Expr) : Expr :=
  match e.consumeMData.headBeta with
  | .letE _ _ v b _ => head (b.instantiate1 v)
  | .app f a => match f.getAppFn with
    | .lam .. | .letE .. | .mdata .. => head (mkAppN (head f.getAppFn) (f.getAppArgs.push a))
    | _ => .app f a
  | e => e

/-- Runs a tactic that has to close the goal or to fail. -/
def run (g : MVarId) (tactic : Syntax) : MetaM (Option (List MVarId)) := do
  let before ← Meta.saveState
  try
    let rest ← (Lean.Elab.Tactic.run g (Tactic.withoutRecover (evalTactic tactic))).run'
    if (← instantiateMVars (mkMVar g)).hasSorry then before.restore; return none
    return some rest
  catch _ => before.restore; return none

/-- Back to a state from before. The theorems that were made since then stay. -/
def back (state : Meta.SavedState) : MetaM Unit := do
  let env ← getEnv
  state.restore
  setEnv env

/-- What the numbers in a condition say, for `omega`. And the same down to the unsigned numbers, with what an overflow does: for what is not seen without. -/
def tools : TacticM Tools := do
  let light ← `(tactic| simp (failIfUnchanged := false) only [
    Array.size_setIfInBounds, Array.size_push, Array.size_replicate, Array.size_extract, Array.size_empty, List.size_toArray, List.length_nil, List.length_cons, apply_ite (Nat.cast : Nat → Int),
    BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, BitVec.ult_iff_toNat_lt, BitVec.ule_iff_toNat_le, slt_no, ult_no, apply_ite BitVec.toNat, apply_ite BitVec.toInt, BitVec.toNat_ofNat, BitVec.reduceToInt,
    Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_imp, Classical.not_and_iff_not_or_not, not_or, decide_eq_true_eq, decide_eq_false_iff_not,
    ← BitVec.toNat_inj, Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true, Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, Nat.sub_zero, Int.sub_zero, ite_true, ite_false, Int.reduceSub, Int.reduceNeg])
  let deep ← `(tactic| simp (failIfUnchanged := false) only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_mul,
    Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, Nat.sub_zero, Int.sub_zero, ite_true, ite_false])
  let a ← mkSimpContext light false; let b ← mkSimpContext deep false
  return { light := a.ctx, lightProcs := a.simprocs, deep := b.ctx, deepProcs := b.simprocs }

/-- Makes the goal, or some facts, plain. None when that closes the goal. -/
def plain (g : MVarId) (deep : Bool) (facts : Array FVarId := #[]) (goal : Bool := facts.isEmpty) : N (Option MVarId) := g.withContext do
  let tools ← readThe Tools
  let ctx := if deep then tools.deep else tools.light
  let mut rules := ctx.simpTheorems
  -- How long the arrays are.
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.userName.eraseMacroScopes == `len then rules ← rules.addTheorem (.fvar d.fvarId) d.toExpr
  let (left, _) ← simpGoal g (ctx.setSimpTheorems rules) (if deep then tools.deepProcs else tools.lightProcs) (simplifyTarget := goal) (fvarIdsToSimp := facts)
  return left.map (·.2)

/-- A proof by numbers. With `deep`, an overflow is looked at too. -/
def numbers? (p : Expr) (deep : Bool := true) : N (Option Expr) := do
  let g ← mkFreshExprMVar p
  let done : N (Option Expr) := return some (← instantiateMVars g)
  let omega ← `(tactic| omega)
  if let some [] := ← run g.mvarId! omega then return ← done
  let some h ← plain g.mvarId! false | return ← done
  if let some [] := ← run h omega then return ← done
  if !deep then return none
  let facts ← h.withContext do return (← getLCtx).foldl (fun f d => if !d.isImplementationDetail && d.userName.eraseMacroScopes == `number then f.push d.fvarId else f) #[]
  let some h ← plain h true facts true | return ← done
  if let some [] := ← run h omega then done else return none

/-- A proof by the bits, for two sides that speak about the same numbers. -/
def bits? (a b : Expr) : N (Option Expr) := do
  let of (e : Expr) := (collectFVars {} e).fvarSet
  let x := of a; let y := of b
  if a.isFVar || b.isFVar || x.isEmpty || !(x.toList.all y.contains) || !(y.toList.all x.contains) then return none
  if (a.find? fun e => e.isAppOf ``Array.getD || e.isAppOf ``Array.size).isSome then return none
  let g ← mkFreshExprMVar (← mkEq a b)
  let some [] := ← run g.mvarId! (← `(tactic| by_its_bits)) | return none
  return some (← instantiateMVars g)

/-- `b` and `a` in `b.toList <+: a.toList`. -/
def isFirst? (p : Expr) : Option (Expr × Expr) :=
  if p.isAppOfArity ``List.IsPrefix 3 then
    let b := p.appFn!.appArg!; let a := p.appArg!
    if b.isAppOfArity ``Array.toList 2 && a.isAppOfArity ``Array.toList 2 then some (b.appArg!, a.appArg!) else none
  else none

def hypothesis? (p : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← instantiateMVars d.type) == p then return some d.toExpr
  return none

mutual
/-- A proof of `a = b`, when both do the same with values that are the same. -/
partial def same? (a b : Expr) : N (Option Expr) := do
  let a := a.consumeMData; let b := b.consumeMData
  if a == b then return some (← mkEqRefl a)
  if let some h ← sameParts? a b then return some h
  if (← readThe Tools).exact then if let some h ← turned? a b then return some h
  if !(← readThe Tools).exact || a.isFVar && b.isFVar || a.hasLooseBVars || b.hasLooseBVars then return none
  let type ← whnfR (← inferType a)
  -- One of two methods gives the opposite of what its loop found.
  if type.isConstOf ``Bool && !a.hasFVar && !b.hasFVar then
    if ← withDefault (isDefEq a b) then return some (← mkEqRefl a)
  if type.isConstOf ``Nat then return ← numbers? (← mkEq a b)
  if type.isAppOfArity ``BitVec 1 then if let some h ← numbers? (← mkEq a b) then return some h
  if type.isAppOfArity ``BitVec 1 || type.isProp then bits? a b else return none

/-- Two arrays in which the same two elements were set, one after the other. -/
partial def turned? (a b : Expr) : N (Option Expr) := do
  let two (e : Expr) := e.isAppOfArity ``Array.setIfInBounds 4 && (e.getArg! 1).isAppOfArity ``Array.setIfInBounds 4
  if !two a || !two b then return none
  let a' := a.getArg! 1; let b' := b.getArg! 1
  let some r ← same? (a'.getArg! 1) (b'.getArg! 1) | return none
  let some i ← same? (a'.getArg! 2) (b.getArg! 2) | return none
  let some j ← same? (a.getArg! 2) (b'.getArg! 2) | return none
  let some x ← same? (a'.getArg! 3) (b.getArg! 3) | return none
  let some y ← same? (a.getArg! 3) (b'.getArg! 3) | return none
  let some n ← numbers? (← mkAppM ``Ne #[a'.getArg! 2, a.getArg! 2]) | return none
  return some (← mkAppM ``Side.sets_turned #[r, i, j, x, y, n])

partial def sameParts? (a b : Expr) : N (Option Expr) := do
  if a.isAppOfArity ``Array.getD 4 && b.isAppOfArity ``Array.getD 4 then
    let x := a.getArg! 1; let y := b.getArg! 1
    if x != y then
      if a.getArg! 3 != b.getArg! 3 then return none
      let some h ← first? x y | return none
      let i := a.getArg! 2
      let some s ← same? i (b.getArg! 2) | return none
      let within ← mkLt i (mkApp2 (mkConst ``Array.size [0]) (a.getArg! 0) x)
      let some w ← (do if let some h ← hypothesis? within then return some h else numbers? within) | return none
      return some (← mkAppOptM ``Side.read #[none, x, y, i, b.getArg! 2, a.getArg! 3, h, s, w])
  if a.isAppOfArity ``ite 5 && b.isAppOfArity ``ite 5 then
    let some c ← same? (a.getArg! 1) (b.getArg! 1) | return none
    let some x ← same? (a.getArg! 3) (b.getArg! 3) | return none
    let some y ← same? (a.getArg! 4) (b.getArg! 4) | return none
    return some (← mkAppOptM ``Side.same_ite #[none, none, none, a.getArg! 2, b.getArg! 2, none, none, none, none, c, x, y])
  if a.isAppOfArity ``Decidable.decide 2 && b.isAppOfArity ``Decidable.decide 2 then
    let some c ← same? (a.getArg! 0) (b.getArg! 0) | return none
    return some (← mkAppOptM ``Side.same_decide #[none, none, a.getArg! 1, b.getArg! 1, c])
  let f := a.getAppFn; let g := b.getAppFn
  if !(f.isConst && f == g && a.getAppNumArgs == b.getAppNumArgs) then return none
  if a.getAppNumArgs == 0 then return none
  let mut proof : Option Expr := none
  let mut left := f; let mut right := f
  for x in a.getAppArgs, y in b.getAppArgs do
    if x == y then
      if let some p := proof then proof := some (← mkCongrFun p x)
    else
      let some q ← same? x y | return none
      try
        proof := some (← match proof with
          | some p => mkCongr p q
          | none => mkCongrArg left q)
      catch _ => return none
    left := mkApp left x; right := mkApp right y
  return proof

/-- A proof of `b.toList <+: a.toList`. -/
partial def first? (b a : Expr) : N (Option Expr) := do
  let b := b.consumeMData; let a := a.consumeMData
  if b == a then return some (← mkAppM ``Side.as_first #[← mkEqRefl b])
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (x, y) := isFirst? (← instantiateMVars d.type) then
      if x == b && y == a then return some d.toExpr
  if b.isAppOfArity ``List.toArray 2 && b.appArg!.isAppOf ``List.nil then
    return some (← mkAppOptM ``Side.nothing #[none, a])
  if a.isAppOfArity ``ite 5 && !b.isAppOfArity ``ite 5 then
    let some x ← first? b (a.getArg! 3) | return none
    let some y ← first? b (a.getArg! 4) | return none
    return some (← mkAppOptM ``Side.either #[none, a.getArg! 1, a.getArg! 2, none, none, none, x, y])
  if b.isAppOf ``Array.extract then
    try
      let h ← mkAppM ``first_extract #[a, b.getArg! 3]
      if ← withReducible (isDefEq (← inferType h) (← mkAppM ``List.IsPrefix #[← mkAppM ``Array.toList #[b], ← mkAppM ``Array.toList #[a]])) then return some h
    catch _ => pure ()
  if b.isAppOfArity ``Array.replicate 3 && a.isAppOfArity ``Array.replicate 3 then
    if let some s ← same? (b.getArg! 2) (a.getArg! 2) then
      if let some n ← numbers? (← mkLe (b.getArg! 1) (a.getArg! 1)) then return some (← mkAppM ``Side.filled #[n, s])
    return none
  if a.isAppOfArity ``Array.setIfInBounds 4 then
    let x := a.getArg! 1; let j := a.getArg! 2; let v := a.getArg! 3
    if b.isAppOfArity ``Array.setIfInBounds 4 then
      if let some h ← first? (b.getArg! 1) x then
        if let some i ← same? (b.getArg! 2) j then
          if let some u ← same? (b.getArg! 3) v then return some (← mkAppM ``Side.set_both #[h, i, u])
    if let some h ← first? b x then
      let size := mkApp2 (mkConst ``Array.size [0]) (a.getArg! 0) b
      if j.isAppOfArity ``BitVec.toNat 2 then
        if let some n ← numbers? (← mkLe (← mkAppOptM ``Nat.cast #[mkConst ``Int, none, size]) (mkApp2 (mkConst ``BitVec.toInt) (j.getArg! 0) j.appArg!)) false then
          return some (← mkAppM ``first_set_long #[h, j, v, ← mkAppM ``Side.at_least #[n]])
      if let some n ← numbers? (← mkLe size j) then return some (← mkAppM ``first_set_long #[h, j, v, n])
    return none
  if let some s ← same? b a then return some (← mkAppM ``Side.as_first #[s])
  if a.isAppOfArity ``Array.push 3 then
    if let some h ← first? b (a.getArg! 1) then return some (← mkAppM ``first_push_long #[h, a.getArg! 2])
  return none
end

/-- A proof of `x ≤ (y + 1).toInt` when `x ≤ y` and `y` is below something. -/
def oneUp? (p : Expr) : N (Option Expr) := do
  if !p.isAppOfArity ``LE.le 4 || !(p.getArg! 3).isAppOfArity ``BitVec.toInt 2 then return none
  let x := p.getArg! 2; let up := (p.getArg! 3).appArg!
  if x == p.getArg! 3 then return some (← mkAppM ``Int.le_refl #[x])
  if !up.isAppOfArity ``HAdd.hAdd 6 then return none
  if !(← withReducible (isDefEq (up.getArg! 5) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 1)))) then return none
  let y := up.getArg! 4
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, c, t) := (← instantiateMVars d.type).eq? then
      if t.isConstOf ``Bool.true && c.isAppOfArity ``BitVec.slt 3 && c.getArg! 1 == y then
        let least ← mkLe x (mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 32) y)
        let h ← (do
          if x == mkApp2 (mkConst ``BitVec.toInt) (p.getArg! 3 |>.getArg! 0) y then return some (← mkAppM ``Int.le_refl #[x])
          if let some h ← hypothesis? least then return some h
          numbers? least false)
        if let some h := h then return some (← mkAppM ``Side.one_up #[h, d.toExpr])
  return none

/-- A proof of `a = b` for the size of an array in which only elements were set. -/
partial def size? (a b : Expr) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  if let some h ← hypothesis? (← mkEq a b) then return some h
  if a.isAppOfArity ``Array.size 2 && a.appArg!.isAppOfArity ``Array.setIfInBounds 4 then
    let x := a.appArg!
    if let some h ← size? (mkApp2 a.appFn!.appFn! (a.getArg! 0) (x.getArg! 1)) b then
      return some (← mkEqTrans (← mkAppM ``size_set #[x.getArg! 1, x.getArg! 2, x.getArg! 3]) h)
  return none

/-- A fact about sizes, numbers, equal values or the first elements. -/
def fact? (p : Expr) : N (Option Expr) := do
  let p ← tidy p
  if let some (b, a) := isFirst? p then return ← first? b a
  if let some h ← oneUp? p then return some h
  if let some (t, a, b) := p.eq? then
    if t.isConstOf ``Nat then
      if let some h ← size? a b then return some h
      return ← numbers? p
    return ← same? a b
  numbers? p

/-! What a round may give -/
structure Shape where
  next : Bool
  done : Bool
def Shape.or (a b : Shape) : Shape := ⟨a.next || b.next, a.done || b.done⟩
def Shape.onlyNext (a : Shape) : Bool := a.next && !a.done
def Shape.onlyDone (a : Shape) : Bool := a.done && !a.next

/-- What the value itself is. -/
def shapeOf (e : Expr) : Shape :=
  let e := e.consumeMData
  if e.isAppOf ``Step.next then ⟨true, false⟩ else if e.isAppOf ``Step.done then ⟨false, true⟩ else ⟨true, true⟩

/-- The results with which an outcome may return, each looked at by `f`. -/
partial def leaves (e : Expr) (f : Expr → MetaM Shape) : MetaM Shape := do
  let e := head e
  match e.getAppFn.constName? with
  | some ``Outcome.value => f e.appArg!.consumeMData
  | some ``Outcome.throws => return ⟨false, false⟩
  | some ``Outcome.unfinished => return ⟨false, false⟩
  | some ``ite => return (← leaves (e.getArg! 3) f).or (← leaves (e.getArg! 4) f)
  | some ``Outcome.bind =>
    lambdaTelescope (e.getArg! 3) fun xs b => if xs.size == 1 then leaves b f else return ⟨true, true⟩
  | some ``loop =>
    let round := e.getArg! 2
    lambdaTelescope round fun _ b => leaves b fun step => do
      if step.isAppOf ``Step.next then return ⟨false, false⟩
      if step.isAppOf ``Step.done then f step.appArg!.consumeMData
      else return ⟨true, true⟩
  | some n => do
    match ← delta? e (· == n) with
    | some e' => leaves e' f
    | none => return ⟨true, true⟩
  | none => return ⟨true, true⟩

def shape (e : Expr) : MetaM Shape := leaves e fun v => return shapeOf v

/-! Relations -/
/-- The parts of a state, each as a function of it. -/
partial def parts (type : Expr) (get : Expr → MetaM Expr) : MetaM (Array (Expr × (Expr → MetaM Expr))) := do
  let type := type.consumeMData
  if type.isAppOfArity ``Prod 2 then
    let a := type.appFn!.appArg!; let b := type.appArg!
    return (← parts a fun s => do mkAppM ``Prod.fst #[← get s]) ++ (← parts b fun s => do mkAppM ``Prod.snd #[← get s])
  return #[(type, get)]

def isArray (t : Expr) : Bool := t.isAppOfArity ``Array 1
def sizeOf (a : Expr) : MetaM Expr := mkAppM ``Array.size #[a]
def firstOf (b a : Expr) : MetaM Expr := do mkAppM ``List.IsPrefix #[← mkAppM ``Array.toList #[b], ← mkAppM ``Array.toList #[a]]
def isInt (t : Expr) : Bool := t.isAppOfArity ``BitVec 1 && t.appArg!.nat? == some 32
def toInt (x : Expr) : MetaM Expr := mkAppM ``BitVec.toInt #[x]

/-- The states with which a round goes on. -/
partial def nexts (e : Expr) : MetaM (Array Expr) := do
  let e := head e
  match e.getAppFn.constName? with
  | some ``Outcome.value => return if e.appArg!.consumeMData.isAppOf ``Step.next then #[e.appArg!.consumeMData.appArg!] else #[]
  | some ``Outcome.throws | some ``Outcome.unfinished => return #[]
  | some ``ite => return (← nexts (e.getArg! 3)) ++ (← nexts (e.getArg! 4))
  | some ``Outcome.bind => nexts (mkApp (e.getArg! 3) (← mkFreshExprMVar (e.getArg! 0)))
  | some ``loop =>
    let found ← nextsInLoop (mkApp (e.getArg! 2) (← mkFreshExprMVar (e.getArg! 0)))
    return found
  | some n => do
    match ← delta? e (· == n) with
    | some e' => nexts e'
    | none => return #[]
  | none => return #[]
where
  nextsInLoop (e : Expr) : MetaM (Array Expr) := do
    let e := head e
    match e.getAppFn.constName? with
    | some ``Outcome.value =>
      let v := e.appArg!.consumeMData
      if v.isAppOf ``Step.done && v.appArg!.consumeMData.isAppOf ``Step.next then return #[v.appArg!.consumeMData.appArg!] else return #[]
    | some ``Outcome.throws | some ``Outcome.unfinished => return #[]
    | some ``ite => return (← nextsInLoop (e.getArg! 3)) ++ (← nextsInLoop (e.getArg! 4))
    | some ``Outcome.bind => nextsInLoop (mkApp (e.getArg! 3) (← mkFreshExprMVar (e.getArg! 0)))
    | some ``loop => return #[]
    | some n => do
      match ← delta? e (· == n) with
      | some e' => nextsInLoop e'
      | none => return #[]
    | none => return #[]

/-- For each part of the state whether every round adds a number to it that is written down, or leaves it. -/
def goingUp (σ round : Expr) : MetaM (Array Bool) := withLocalDeclD `s σ fun s => do
  let after ← nexts (mkApp round s)
  (← parts σ pure).mapM fun (type, get) => do
    if !isInt type then return false
    let x ← tidy (← get s)
    after.allM fun n => do
      let y ← tidy (← get n)
      return y == x || y.isAppOfArity ``HAdd.hAdd 6 && y.getArg! 4 == x && ((y.getArg! 5).isAppOf ``BitVec.ofNat || (y.getArg! 5).isAppOf ``OfNat.ofNat)

/-- All facts of a relation that are not dropped, as one claim. -/
def conj (base : Nat) (facts : Array Expr) : M Expr := do
  let mut all := mkConst ``True
  for i in (List.range facts.size).reverse do
    if (← get).dropped.contains (base + i) then continue
    all := mkAnd (mkApp2 (mkConst ``Side.fact) (mkNatLit (base + i)) facts[i]!) all
  return all

/-- What may hold of two states before a round of each, both begun with `s0` and `t0`. -/
def pairFacts (σ s0 t0 s t : Expr) (up : Array Bool) (ahead : Bool) : MetaM (Array Expr) := do
  let mut facts := #[]
  for (type, get) in ← parts σ pure, up in up do
    let x ← get s; let y ← get t
    if isArray type then
      if !ahead then facts := facts.push (← mkEq x y)
      facts := facts.push (← firstOf x y)
      facts := facts.push (← mkEq (← sizeOf x) (← sizeOf (← get s0)))
      facts := facts.push (← mkEq (← sizeOf y) (← sizeOf (← get t0)))
    else
      facts := facts.push (← mkEq x y)
      if ahead && up then facts := facts.push (← mkAppM ``LE.le #[← toInt x, ← toInt y])
  return facts

/-- A claim about two results that is true of any two. -/
def asksNothing : Expr → Bool
  | .lam _ _ (.lam _ _ b _) _ => b.consumeMData.isConstOf ``True
  | _ => false

/-- Whether a claim only asks what kind of end a round has. -/
partial def onlyKind (r : Expr) : Bool :=
  let r := r.consumeMData
  r.isAppOf ``Side.isDone || r.isAppOf ``Side.isNext || r.isAppOfArity ``Side.alone 4 && onlyKind r.appArg!

/-- What may hold of the state of a loop that is looked at alone. -/
def aloneFacts (σ s0 s : Expr) (up : Array Bool) : MetaM (Array Expr) := do
  let mut facts := #[]
  let parts ← parts σ pure
  -- Where the loop is matters only when it writes.
  let writes := parts.any (isArray ·.1)
  for (type, get) in parts, up in up do
    let x ← get s; let x0 ← tidy (← get s0)
    if isArray type then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if let some (b, a) := isFirst? (← instantiateMVars d.type) then
          if a == x0 then facts := facts.push (← firstOf b x)
      facts := facts.push (← mkEq (← sizeOf x) (← sizeOf x0))
    else if up && writes then facts := facts.push (← mkAppM ``LE.le #[← toInt x0, ← toInt x])
  return facts

/-! Going through both -/
/-- Adds what a hypothesis says about numbers. None when it cannot be. -/
def note (g : MVarId) (proof : Expr) : N (Option MVarId) := g.withContext do
  let (h, g) ← g.note `number proof
  let g ← g.rename h (← mkFreshUserName `number)
  plain g false #[h]

/-- Adds how long an array is as a number of 32 bits, when it is short enough. -/
def measure (g : MVarId) (size : Expr) : N MVarId := g.withContext do
  let some small ← (do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if let some (_, a, b) := (← instantiateMVars d.type).eq? then
        if a == size && b.isAppOfArity ``Array.size 2 && b.appArg!.isAppOfArity ``Array.replicate 3 then
          let n := b.appArg!.getArg! 1
          if n.isAppOfArity ``BitVec.toNat 2 then
            for e in ← getLCtx do
              if e.isImplementationDetail then continue
              try
                let t ← instantiateMVars e.type
                if t.isAppOf ``Not && (t.appArg!.find? (· == n.appArg!)).isSome then return some (← mkAppM ``Side.small_size #[d.toExpr, e.toExpr])
              catch _ => continue
    numbers? (← mkLt size (mkNatLit 2147483648)) false) | return g
  let known (g : MVarId) (h : Expr) : N MVarId := g.withContext do
    let (h, g) ← g.note `len h
    g.rename h (← mkFreshUserName `len)
  known (← known g (← mkAppM ``len_nat #[small])) (← mkAppM ``len_int #[small])

/-- A condition that holds from here on. -/
def take (g : MVarId) : N (Option MVarId) := do
  let (h, g) ← g.intro1
  g.withContext do
    let t ← tidy (← h.getType)
    let g ← g.replaceLocalDeclDefEq h t
    note g (mkFVar h)

def assign (g : MVarId) (p : Expr) : MetaM Unit := g.withContext do
  if !(← isDefEq (← g.getType) (← inferType p)) then throwError "the proof does not fit: {← inferType p} for {← g.getType}"
  g.assign p

/-- The facts in a claim, each with its proof. -/
partial def factsIn (h : Expr) : MetaM (Array (Expr × Expr)) := do
  let t ← whnfR (← instantiateMVars (← inferType h))
  if t.isAppOfArity ``And 2 then return (← factsIn (mkApp3 (mkConst ``And.left) t.appFn!.appArg! t.appArg! h)) ++ (← factsIn (mkApp3 (mkConst ``And.right) t.appFn!.appArg! t.appArg! h))
  if t.isConstOf ``True then return #[]
  return #[(← tidy (if t.isAppOfArity ``Side.fact 2 then t.appArg! else t), h)]

/-- Two variables that are equal become one. -/
partial def join (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (type, a, b) := (← instantiateMVars d.type).eq? then
      if !type.isConstOf ``Nat && a.isFVar && b.isFVar then
        if a == b then return ← join (← g.clear d.fvarId)
        return ← join (← subst g d.fvarId)
  return g

/-- What a relation says, one fact after the other. -/
def open_ (g : MVarId) (h : FVarId) : N (Option MVarId) := g.withContext do
  let facts ← factsIn (mkFVar h)
  let (hs, g) ← g.assertHypotheses (facts.map fun (p, v) => { userName := `fact, type := p, value := v })
  let mut g ← g.tryClear h
  for h in hs do
    let next ← g.withContext do
      let p ← instantiateMVars (← h.getType)
      if let some _ := isFirst? p then note g (← mkAppM ``first_size #[mkFVar h])
      else if (p.eq?.map fun (t, _, _) => t.isConstOf ``Nat).getD true then note g (mkFVar h)
      else return some g
    let some g' := next | return none
    g ← g'.withContext do
      let p ← instantiateMVars (← h.getType)
      if let some (_, a, _) := p.eq? then
        if a.isAppOf ``Array.size && a.appArg!.isFVar then return ← measure g' a
      return g'
  return some (← join g)

def split (g : MVarId) : MetaM (List MVarId) := do
  g.casesRec fun d => return (← instantiateMVars d.type).isAppOfArity ``Prod 2

mutual
partial def walk (path : String) (g : MVarId) : M Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  match t.getAppFn.constName? with
  | some ``True => g.assign (mkConst ``trivial)
  | some ``False =>
    let some p ← numbers? t | throwError "both cannot happen, but the numbers do not show it: {g}"
    g.assign p
  | some ``And =>
    let a ← mkFreshExprSyntheticOpaqueMVar t.appFn!.appArg!; let b ← mkFreshExprSyntheticOpaqueMVar t.appArg!
    g.assign (← mkAppM ``And.intro #[a, b])
    walk path a.mvarId!; walk path b.mvarId!
  | some ``Side.fact =>
    let k := (t.getArg! 0).rawNatLit?.getD ((t.getArg! 0).nat?.getD 0); let p := t.appArg!
    if (← get).dropped.contains k then g.admit; return
    match ← fact? p with
    | some h => assign g (← mkAppOptM ``Side.of_fact #[some (t.getArg! 0), none, h])
    | none =>
      say fun _ => do return m!"{path}: dropped {← tidy p}"
      modify fun w => { w with dropped := w.dropped.insert k }
      g.admit
  | some ``Side.together | some ``Side.behind | some ``Side.beside | some ``Side.ends | some ``Side.alone | some ``Side.isDone | some ``Side.isNext =>
    if !((t.appArg!.consumeMData.isAppOf ``Step.next) || (t.appArg!.consumeMData.isAppOf ``Step.done)) then throwError "a round that gives neither a state nor a result: {t}"
    let some t' ← unfoldDefinition? t | throwError "no claim: {t}"
    let t' ← whnfCore t'
    walk path (← g.change t'.headBeta)
  | some ``Both => both path g t
  | some ``Outcome.ifReturns => one path g t
  | _ =>
    let some p ← fact? t | throwError "not shown: {← tidy t}\n{g}"
    assign g p

/-- Goes on after a condition. -/
partial def onward (path : String) (g : Expr) : M Unit := do
  if let some g ← take g.mvarId! then walk path g

partial def deltaOf (e : Expr) : MetaM Expr := do
  let some n := e.getAppFn.constName? | throwError "nothing to look into: {e}"
  let some e' ← delta? e (· == n) | throwError "nothing to look into: {e}"
  return head e'

/-- The goal for two calls. -/
partial def both (path : String) (g : MVarId) (t : Expr) : M Unit := g.withContext do
  let q := t.appArg!; let x := head (t.getArg! 2); let y := head (t.getArg! 3)
  let α := t.getArg! 0; let β := t.getArg! 1
  let again (x y : Expr) : M Unit := do walk path (← g.change (mkApp5 (mkConst ``Both) α β x y q))
  let fresh (p : Expr) : M Expr := mkFreshExprSyntheticOpaqueMVar p
  let mode := q.getAppFn.constName?
  let fx := x.getAppFn.constName?; let fy := y.getAppFn.constName?
  if fx == some ``Outcome.throws then g.assign (← mkAppOptM ``Both.throws #[α, β, x.appArg!, y, q]); return
  if fy == some ``Outcome.throws then g.assign (← mkAppOptM ``Both.second_throws #[α, β, x, y.appArg!, q]); return
  if fx == some ``Outcome.value then
    if fy == some ``Outcome.value then
      -- A number that depends on a question, and that is not the same for both: one goal for each answer.
      if q.isLambda && !isArray α && (x.appArg!.isAppOfArity ``ite 5 || y.appArg!.isAppOfArity ``ite 5) then
        let ways (v : Expr) : MetaM Expr := do
          if v.isAppOfArity ``ite 5 then
            return mkAppN v.getAppFn #[← mkAppM ``Outcome #[v.getArg! 0], v.getArg! 1, v.getArg! 2, ← mkAppM ``Outcome.value #[v.getArg! 3], ← mkAppM ``Outcome.value #[v.getArg! 4]]
          else mkAppM ``Outcome.value #[v]
        let u ← ways x.appArg!; let v ← ways y.appArg!
        let n ← fresh (mkApp5 (mkConst ``Both) α β u v q)
        assign g (← mkAppM (if u.isAppOf ``ite && v.isAppOf ``ite then ``Side.value_if else if u.isAppOf ``ite then ``Side.first_value_if else ``Side.second_value_if) #[n])
        walk path n.mvarId!
        return
      walk path (← g.change (mkApp2 q x.appArg! y.appArg!).headBeta)
    else walk path (← g.change (mkApp3 (mkConst ``Outcome.ifReturns) β y (mkApp q x.appArg!)))
    return
  -- One of them is at its end: what the other one does has nothing to do with the rest of it.
  let finished ← match mode with
    | some ``Side.together => do let s ← shape x; pure s.onlyDone
    | some ``Side.behind => do let s ← shape x; if s.onlyDone then pure (← shape y).onlyNext else pure false
    | _ => pure false
  if finished then
    let a ← fresh (← mkAppM ``Outcome.ifReturns #[x, mkApp2 (mkConst ``Side.isDone) (α.getArg! 0) (α.getArg! 1)])
    let b ← fresh (← withLocalDeclD `b (α.getArg! 1) fun b => do mkForallFVars #[b] (mkApp3 (mkConst ``Outcome.ifReturns) β y (mkApp q (← mkAppOptM ``Step.done #[α.getArg! 0, none, b]))))
    assign g (← mkAppOptM ``Side.apart_done #[none, none, none, x, y, q, a, b])
    walk (path ++ "x") a.mvarId!
    walk (path ++ "y") (← b.mvarId!.intro1).2
    return
  if (mode == some ``Side.behind || mode == some ``Side.beside) && q.getAppNumArgs > 5 && asksNothing (q.getArg! 5) then
    if (← shape x).onlyDone && (← shape y).onlyDone then
      let a ← fresh (← mkAppM ``Outcome.ifReturns #[x, mkApp2 (mkConst ``Side.isDone) (α.getArg! 0) (α.getArg! 1)])
      let b ← fresh (← mkAppM ``Outcome.ifReturns #[y, mkApp2 (mkConst ``Side.isDone) (β.getArg! 0) (β.getArg! 1)])
      if mode == some ``Side.behind then assign g (← mkAppOptM ``Side.behind_done #[none, none, none, none, x, y, q.getArg! 4, q.getArg! 6, a, b])
      else assign g (← mkAppOptM ``Side.beside_done #[none, none, none, none, x, y, q.getArg! 4, a, b])
      walk (path ++ "x") a.mvarId!
      walk (path ++ "y") b.mvarId!
      return
  if mode == some ``Side.behind && (← shape x).onlyNext then
    let a ← fresh (← mkAppM ``Outcome.ifReturns #[x, mkApp2 (mkConst ``Side.isNext) (α.getArg! 0) (α.getArg! 1)])
    assign g (← mkAppOptM ``Side.behind_next #[none, none, none, none, x, y, q.getArg! 4, q.getArg! 5, q.getArg! 6, a])
    walk (path ++ "x") a.mvarId!
    return
  if mode == some ``Side.ends then
    if (← shape x).onlyNext then
      let a ← fresh (← mkAppM ``Outcome.ifReturns #[x, mkApp2 (mkConst ``Side.isNext) (α.getArg! 0) (α.getArg! 1)])
      assign g (← mkAppOptM ``Side.ends_next #[none, none, none, none, x, y, q.getArg! 4, a])
      walk (path ++ "x") a.mvarId!
      return
    if (← shape y).onlyNext then
      let a ← fresh (← mkAppM ``Outcome.ifReturns #[y, mkApp2 (mkConst ``Side.isNext) (β.getArg! 0) (β.getArg! 1)])
      assign g (← mkAppOptM ``Side.ends_second_next #[none, none, none, none, x, y, q.getArg! 4, a])
      walk (path ++ "y") a.mvarId!
      return
  if fx == some ``ite && fy == some ``ite then
    let c := x.getArg! 1; let d := y.getArg! 1
    if let some h ← same? (← tidy c) (← tidy d) then
      let yes ← fresh (← mkArrow c (mkApp5 (mkConst ``Both) α β (x.getArg! 3) (y.getArg! 3) q))
      let no ← fresh (← mkArrow (mkNot c) (mkApp5 (mkConst ``Both) α β (x.getArg! 4) (y.getArg! 4) q))
      assign g (← mkAppOptM ``Both.same_if #[none, none, c, d, x.getArg! 2, y.getArg! 2, none, none, none, none, q, h, yes, no])
      onward (path ++ "l") yes; onward (path ++ "r") no
      return
  if fx == some ``ite then
    let c := x.getArg! 1
    let yes ← fresh (← mkArrow c (mkApp5 (mkConst ``Both) α β (x.getArg! 3) y q))
    let no ← fresh (← mkArrow (mkNot c) (mkApp5 (mkConst ``Both) α β (x.getArg! 4) y q))
    assign g (← mkAppOptM ``Both.first_if #[none, none, c, x.getArg! 2, none, none, none, q, yes, no])
    -- Both do the same work, so the other one is asked its question at once.
    let next := if fy == some ``ite then other else cross
    next (path ++ "l") yes mode; next (path ++ "r") no mode
    return
  if fy == some ``ite then
    let c := y.getArg! 1
    let yes ← fresh (← mkArrow c (mkApp5 (mkConst ``Both) α β x (y.getArg! 3) q))
    let no ← fresh (← mkArrow (mkNot c) (mkApp5 (mkConst ``Both) α β x (y.getArg! 4) q))
    assign g (← mkAppOptM ``Both.second_if #[none, none, c, y.getArg! 2, none, none, none, q, yes, no])
    cross (path ++ "l") yes mode; cross (path ++ "r") no mode
    return
  if fy == some ``Outcome.value then
    walk path (← g.change (mkApp3 (mkConst ``Outcome.ifReturns) α x (← withLocalDeclD `a α fun a => do mkLambdaFVars #[a] (mkApp2 q a y.appArg!).headBeta)))
    return
  if fx == some ``Outcome.bind && fy == some ``Outcome.bind then
    let γ := x.getArg! 0; let u := x.getArg! 2; let v := y.getArg! 2; let f := x.getArg! 3; let k := y.getArg! 3
    if let some h ← known? u v then
      let r := (← inferType h).appArg!
      let n ← fresh (← withLocalDeclD `a γ fun a => withLocalDeclD `b (y.getArg! 0) fun b => do
        mkForallFVars #[a, b] (← mkArrow (mkApp2 r a b).headBeta (mkApp5 (mkConst ``Both) α β (mkApp f a).headBeta (mkApp k b).headBeta q)))
      assign g (← mkAppOptM ``Both.known_call #[none, none, none, none, none, none, f, k, q, r, h, n])
      afterKnown (path ++ "b") n
      return
    let next ← withLocalDeclD `a γ fun a => do mkForallFVars #[a] (mkApp5 (mkConst ``Both) α β (mkApp f a).headBeta (mkApp k a).headBeta q)
    if let some h ← same? (← tidy u) (← tidy v) then
      let n ← fresh next
      assign g (← mkAppOptM ``Both.same_call #[none, none, none, none, none, f, k, q, h, n])
      walk (path ++ "b") (← n.mvarId!.intro1).2
      return
    if u.getAppFn.constName? == v.getAppFn.constName? && !isArray γ then
      let before ← Meta.saveState; let dropped := (← get).dropped
      try
        let equal ← withLocalDeclD `a γ fun a => withLocalDeclD `b γ fun b => do mkLambdaFVars #[a, b] (← mkEq a b)
        let m ← fresh (mkApp5 (mkConst ``Both) γ γ u v equal)
        walk (path ++ "c") m.mvarId!
        let n ← fresh next
        assign g (← mkAppOptM ``Both.call_same #[none, none, none, none, none, f, k, q, m, n])
        walk (path ++ "b") (← n.mvarId!.intro1).2
        return
      catch e =>
        say fun _ => return m!"{path}: the call gives different values: {e.toMessageData}"
        back before; modify fun w => { w with dropped }
    let r ← withLocalDeclD `a γ fun a => withLocalDeclD `b (y.getArg! 0) fun b => do mkLambdaFVars #[a, b] (mkApp5 (mkConst ``Both) α β (mkApp f a).headBeta (mkApp k b).headBeta q)
    let n ← fresh (mkApp5 (mkConst ``Both) γ (y.getArg! 0) u v r)
    assign g (← mkAppOptM ``Both.call #[none, none, none, none, none, none, f, k, q, n])
    walk (path ++ "c") n.mvarId!
    return
  if fx == some ``Outcome.bind then
    let u := x.getArg! 2; let f := x.getArg! 3
    let r ← withLocalDeclD `a (x.getArg! 0) fun a => do mkLambdaFVars #[a] (mkApp5 (mkConst ``Both) α β (mkApp f a).headBeta y q)
    let n ← fresh (mkApp3 (mkConst ``Outcome.ifReturns) (x.getArg! 0) u r)
    assign g (← mkAppOptM ``Both.first_call #[none, none, none, none, f, none, q, n])
    walk (path ++ "f") n.mvarId!
    return
  if fy == some ``Outcome.bind then
    let u := y.getArg! 2; let f := y.getArg! 3
    let r ← withLocalDeclD `a (y.getArg! 0) fun a => do mkLambdaFVars #[a] (mkApp5 (mkConst ``Both) α β x (mkApp f a).headBeta q)
    let n ← fresh (mkApp3 (mkConst ``Outcome.ifReturns) (y.getArg! 0) u r)
    assign g (← mkAppOptM ``Both.second_call #[none, none, none, none, none, f, q, n])
    walk (path ++ "s") n.mvarId!
    return
  if fx == some ``loop && fy == some ``loop then
    loops path g x y q
    return
  if fx != some ``loop then
    if let some h ← known? x y then
      let r := (← inferType h).appArg!
      let n ← fresh (← withLocalDeclD `a α fun a => withLocalDeclD `b β fun b => do mkForallFVars #[a, b] (← mkArrow (mkApp2 r a b).headBeta (mkApp2 q a b).headBeta))
      assign g (← mkAppOptM ``Both.known_result #[none, none, none, none, q, r, h, n])
      afterKnown (path ++ "k") n
      return
    let x' ← deltaOf x
    let y' ← if fx == fy then deltaOf y else pure y
    again x' y'
  else again x (← deltaOf y)

partial def afterKnown (path : String) (n : Expr) : M Unit := do
  let (_, g) ← n.mvarId!.introN 2
  let (h, g) ← g.intro1
  if let some g ← open_ g h then walk path g

/-- What a method gives in both runs when it is called with the first part of an array and with the whole one. It is shown once, without anything from the place of the call, as a theorem of its own. -/
partial def known? (u v : Expr) : M (Option Expr) := do
  let u := head u; let v := head v
  let some name := u.getAppFn.constName? | return none
  if v.getAppFn.constName? != some name || !(`Compiled).isPrefixOf name || !(u.getAppFn == v.getAppFn) then return none
  -- A round of a loop is no call.
  if (← whnfR (← inferType u)).appArg!.isAppOf ``Step then return none
  let as := u.getAppArgs; let bs := v.getAppArgs
  if as.size != bs.size || as.any (·.hasLooseBVars) || bs.any (·.hasLooseBVars) then return none
  -- Which arguments are the same, which are a first part and the whole, and which are smaller and larger numbers.
  let mut kinds := ""; let mut given : Array Expr := #[]
  for a in as, b in bs do
    let a ← tidy a; let b ← tidy b
    if a == b then
      if isArray (← whnfR (← inferType a)) then
        if let some h ← numbers? (← mkLt (← sizeOf a) (mkNatLit 2147483648)) false then kinds := kinds ++ "A"; given := given ++ #[a, h]
        else return none
      else kinds := kinds ++ "="; given := given.push a
    else
      let type ← whnfR (← inferType a)
      if isArray type then
        let some h ← first? a b | return none
        let some k ← numbers? (← mkLt (← sizeOf b) (mkNatLit 2147483648)) false | return none
        kinds := kinds ++ "<"; given := given ++ #[a, b, h, k]
      else if isInt type then
        let some h ← numbers? (← mkLe (← toInt a) (← toInt b)) false | return none
        kinds := kinds ++ "n"; given := given ++ #[a, b, h]
      else return none
  if !(kinds.any fun c => c == '<' || c == 'n') then return none
  let key := s!"{name} {kinds}"
  if let some known := (← get).methods[key]? then return known.map fun h => mkAppN h given
  -- While it is being shown, nothing is known of it.
  modify fun w => { w with methods := w.methods.insert key none }
  let state ← Meta.saveState
  let shown ← try some <$> summary name kinds catch e =>
    back state
    say fun _ => return m!"nothing is known of {key}: {e.toMessageData}"
    pure none
  modify fun w => { w with methods := w.methods.insert key shown }
  return shown.map fun h => mkAppN h given

partial def summary (name : Name) (kinds : String) : M Expr := do
  let f := mkConst name
  let type ← inferType f
  withLCtx {} {} do
    -- One variable for what is the same, and two for what is not.
    let rec go (type : Expr) (ks : List Char) (xs ys vars : Array Expr) : M Expr := do
      match ks, type with
      | k :: ks, .forallE n d b _ =>
        let d ← whnfR d
        withLocalDeclD n d fun x => do
          if k == '=' then go (b.instantiate1 x) ks (xs.push x) (ys.push x) (vars.push x)
          else if k == 'A' then withLocalDeclD `small (← mkLt (← sizeOf x) (mkNatLit 2147483648)) fun h => go (b.instantiate1 x) ks (xs.push x) (ys.push x) (vars ++ #[x, h])
          else withLocalDeclD n d fun y => do
            if k == 'n' then withLocalDeclD `less (← mkLe (← toInt x) (← toInt y)) fun h => go (b.instantiate1 x) ks (xs.push x) (ys.push y) (vars ++ #[x, y, h])
            else withLocalDeclD `first (← firstOf x y) fun h => do withLocalDeclD `small (← mkLt (← sizeOf y) (mkNatLit 2147483648)) fun k => go (b.instantiate1 x) ks (xs.push x) (ys.push y) (vars ++ #[x, y, h, k])
      | [], _ =>
        let u := mkAppN f xs; let v := mkAppN f ys
        let result := (← whnfR (← inferType u)).appArg!
        let result ← whnfR result
        let key := s!"{name} {kinds}"
        let done ← IO.mkRef (default : Expr)
        settle key fun base => do
          let r ← withLocalDeclD `a result fun a => withLocalDeclD `b result fun b => do
            let mut facts := #[]
            for (type, get) in ← parts result pure do
              let a ← get a; let b ← get b
              facts := facts.push (← mkEq a b)
              if isArray type then
                facts := facts.push (← firstOf a b)
                for x in xs, y in ys do
                  let t ← whnfR (← inferType x)
                  if isArray t then
                    facts := facts.push (← mkEq (← sizeOf a) (← sizeOf x)); facts := facts.push (← mkEq (← sizeOf b) (← sizeOf y))
                  else if isInt t then
                    facts := facts.push (← mkEq (← sizeOf a) (← mkAppM ``BitVec.toNat #[x])); facts := facts.push (← mkEq (← sizeOf b) (← mkAppM ``BitVec.toNat #[y]))
            mkLambdaFVars #[a, b] (← conj base facts)
          let g ← mkFreshExprSyntheticOpaqueMVar (mkApp5 (mkConst ``Both) result result u v r)
          done.set g
          let some g ← known g.mvarId! | throwError "never called"
          walk key g
        let g ← instantiateMVars (← done.get)
        if g.hasSorry || g.hasExprMVar then throwError "it was not shown"
        -- A result of which nothing is known is not worth a theorem.
        let r := (← inferType (← done.get)).appArg!
        if !(r.find? fun e => e.isAppOf ``Side.fact).isSome then throwError "nothing"
        let type ← mkForallFVars vars (← instantiateMVars (← inferType (← done.get)))
        let value ← mkLambdaFVars vars g
        mkAuxTheorem type value
      | _, _ => throwError "other arguments"
    go type kinds.toList #[] #[] #[]
where
  /-- What is given, in numbers too. -/
  known (g : MVarId) : N (Option MVarId) := do
    let mut g := g
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail then continue
      let next ← g.withContext do
        let t ← instantiateMVars d.type
        if let some _ := isFirst? t then note g (← mkAppM ``first_size #[d.toExpr])
        else if ← isProp t then note g d.toExpr
        else return some g
      let some g' := next | return none
      g := g'
    for d in ← g.withContext getLCtx do
      if !d.isImplementationDetail && isArray d.type then g ← g.withContext do measure g (← sizeOf d.toExpr)
    return some g

/-- One of two has gone one way, and the other one is asked now. -/
partial def other (path : String) (g : Expr) (mode : Option Name) : M Unit := do
  let some g ← take g.mvarId! | return
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let x := head (t.getArg! 2); let y := head (t.getArg! 3); let q := t.appArg!; let α := t.getArg! 0; let β := t.getArg! 1
    if x.isAppOf ``Outcome.throws then walk path g; return
    let c := y.getArg! 1
    let yes ← mkFreshExprSyntheticOpaqueMVar (← mkArrow c (mkApp5 (mkConst ``Both) α β x (y.getArg! 3) q))
    let no ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (mkNot c) (mkApp5 (mkConst ``Both) α β x (y.getArg! 4) q))
    assign g (← mkAppOptM ``Both.second_if #[none, none, c, y.getArg! 2, none, none, none, q, yes, no])
    cross (path ++ "l") yes mode; cross (path ++ "r") no mode

/-- One of two has gone one way, and the other one has not. -/
partial def cross (path : String) (g : Expr) (mode : Option Name) : M Unit := do
  let some g ← take g.mvarId! | return
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let x := head (t.getArg! 2); let y := head (t.getArg! 3)
    let simple (e : Expr) := e.isAppOf ``Outcome.throws
    if simple x || simple y then walk path g; return
    let bad ← match mode with
      | some ``Side.together => do pure ((← shape x).onlyNext && (← shape y).onlyDone)
      | some ``Side.beside => do let a ← shape x; let b ← shape y; pure (a.onlyNext && b.onlyDone || a.onlyDone && b.onlyNext)
      | _ => pure false
    if bad then
      let f ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
      g.assign (← mkFalseElim t f)
      walk path f.mvarId!
      return
    if mode != some ``Side.behind && mode != some ``Side.ends then
      if let some p ← numbers? (mkConst ``False) false then g.assign (← mkFalseElim t p); return
      let before ← Meta.saveState; let dropped := (← get).dropped
      try walk path g
      catch e =>
        back before; modify fun w => { w with dropped }
        let some p ← numbers? (mkConst ``False) | throw e
        g.assign (← mkFalseElim t p)
      return
    walk path g

/-- The goal for one call. -/
partial def one (path : String) (g : MVarId) (t : Expr) : M Unit := g.withContext do
  let r := t.appArg!; let x := head (t.getArg! 1); let α := t.getArg! 0
  let fresh (p : Expr) : M Expr := mkFreshExprSyntheticOpaqueMVar p
  let nothing ← withLocalDeclD `a α fun a => do
    let c := (mkApp r a).headBeta
    let c := if c.isAppOf ``Outcome.ifReturns then c.appArg! else c
    let c ← if c.isAppOf ``Side.behind then
        let c := if c.getAppNumArgs == 9 then c else mkApp c a
        match ← unfoldDefinition? c with | some c => whnfCore c | none => pure c
      else pure c
    return c.isConstOf ``True
  if nothing then
    if let some p ← (do try return some (← mkAppOptM ``Both.all #[none, x, r, ← withLocalDeclD `a α fun a => mkLambdaFVars #[a] (mkConst ``trivial)]) catch _ => return none) then
      if ← isDefEq (← g.getType) (← inferType p) then g.assign p; return
  match x.getAppFn.constName? with
  | some ``Outcome.value => walk path (← g.change (mkApp r x.appArg!).headBeta)
  | some ``Outcome.throws => g.assign (mkConst ``trivial)
  | some ``ite =>
    let c := x.getArg! 1
    let yes ← fresh (← mkArrow c (mkApp3 (mkConst ``Outcome.ifReturns) α (x.getArg! 3) r))
    let no ← fresh (← mkArrow (mkNot c) (mkApp3 (mkConst ``Outcome.ifReturns) α (x.getArg! 4) r))
    assign g (← mkAppOptM ``Both.alone_if #[none, c, x.getArg! 2, none, none, r, yes, no])
    onward (path ++ "l") yes; onward (path ++ "r") no
  | some ``Outcome.bind =>
    let u := x.getArg! 2; let f := x.getArg! 3
    let r' ← withLocalDeclD `a (x.getArg! 0) fun a => do mkLambdaFVars #[a] (mkApp3 (mkConst ``Outcome.ifReturns) α (mkApp f a).headBeta r)
    let n ← fresh (← withLocalDeclD `a (x.getArg! 0) fun a => do mkForallFVars #[a] (mkApp r' a).headBeta)
    let h ← mkAppOptM ``Both.all #[none, u, r', n]
    assign g (← mkAppOptM ``Both.alone_call #[none, none, u, f, r, h])
    walk (path ++ "b") (← n.mvarId!.intro1).2
  | some ``loop => loopAlone path g x r
  | _ => walk path (← g.change (mkApp3 (mkConst ``Outcome.ifReturns) α (← deltaOf x) r))

/-- Tries relations with fewer and fewer facts, until one of them is kept by every round. -/
partial def settle (key : String) (work : Nat → M Unit) : M Unit := do
  let base ← match (← get).loops[key]? with
    | some b => pure b
    | none => do
      let b := (← get).loops.size * room + 1
      modify fun w => { w with loops := w.loops.insert key b }
      pure b
  let own (w : Work) : Nat := w.dropped.fold (fun n k => if base ≤ k && k < base + room then n + 1 else n) 0
  let before ← Meta.saveState
  let mut tries := 0
  while true do
    let had := own (← get)
    work base
    if own (← get) == had then return
    back before
    tries := tries + 1
    if tries > 20 then throwError "no relation found"

partial def loops (path : String) (g : MVarId) (x y q : Expr) : M Unit := g.withContext do
  -- What is large and the same in both, such as a table that is written down in the method, gets a name.
  let large (f : Expr) : Array Expr := f.getAppArgs.filter fun a => !a.isFVar && !a.hasLooseBVars && !a.hasMVar && a.approxDepth > 8
  let roundOf (l : Expr) : Expr := match (l.getArg! 2).consumeMData with
    | .lam _ _ b _ => b.consumeMData.headBeta
    | f => f
  let others := large (roundOf y)
  if let some a := (large (roundOf x)).find? others.contains then
    let t ← instantiateMVars (← g.getType)
    let g ← g.change (mkApp5 (mkConst ``Both) (t.getArg! 0) (t.getArg! 1) x y q)
    let (_, h) ← g.generalize #[{ expr := a, xName? := some `table }]
    if !((← instantiateMVars (← h.getType)).find? (· == a)).isSome then return ← walk path h
  let σ := x.getArg! 0; let β := x.getArg! 1; let one_ := x.getArg! 2; let s0 := x.getArg! 3
  let τ := y.getArg! 0; let γ := y.getArg! 1; let two := y.getArg! 2; let t0 := y.getArg! 3
  if !(← isDefEq σ τ) then throwError "two loops of different kinds"
  let up ← goingUp τ two
  let relation (base : Nat) (ahead : Bool) : M Expr :=
    withLocalDeclD `s σ fun s => withLocalDeclD `t τ fun t => do mkLambdaFVars #[s, t] (← conj base (← pairFacts σ s0 t0 s t up ahead))
  let fresh (p : Expr) : M Expr := mkFreshExprSyntheticOpaqueMVar p
  let round (rel : Expr) (claim : Expr → Expr → MetaM Expr) : M Expr :=
    withLocalDeclD `s σ fun s => withLocalDeclD `t τ fun t => do
      mkForallFVars #[s, t] (← mkArrow (mkApp2 rel s t).headBeta (← mkAppM ``Both #[(mkApp one_ s).headBeta, (mkApp two t).headBeta, ← claim s t]))
  let enter (path : String) (e : Expr) : M Unit := do
    let (_, g) ← e.mvarId!.introN 2
    for g in ← split g do
      let (h, g) ← g.intro1
      if let some g ← open_ g h then
        g.withContext do walk path (← g.change (← tidy (← g.getType)))
  let nothing ← withLocalDeclD `b β fun b => withLocalDeclD `c γ fun c => mkLambdaFVars #[b, c] (mkConst ``True)
  let started (path : String) (a : Expr) (base : Nat) : M Bool := do
    let before := (← get).dropped.size
    let _ := base
    walk (path ++ "0") a.mvarId!
    return (← get).dropped.size == before
  let start ← Meta.saveState; let dropped := (← get).dropped
  let together : M Bool := do
    if (← get).longer.contains path then return false
    let last ← IO.mkRef (default : Expr)
    try
      settle (path ++ "=") fun base => g.withContext do
        let rel ← relation base false
        let a ← fresh (mkApp2 rel s0 t0).headBeta
        let b ← fresh (← round rel fun _ _ => mkAppOptM ``Side.beside #[σ, τ, β, γ, rel, nothing])
        let c ← fresh (← round rel fun _ _ => mkAppOptM ``Side.ends #[σ, τ, β, γ, q])
        assign g (← mkAppOptM ``Side.beside_then #[σ, τ, β, γ, one_, two, s0, t0, q, rel, a, b, c])
        last.set c
        if ← started path a base then enter (path ++ "=") b
    catch e =>
      say fun _ => return m!"{path}: they do not end together: {e.toMessageData}"
      back start; modify fun w => { w with dropped, longer := w.longer.insert path }
      return false
    enter (path ++ "e") (← last.get)
    return true
  if ← together then return
  let last ← IO.mkRef (default : Expr)
  settle (path ++ ">") fun base => g.withContext do
    let rel ← relation base false; let ahead ← relation (base + room / 2) true
    let a ← fresh (mkApp2 rel s0 t0).headBeta
    let b ← fresh (← round rel fun s t => mkAppOptM ``Side.together #[σ, τ, β, γ, rel, ahead, s, t])
    let c ← fresh (← round ahead fun s _ => mkAppOptM ``Side.behind #[σ, τ, β, γ, ahead, nothing, s])
    let d ← fresh (← round ahead fun _ _ => mkAppOptM ``Side.ends #[σ, τ, β, γ, q])
    assign g (← mkAppOptM ``Side.longer_then #[σ, τ, β, γ, one_, two, s0, t0, q, rel, ahead, a, b, c, d])
    last.set d
    if ← started path a base then
      enter (path ++ ">") b
      enter (path ++ "+") c
  enter (path ++ "e") (← last.get)

partial def loopAlone (path : String) (g : MVarId) (x r : Expr) : M Unit := g.withContext do
  let σ := x.getArg! 0; let β := x.getArg! 1; let one_ := x.getArg! 2; let s0 := x.getArg! 3
  let up ← goingUp σ one_
  let bare := onlyKind r
  settle (path ++ "1") fun base => g.withContext do
    let rel ← withLocalDeclD `s σ fun s => do mkLambdaFVars #[s] (← conj base (← if bare then pure #[] else aloneFacts σ s0 s up))
    let a ← mkFreshExprSyntheticOpaqueMVar (mkApp rel s0).headBeta
    let b ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `s σ fun s => do
      mkForallFVars #[s] (← mkArrow (mkApp rel s).headBeta (← mkAppM ``Outcome.ifReturns #[(mkApp one_ s).headBeta, ← mkAppOptM ``Side.alone #[σ, β, rel, r]])))
    assign g (← mkAppOptM ``Side.loop_alone' #[σ, β, one_, s0, r, rel, a, b])
    walk (path ++ "0") a.mvarId!
    let (_, g) ← b.mvarId!.intro1
    for g in ← split g do
      let (h, g) ← g.intro1
      if let some g ← open_ g h then
        g.withContext do walk (path ++ "1") (← g.change (← tidy (← g.getType)))
end

/-- Every input that was cut off gets a name, with what is known of it. -/
def cutInputs (g : MVarId) : N MVarId := g.withContext do
  let mut g := g
  let t ← instantiateMVars (← g.getType)
  let found ← IO.mkRef (#[] : Array Expr)
  Meta.forEachExpr t fun e => do
    if cut e && !(← found.get).contains e then found.modify (·.push e)
  let cuts ← found.get
  for e in cuts do
    g ← g.withContext do
      let a := e.getArg! 1; let n := e.getArg! 3
      let (h, g) ← (← g.assert `first (← firstOf e a) (← mkAppM ``first_extract #[a, n])).intro1
      let (k, g) ← (← g.assert `size (← mkEq (← sizeOf e) (← mkAppM ``Min.min #[n, ← sizeOf a])) (← mkAppM ``Side.cut_size #[a, n])).intro1
      let (now, _, g) ← g.withContext do g.generalizeHyp #[{ expr := e, xName? := some `part }] #[h, k]
      let some g ← g.withContext do note g (← mkAppM ``first_size #[now.get h]) | throwError "no input"
      let some g ← g.withContext do note g (now.get k) | throwError "no input"
      measure g (← g.withContext do sizeOf ((← instantiateMVars (← (now.get k).fvarId!.getType)).getArg! 1).appArg!)
  -- What is given about the other inputs.
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail || #[`first, `size, `number, `len].contains d.userName.eraseMacroScopes then continue
    if ← g.withContext (isProp d.type) then
      let some g' ← note g d.toExpr | throwError "what is given cannot be"
      g := g'
  for d in ← g.withContext getLCtx do
    if !d.isImplementationDetail && cuts.any fun e => e.getArg! 1 == d.toExpr then g ← measure g (← g.withContext (sizeOf d.toExpr))
  return g
where
  cut (e : Expr) : Bool := e.isAppOfArity ``Array.extract 4 && !e.hasLooseBVars && (e.getArg! 1).isFVar

syntax "side_by_side" ("!")? : tactic
/-- Goes through two runs of a method at once, one for the first part of the input and one for the whole, and finds by itself what holds of the variables of both before each round. -/
elab_rules : tactic
  | `(tactic| side_by_side $[!%$t]?) => withMainContext do
    let talk := t.isSome
    let tools ← tools
    let g ← (cutInputs (← getMainGoal)).run tools
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let mut g := g
      if t.isAppOf ``Outcome.ifReturns then
        let q ← lambdaTelescope t.appArg! fun xs b => do
          let b := b.headBeta
          if xs.size == 1 && b.isAppOfArity ``Outcome.ifReturns 3 && !(b.getArg! 1).containsFVar xs[0]!.fvarId! then
            return some (b.getArg! 0, b.getArg! 1, ← mkLambdaFVars xs b.appArg!)
          else return none
        if let some (β, y, q) := q then g ← g.change (mkApp5 (mkConst ``Both) (t.getArg! 0) β (t.getArg! 1) y q)
      let ((), _) ← ((walk "" g).run { talk }).run tools
    replaceMainGoal []

/-! Going through two methods that have to do the same -/
/-- With a mark for a search whose proof is thrown away. -/
abbrev A := ReaderT Bool M

/-- What cannot be shown is an error in the proof, and nothing in a search. -/
def searching : A Bool := fun b => pure b

def fail (g : MVarId) (text : MessageData) : A Unit := do
  if ← searching then g.admit else throwError text

/-- What may hold of two states before a round of each: which parts are equal, and that no array changes its length. -/
def twinFacts (σ τ s0 t0 s t : Expr) (up : Array Bool) : N (Array Expr) := do
  let mut facts := #[]
  let ones ← parts σ pure; let twos ← parts τ pure
  for (type, get) in ones do
    for (type', get') in twos do
      if ← withReducible (isDefEq type type') then facts := facts.push (← mkEq (← get s) (← get' t))
  for (type, get) in ones do
    if isArray type then facts := facts.push (← mkEq (← sizeOf (← get s)) (← sizeOf (← get s0)))
  for (type, get) in twos do
    if isArray type then facts := facts.push (← mkEq (← sizeOf (← get t)) (← sizeOf (← get t0)))
  if (← readThe Tools).wide then
    let mut sizes := #[]
    for (type, get) in twos do
      if isArray type then sizes := sizes.push (← sizeOf (← get t))
    for d in ← getLCtx do
      if !d.isImplementationDetail && isArray d.type && sizes.size < 3 then sizes := sizes.push (← sizeOf d.toExpr)
    for (_, get) in twos, up in up do
      if !up then continue
      let i ← toInt (← get t); let start ← toInt (← get t0)
      facts := facts.push (← mkAppM ``LE.le #[start, i])
      for size in sizes do
        let size ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, size]
        facts := facts.push (← mkAppM ``LE.le #[i, size])
        facts := facts.push (mkOr (← mkAppM ``LE.le #[i, start]) (← mkAppM ``LT.lt #[i, size]))
  return facts

/-- Both conditions cannot be true at the same time. -/
def cannot? (g : MVarId) (deep : Bool) : N (Option Expr) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Not 1 then
      if let some h ← hypothesis? t.appArg! then return some (mkApp d.toExpr h)
  numbers? (mkConst ``False) deep

/-- A call whose first step can be seen: nothing is left to look into. -/
partial def opened (x : Expr) : MetaM Expr := do
  let x := head x
  if x.isAppOfArity ``Side.into 5 then
    let step := head (x.getArg! 4); let σ := x.getArg! 0; let β := x.getArg! 2
    let result := mkApp2 (mkConst ``Step) σ β
    if step.isAppOf ``Step.next then return mkApp2 (mkConst ``Outcome.value) result (mkApp3 (mkConst ``Step.next) σ β step.appArg!)
    if step.isAppOf ``Step.done then
      return ← opened (mkApp4 (mkConst ``Outcome.bind) β result (mkApp (x.getArg! 3) step.appArg!)
        (.lam `b β (mkApp2 (mkConst ``Outcome.value) result (mkApp3 (mkConst ``Step.done) σ β (.bvar 0))) .default))
    return x
  if !x.isAppOf ``Outcome.bind then return x
  let u := head (x.getArg! 2); let f := x.getArg! 3
  if u.isAppOf ``Side.into then
    let v ← opened u
    if !v.isAppOf ``Side.into then return ← opened (mkApp4 (mkConst ``Outcome.bind) (x.getArg! 0) (x.getArg! 1) v f)
    return x
  match u.getAppFn.constName? with
  | some ``Outcome.value => opened (mkApp f u.appArg!)
  | some ``Outcome.throws => mkAppOptM ``Outcome.throws #[x.getArg! 1, u.appArg!]
  | _ => return x

mutual
partial def alike (path : String) (g : MVarId) : A Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  match t.getAppFn.constName? with
  | some ``True => g.assign (mkConst ``trivial)
  | some ``False =>
    if let some p ← cannot? g true then g.assign p else fail g m!"the two do different things here:\n{g}"
  | some ``And =>
    let a ← mkFreshExprSyntheticOpaqueMVar t.appFn!.appArg!; let b ← mkFreshExprSyntheticOpaqueMVar t.appArg!
    g.assign (← mkAppM ``And.intro #[a, b])
    alike path a.mvarId!; alike path b.mvarId!
  | some ``Side.fact =>
    let k := (t.getArg! 0).rawNatLit?.getD ((t.getArg! 0).nat?.getD 0); let p := t.appArg!
    if (← get).dropped.contains k then g.admit; return
    match ← fact? p with
    | some h => assign g (← mkAppOptM ``Side.of_fact #[some (t.getArg! 0), none, h])
    | none =>
      say fun _ => do return m!"{path}: dropped {← tidy p}"
      modify fun w => { w with dropped := w.dropped.insert k }
      g.admit
  | some ``Side.beside | some ``Side.kept =>
    let step (e : Expr) := let e := e.consumeMData; e.isAppOf ``Step.next || e.isAppOf ``Step.done
    if !step t.appArg! || !step t.appFn!.appArg! then return ← fail g m!"a round that gives neither a state nor a result: {t}"
    let some t' ← unfoldDefinition? t | throwError "no claim: {t}"
    alike path (← g.change (← whnfCore t').headBeta)
  | some ``Alike => both' path g t
  | _ =>
    if let some p ← fact? t then return ← assign g p
    if let some p ← cannot? g true then g.assign (← mkFalseElim t p); return
    fail g m!"not shown: {← tidy t}\n{g}"

/-- One of two has gone one way. If the two ways exclude each other, there is nothing to show. -/
partial def alikeAfter (path : String) (e : Expr) (crossed : Bool) : A Unit := do
  let some g ← take e.mvarId! | return
  if crossed then
    if let some p ← cannot? g false then g.assign (← g.withContext do mkFalseElim (← g.getType) p); return
  alike path g

partial def both' (path : String) (g : MVarId) (t : Expr) : A Unit := g.withContext do
  let α := t.getArg! 0; let β := t.getArg! 1; let q := t.appArg!
  let x ← opened (t.getArg! 2); let y ← opened (t.getArg! 3)
  let claim (x y : Expr) := mkApp5 (mkConst ``Alike) α β x y q
  let again (x y : Expr) : A Unit := do alike path (← g.change (claim x y))
  let fresh (p : Expr) : A Expr := mkFreshExprSyntheticOpaqueMVar p
  let fx := x.getAppFn.constName?; let fy := y.getAppFn.constName?
  let ends (f : Option Name) := f == some ``Outcome.value || f == some ``Outcome.throws || f == some ``Outcome.unfinished
  -- In a search only the states with which both go on are looked at.
  if ← searching then
    if q.isAppOf ``Side.kept then
      if (← shape x).onlyDone || (← shape y).onlyDone then g.admit; return
  if fx == some ``Outcome.value && fy == some ``Outcome.value then
    -- A value that depends on a question, and that is not the same for both: one goal for each answer.
    let a := x.appArg!; let b := y.appArg!
    let isStep := α.isAppOf ``Step
    let inner (e : Expr) : Option Expr :=
      -- The first question in a state or a result, wherever it stands.
      e.find? fun e => e.isAppOfArity ``ite 5 && !e.hasLooseBVars && !(e.getArg! 0).isProp
    let _ := isStep
    if let some i := (inner a).orElse fun _ => inner b then
      if (← same? (← tidy a) (← tidy b)).isNone then
        let c := i.getArg! 1
        let yes ← fresh (← mkArrow c (claim x y)); let no ← fresh (← mkArrow (mkNot c) (claim x y))
        let decided (e : Expr) (h : Expr) (way : Name) : MetaM Simp.Result := do
          let k ← mkAppOptM way #[none, i.getArg! 2, h, none, i.getArg! 3, i.getArg! 4]
          let e' ← kabstract e i
          let some (_, _, r) := (← inferType k).eq? | throwError "no equation"
          return { expr := e'.instantiate1 r, proof? := some (← mkCongrArg (← withLocalDeclD `o (← inferType i) fun o => mkLambdaFVars #[o] (e'.instantiate1 o)) k) }
        let g ← g.change (claim x y)
        g.assign (← mkAppOptM ``Side.either_way #[c, i.getArg! 2, claim x y, yes, no])
        for (n, way) in [(yes, ``Side.when_true), (no, ``Side.when_false)] do
          let (h, n) ← n.mvarId!.intro1
          let some n ← n.withContext do note n (mkFVar h) | continue
          n.withContext do
            if let some p ← cannot? n false then n.assign (← mkFalseElim (← n.getType) p)
            else
              let r ← decided (← n.getType) (mkFVar h) way
              let rest ← fresh r.expr
              n.assign (← mkAppM ``Eq.mpr #[← r.getProof, rest])
              alike path rest.mvarId!
        return
  if ends fx && ends fy then
    if fx == some ``Outcome.value && fy == some ``Outcome.value then return ← alike path (← g.change (mkApp2 q x.appArg! y.appArg!).headBeta)
    if fx == some ``Outcome.throws && fy == some ``Outcome.throws && x.appArg! == y.appArg! then
      return ← assign g (← mkAppOptM ``Alike.throws #[α, β, x.appArg!, q])
    if fx == some ``Outcome.unfinished && fy == fx then return ← assign g (← mkAppOptM ``Alike.unfinished #[α, β, q])
    if let some p ← cannot? g true then g.assign (← mkFalseElim t p); return
    return ← fail g m!"one of the two throws, or both throw different exceptions:\n{g}"
  let ways (f : Option Name) (x : Expr) : Option (Expr × Expr × Expr × Expr) :=
    if f == some ``ite then some (x.getArg! 1, x.getArg! 2, x.getArg! 3, x.getArg! 4) else none
  -- A question at the beginning of a call that something follows is asked first.
  let up (x : Expr) : MetaM (Option Expr) := do
    if x.isAppOf ``Side.into && (head (x.getArg! 4)).isAppOfArity ``ite 5 then return none
    if !x.isAppOf ``Outcome.bind then return none
    let u := head (x.getArg! 2); let f := x.getArg! 3
    if u.isAppOf ``ite then
      let β := x.getArg! 1
      let next (u : Expr) := mkApp4 (mkConst ``Outcome.bind) (x.getArg! 0) β u f
      return some (mkAppN (mkConst ``ite [1]) #[← mkAppM ``Outcome #[β], u.getArg! 1, u.getArg! 2, next (u.getArg! 3), next (u.getArg! 4)])
    if u.isAppOf ``Outcome.bind then
      let v := u.getArg! 2; let k := u.getArg! 3
      return some (← mkAppM ``Outcome.bind #[v, ← withLocalDeclD `a (u.getArg! 0) fun a => do mkLambdaFVars #[a] (← mkAppM ``Outcome.bind #[(mkApp k a).headBeta, f])])
    return none
  let same (x' : Expr) (h : Name) (first : Bool) : A Unit := do
    let u := head ((if first then x else y).getArg! 2)
    let eq ← if h == ``Outcome.bind_ite then mkAppOptM h #[none, none, u.getArg! 1, u.getArg! 2, u.getArg! 3, u.getArg! 4, (if first then x else y).getArg! 3]
      else mkAppM h #[u.getArg! 2, u.getArg! 3, (if first then x else y).getArg! 3]
    let n ← fresh (if first then claim x' y else claim x x')
    let g' ← g.change (claim x y)
    let p ← withLocalDeclD `o (← inferType x') fun o => do mkLambdaFVars #[o] (if first then claim o y else claim x o)
    g'.assign (← mkAppOptM ``Eq.mpr #[none, none, ← mkCongrArg p eq, n])
    alike path n.mvarId!
  if fx == some ``Outcome.bind && fy == some ``Outcome.bind then
    let γ := x.getArg! 0; let u := x.getArg! 2; let v := y.getArg! 2; let f := x.getArg! 3; let k := y.getArg! 3
    let sameType ← withReducible (isDefEq γ (y.getArg! 0))
    let next ← withLocalDeclD `a γ fun a => do
      if sameType then mkForallFVars #[a] (mkApp5 (mkConst ``Alike) α β (mkApp f a).headBeta (mkApp k a).headBeta q) else return mkConst ``True
    if sameType then
      if let some h ← same? (← tidy u) (← tidy v) then
        let n ← fresh next
        assign g (← mkAppOptM ``Alike.same_call #[none, none, none, none, none, f, k, q, h, n])
        return ← alike (path ++ "b") (← n.mvarId!.intro1).2
    let calls (e : Expr) := let n := (head e).getAppFn.constName?; n != some ``ite && n != some ``Outcome.bind && !ends n
    if calls u && calls v then
      if sameType then
        let before ← Meta.saveState; let work ← get
        try
          let equal ← withLocalDeclD `a γ fun a => withLocalDeclD `b γ fun b => do mkLambdaFVars #[a, b] (← mkEq a b)
          let m ← fresh (mkApp5 (mkConst ``Alike) γ γ u v equal)
          withReader (fun _ => false) do alike (path ++ "c") m.mvarId!
          let n ← fresh next
          assign g (← mkAppOptM ``Alike.call_same #[none, none, none, none, none, f, k, q, m, n])
          return ← alike (path ++ "b") (← n.mvarId!.intro1).2
        catch e =>
          say fun _ => return m!"{path}: the calls give different values: {e.toMessageData}"
          back before; set work
      -- One of them has a method of its own for something that the other one does itself.
      let u' ← opened u; let v' ← opened v
      let isLoop (e : Expr) := e.isAppOf ``loop
      if !(isLoop u' && isLoop v') then
        if !isLoop u' then return ← again (mkApp4 (mkConst ``Outcome.bind) γ α (← deltaOf u') f) y
        return ← again x (mkApp4 (mkConst ``Outcome.bind) (y.getArg! 0) β (← deltaOf v') k)
      -- Two loops with something after them that the other one does partly in its last round.
      return ← mergedLoop path g claim x y true
  if let some x' ← up x then return ← same x' (if x'.isAppOf ``ite then ``Outcome.bind_ite else ``Outcome.bind_bind) true
  if let some y' ← up y then return ← same y' (if y'.isAppOf ``ite then ``Outcome.bind_ite else ``Outcome.bind_bind) false
  if let some (c, i, a, b) := ways fx x then
    if let some (d, j, a', b') := ways fy y then
      if let some h ← same? (← tidy c) (← tidy d) then
        let yes ← fresh (← mkArrow c (claim a a')); let no ← fresh (← mkArrow (mkNot c) (claim b b'))
        assign g (← mkAppOptM ``Alike.same_if #[none, none, c, d, i, j, none, none, none, none, q, h, yes, no])
        alikeAfter (path ++ "l") yes false; alikeAfter (path ++ "r") no false
        return
    let yes ← fresh (← mkArrow c (claim a y)); let no ← fresh (← mkArrow (mkNot c) (claim b y))
    assign g (← mkAppOptM ``Alike.first_if #[none, none, c, i, none, none, none, q, yes, no])
    alikeAfter (path ++ "l") yes true; alikeAfter (path ++ "r") no true
    return
  if let some (d, j, a, b) := ways fy y then
    let yes ← fresh (← mkArrow d (claim x a)); let no ← fresh (← mkArrow (mkNot d) (claim x b))
    assign g (← mkAppOptM ``Alike.second_if #[none, none, d, j, none, none, none, q, yes, no])
    alikeAfter (path ++ "l") yes true; alikeAfter (path ++ "r") no true
    return
  if fx == some ``loop && fy == some ``loop then return ← loops' path g x y q
  -- What is a method of its own is looked into.
  let look (x : Expr) : MetaM (Option Expr) := do
    if x.isAppOf ``Outcome.bind then
      let u := head (x.getArg! 2)
      if u.isAppOf ``loop then return none
      return some (mkApp4 (mkConst ``Outcome.bind) (x.getArg! 0) (x.getArg! 1) (← deltaOf u) (x.getArg! 3))
    if x.isAppOf ``loop || ends x.getAppFn.constName? then return none
    return some (← deltaOf x)
  match ← look x, ← look y with
  | some x', some y' => if fx == fy then again x' y' else again x' y
  | some x', none => again x' y
  | none, some y' => again x y'
  | none, none =>
    -- What one of them does after a loop, the other one does in its last round.
    let after (x : Expr) := x.isAppOf ``Outcome.bind && (head (x.getArg! 2)).isAppOf ``loop
    if after x || after y then return ← mergedLoop path g claim x y (after x)
    if let some p ← cannot? g true then g.assign (← mkFalseElim t p); return
    -- What one of them asks before its loop, the other one asks in its first round: whether something is null, as a rule. One round is enough for that.
    if (fx == some ``loop && ends fy || fy == some ``loop && ends fx) && !path.contains 'n' then return ← firstRound (path ++ "n") g claim x y (fx == some ``loop)
    fail g m!"one of the two has a loop here, and the other one has none"

/-- A loop is its first round and what comes after it. -/
partial def firstRound (path : String) (g : MVarId) (claim : Expr → Expr → Expr) (x y : Expr) (first : Bool) : A Unit := g.withContext do
  let l := if first then x else y
  let eq ← mkAppM ``loop_eq #[l.getArg! 2, l.getArg! 3]
  let some (_, _, z) := (← inferType eq).eq? | throwError "no equation"
  let n ← mkFreshExprSyntheticOpaqueMVar (if first then claim z y else claim x z)
  let p ← withLocalDeclD `o (← inferType z) fun o => do mkLambdaFVars #[o] (if first then claim o y else claim x o)
  let g ← g.change (claim x y)
  g.assign (← mkAppOptM ``Eq.mpr #[none, none, ← mkCongrArg p eq, n])
  alike path n.mvarId!

/-- What comes after a loop belongs to its last round from here on. -/
partial def mergedLoop (path : String) (g : MVarId) (claim : Expr → Expr → Expr) (x y : Expr) (first : Bool) : A Unit := g.withContext do
  let e := if first then x else y; let l := head (e.getArg! 2)
  let l ← opened l
  let eq ← mkAppM ``loop_then #[l.getArg! 2, l.getArg! 3, e.getArg! 3]
  let some (_, _, z) := (← inferType eq).eq? | throwError "no equation"
  let n ← mkFreshExprSyntheticOpaqueMVar (if first then claim z y else claim x z)
  let p ← withLocalDeclD `o (← inferType z) fun o => do mkLambdaFVars #[o] (if first then claim o y else claim x o)
  let g ← g.change (claim x y)
  g.assign (← mkAppOptM ``Eq.mpr #[none, none, ← mkCongrArg p eq, n])
  alike path n.mvarId!

partial def loops' (path : String) (g : MVarId) (x y q : Expr) : A Unit := g.withContext do
  let σ := x.getArg! 0; let β := x.getArg! 1; let one_ := x.getArg! 2; let s0 := x.getArg! 3
  let τ := y.getArg! 0; let γ := y.getArg! 1; let two := y.getArg! 2; let t0 := y.getArg! 3
  let up ← if (← readThe Tools).wide then goingUp τ two else pure #[]
  let relation (base : Nat) : M Expr :=
    withLocalDeclD `s σ fun s => withLocalDeclD `t τ fun t => do mkLambdaFVars #[s, t] (← conj base (← twinFacts σ τ s0 t0 s t up))
  let round (rel claim : Expr) : M Expr :=
    withLocalDeclD `s σ fun s => withLocalDeclD `t τ fun t => do
      mkForallFVars #[s, t] (← mkArrow (mkApp2 rel s t).headBeta (← mkAppM ``Alike #[(mkApp one_ s).headBeta, (mkApp two t).headBeta, claim]))
  let enter (path : String) (e : Expr) : A Unit := do
    let (_, g) ← e.mvarId!.introN 2
    for g in ← split g do
      let (h, g) ← g.intro1
      if let some g ← open_ g h then g.withContext do alike path (← g.change (← tidy (← g.getType)))
  -- First the search for what holds before each round.
  let found ← IO.mkRef 0
  settle (path ++ "~") fun base => do
    found.set base
    let before ← Meta.saveState
    let rel ← relation base
    let size := (← get).dropped.size
    let a ← mkFreshExprSyntheticOpaqueMVar (mkApp2 rel s0 t0).headBeta
    ((alike (path ++ "0") a.mvarId!).run true)
    if (← get).dropped.size == size then
      let b ← mkFreshExprSyntheticOpaqueMVar (← round rel (← mkAppOptM ``Side.kept #[σ, τ, β, γ, rel]))
      (enter (path ++ "~") b).run true
    back before
  let rel ← relation (← found.get)
  let a ← mkFreshExprSyntheticOpaqueMVar (mkApp2 rel s0 t0).headBeta
  let b ← mkFreshExprSyntheticOpaqueMVar (← round rel (← mkAppOptM ``Side.beside #[σ, τ, β, γ, rel, q]))
  assign g (← mkAppOptM ``loop_alike #[σ, τ, β, γ, one_, two, s0, t0, q, rel, a, b])
  alike (path ++ "0") a.mvarId!
  enter (path ++ "=") b
end

syntax "round_by_round" ("!")? : tactic
/-- Goes through two methods at once and shows that they give the same, or throw the same. It finds by itself which variables of their loops are equal before each round. -/
elab_rules : tactic
  | `(tactic| round_by_round $[!%$loud]?) => withMainContext do
    let tools := { ← tools with exact := true }
    let g ← (cutInputs (← getMainGoal)).run tools
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let some (type, x, y) := t.eq? | throwError "not an equation between two calls"
      let equal ← withLocalDeclD `a type.appArg! fun a => withLocalDeclD `b type.appArg! fun b => do mkLambdaFVars #[a, b] (← mkEq a b)
      let n ← mkFreshExprSyntheticOpaqueMVar (mkApp5 (mkConst ``Alike) type.appArg! type.appArg! x y equal)
      g.assign (← mkAppM ``Alike.same #[n])
      let go (tools : Tools) := do discard <| (((alike "" n.mvarId!).run false).run { talk := loud.isSome }).run tools
      let before ← Meta.saveState
      try go tools
      catch _ => back before; go { tools with wide := true }
      if (← instantiateMVars (mkMVar g)).hasSorry then throwError "no proof was found"
    replaceMainGoal []
end
end Side
end Dotnet
