-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Dotnet
import Lean.Elab.Tactic

/-!
Help for proofs about models of compiled C# methods. Nothing here is part of a statement: the
kernel checks what a proof uses of it.
-/

namespace Dotnet

/-! ### Fixed-size numbers as plain numbers -/

theorem bmod8 (x : Int) : x.bmod 256 = (x + 128) % 256 - 128 := by rw [Int.bmod_def]; split <;> omega
theorem bmod16 (x : Int) : x.bmod 65536 = (x + 32768) % 65536 - 32768 := by rw [Int.bmod_def]; split <;> omega
theorem bmod32 (x : Int) : x.bmod 4294967296 = (x + 2147483648) % 4294967296 - 2147483648 := by rw [Int.bmod_def]; split <;> omega
theorem bmod64 (x : Int) : x.bmod 18446744073709551616 = (x + 9223372036854775808) % 18446744073709551616 - 9223372036854775808 := by
  rw [Int.bmod_def]; split <;> omega

/-! What stays within the range is the number itself. -/
theorem fits8 (x : Int) (h : -128 ≤ x ∧ x < 128) : x.bmod 256 = x := by rw [bmod8]; omega
theorem fits16 (x : Int) (h : -32768 ≤ x ∧ x < 32768) : x.bmod 65536 = x := by rw [bmod16]; omega
theorem fits32 (x : Int) (h : -2147483648 ≤ x ∧ x < 2147483648) : x.bmod 4294967296 = x := by rw [bmod32]; omega
theorem fits64 (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : x.bmod 18446744073709551616 = x := by rw [bmod64]; omega

/-- `/` of C# rounds towards zero. -/
theorem tdiv_eq (a b : Int) : a.tdiv b = if 0 ≤ a then a / b else -(-a / b) := by
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by assumption)
  · rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]

/-- `%` of C# has the sign of the first number. -/
theorem tmod_eq (a b : Int) : a.tmod b = if 0 ≤ a then a % b else -(-a % b) := by
  split
  · exact Int.tmod_eq_emod_of_nonneg (by assumption)
  · rw [← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod, Int.neg_neg]

theorem range8 (x : BitVec 8) : x.toNat < 128 ∧ x.toInt = x.toNat ∨ 128 ≤ x.toNat ∧ x.toNat < 256 ∧ x.toInt = x.toNat - 256 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega
theorem range16 (x : BitVec 16) : x.toNat < 32768 ∧ x.toInt = x.toNat ∨ 32768 ≤ x.toNat ∧ x.toNat < 65536 ∧ x.toInt = x.toNat - 65536 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega
theorem range32 (x : BitVec 32) : x.toNat < 2147483648 ∧ x.toInt = x.toNat
    ∨ 2147483648 ≤ x.toNat ∧ x.toNat < 4294967296 ∧ x.toInt = x.toNat - 4294967296 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega
theorem range64 (x : BitVec 64) : x.toNat < 9223372036854775808 ∧ x.toInt = x.toNat
    ∨ 9223372036854775808 ≤ x.toNat ∧ x.toNat < 18446744073709551616 ∧ x.toInt = x.toNat - 18446744073709551616 := by
  have := x.isLt; have := x.toInt_eq_toNat_cond; split at this <;> omega

theorem toInt_widen {w v : Nat} (x : BitVec w) (h : w ≤ v) : (x.signExtend v).toInt = x.toInt := BitVec.toInt_signExtend_of_le h

theorem toInt_narrow {w v : Nat} (x : BitVec w) (h : v ≤ w) : (x.setWidth v).toInt = x.toInt.bmod (2 ^ v) := by
  rw [BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 h)]

theorem toInt_widen_zeros {w v : Nat} (x : BitVec w) (h : w < v) : (x.setWidth v).toInt = x.toNat := by
  have small : (x.setWidth v).toNat = x.toNat := BitVec.toNat_setWidth_of_le (by omega)
  have := x.isLt
  have : 2 ^ (w + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), small]

theorem toNat_wide (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := BitVec.toNat_setWidth_of_le (by omega)

/-! The product of two numbers of 32 bits fits into 64. -/
theorem toNat_mul_wide (x y : BitVec 32) : (x.setWidth 64 * y.setWidth 64).toNat = x.toNat * y.toNat := by
  have : x.toNat * y.toNat < 4294967296 * 4294967296 := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega), Nat.mod_eq_of_lt (by omega)]
theorem toInt_mul_wide (x y : BitVec 32) : (x.signExtend 64 * y.signExtend 64).toInt = x.toInt * y.toInt := by
  have : (x.toInt * y.toInt).natAbs ≤ 2147483648 * 2147483648 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by have := range32 x; omega) (by have := range32 y; omega)
  rw [BitVec.toInt_mul, toInt_widen _ (by omega), toInt_widen _ (by omega), fits64 _ (by omega)]

/-! The two halves of the product of two numbers of 64 bits, as `Math.BigMul` gives them. -/
theorem toNat_mul_shifted (x y : BitVec 64) : ((x.setWidth 128 * y.setWidth 128) >>> 64#32).toNat = x.toNat * y.toNat / 18446744073709551616 := by
  have : x.toNat * y.toNat < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega),
    show (64#32).toNat = 64 from rfl, Nat.shiftRight_eq_div_pow]
  omega
theorem toNat_mul_upper (x y : BitVec 64) :
    (((x.setWidth 128 * y.setWidth 128) >>> 64#32).setWidth 64).toNat = x.toNat * y.toNat / 18446744073709551616 := by
  have : x.toNat * y.toNat < 18446744073709551616 * 18446744073709551616 := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
  rw [BitVec.toNat_setWidth, toNat_mul_shifted]
  omega
theorem mul_lower (x y : BitVec 64) : (x.setWidth 128 * y.setWidth 128).setWidth 64 = x * y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega)]
  omega
theorem mul_lower_signed (x y : BitVec 64) : (x.signExtend 128 * y.signExtend 128).setWidth 64 = x * y := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_narrow _ (by omega), BitVec.toInt_mul, toInt_widen _ (by omega), toInt_widen _ (by omega), BitVec.toInt_mul]
  exact Int.bmod_bmod_of_dvd ⟨18446744073709551616, rfl⟩
theorem toInt_mul_upper (x y : BitVec 64) :
    (((x.signExtend 128 * y.signExtend 128) >>> 64#32).setWidth 64).toInt = x.toInt * y.toInt / 18446744073709551616 := by
  have : (x.toInt * y.toInt).natAbs ≤ 9223372036854775808 * 9223372036854775808 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by have := range64 x; omega) (by have := range64 y; omega)
  have whole : (x.signExtend 128 * y.signExtend 128).toInt = x.toInt * y.toInt := by
    rw [BitVec.toInt_mul, toInt_widen _ (by omega), toInt_widen _ (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  rw [← whole, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (64#32).toNat = 64 from rfl, Nat.shiftRight_eq_div_pow,
    BitVec.toInt_eq_toNat_bmod]
  have := (x.signExtend 128 * y.signExtend 128).isLt
  generalize (x.signExtend 128 * y.signExtend 128).toNat = n at *
  simp only [Int.bmod_def]
  omega

/-- `&` with a mask of the lowest `k` bits is a remainder. -/
theorem toNat_low {w : Nat} (x m : BitVec w) (k : Nat) (h : m.toNat = 2 ^ k - 1) : (x &&& m).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-! The masks that code uses most. -/
theorem low32_1 (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := toNat_low x _ 1 rfl
theorem low32_2 (x : BitVec 32) : (x &&& 3#32).toNat = x.toNat % 4 := toNat_low x _ 2 rfl
theorem low32_3 (x : BitVec 32) : (x &&& 7#32).toNat = x.toNat % 8 := toNat_low x _ 3 rfl
theorem low32_4 (x : BitVec 32) : (x &&& 15#32).toNat = x.toNat % 16 := toNat_low x _ 4 rfl
theorem low32_5 (x : BitVec 32) : (x &&& 31#32).toNat = x.toNat % 32 := toNat_low x _ 5 rfl
theorem low32_6 (x : BitVec 32) : (x &&& 63#32).toNat = x.toNat % 64 := toNat_low x _ 6 rfl
theorem low32_7 (x : BitVec 32) : (x &&& 127#32).toNat = x.toNat % 128 := toNat_low x _ 7 rfl
theorem low32_8 (x : BitVec 32) : (x &&& 255#32).toNat = x.toNat % 256 := toNat_low x _ 8 rfl
theorem low32_16 (x : BitVec 32) : (x &&& 65535#32).toNat = x.toNat % 65536 := toNat_low x _ 16 rfl
theorem low64_1 (x : BitVec 64) : (x &&& 1#64).toNat = x.toNat % 2 := toNat_low x _ 1 rfl
theorem low64_2 (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := toNat_low x _ 2 rfl
theorem low64_3 (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := toNat_low x _ 3 rfl
theorem low64_4 (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := toNat_low x _ 4 rfl
theorem low64_5 (x : BitVec 64) : (x &&& 31#64).toNat = x.toNat % 32 := toNat_low x _ 5 rfl
theorem low64_6 (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := toNat_low x _ 6 rfl
theorem low64_7 (x : BitVec 64) : (x &&& 127#64).toNat = x.toNat % 128 := toNat_low x _ 7 rfl
theorem low64_8 (x : BitVec 64) : (x &&& 255#64).toNat = x.toNat % 256 := toNat_low x _ 8 rfl
theorem low64_16 (x : BitVec 64) : (x &&& 65535#64).toNat = x.toNat % 65536 := toNat_low x _ 16 rfl
theorem low64_32 (x : BitVec 64) : (x &&& 4294967295#64).toNat = x.toNat % 4294967296 := toNat_low x _ 32 rfl

/-- To clear the lowest `k` bits is to divide and multiply again. -/
theorem clear_low {w : Nat} (x m : BitVec w) (k : Nat) (h : m = BitVec.allOnes w <<< k) : (x &&& m).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have shifted : x &&& m = (x >>> k) <<< k := by
    subst h
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_allOnes, BitVec.getElem_ushiftRight]
    by_cases below : i < k
    · simp [below]
    · simp [below, show k + (i - k) = i by omega, BitVec.getLsbD_eq_getElem hi]
  have := x.isLt
  rw [shifted, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) this

theorem high32_1 (x : BitVec 32) : (x &&& 4294967294#32).toNat = x.toNat / 2 * 2 := clear_low x _ 1 rfl
theorem high32_2 (x : BitVec 32) : (x &&& 4294967292#32).toNat = x.toNat / 4 * 4 := clear_low x _ 2 rfl
theorem high32_3 (x : BitVec 32) : (x &&& 4294967288#32).toNat = x.toNat / 8 * 8 := clear_low x _ 3 rfl
theorem high32_4 (x : BitVec 32) : (x &&& 4294967280#32).toNat = x.toNat / 16 * 16 := clear_low x _ 4 rfl
theorem high32_5 (x : BitVec 32) : (x &&& 4294967264#32).toNat = x.toNat / 32 * 32 := clear_low x _ 5 rfl
theorem high32_6 (x : BitVec 32) : (x &&& 4294967232#32).toNat = x.toNat / 64 * 64 := clear_low x _ 6 rfl
theorem high32_7 (x : BitVec 32) : (x &&& 4294967168#32).toNat = x.toNat / 128 * 128 := clear_low x _ 7 rfl
theorem high32_8 (x : BitVec 32) : (x &&& 4294967040#32).toNat = x.toNat / 256 * 256 := clear_low x _ 8 rfl
theorem high32_16 (x : BitVec 32) : (x &&& 4294901760#32).toNat = x.toNat / 65536 * 65536 := clear_low x _ 16 rfl
theorem high64_1 (x : BitVec 64) : (x &&& 18446744073709551614#64).toNat = x.toNat / 2 * 2 := clear_low x _ 1 rfl
theorem high64_2 (x : BitVec 64) : (x &&& 18446744073709551612#64).toNat = x.toNat / 4 * 4 := clear_low x _ 2 rfl
theorem high64_3 (x : BitVec 64) : (x &&& 18446744073709551608#64).toNat = x.toNat / 8 * 8 := clear_low x _ 3 rfl
theorem high64_4 (x : BitVec 64) : (x &&& 18446744073709551600#64).toNat = x.toNat / 16 * 16 := clear_low x _ 4 rfl
theorem high64_5 (x : BitVec 64) : (x &&& 18446744073709551584#64).toNat = x.toNat / 32 * 32 := clear_low x _ 5 rfl
theorem high64_6 (x : BitVec 64) : (x &&& 18446744073709551552#64).toNat = x.toNat / 64 * 64 := clear_low x _ 6 rfl
theorem high64_7 (x : BitVec 64) : (x &&& 18446744073709551488#64).toNat = x.toNat / 128 * 128 := clear_low x _ 7 rfl
theorem high64_8 (x : BitVec 64) : (x &&& 18446744073709551360#64).toNat = x.toNat / 256 * 256 := clear_low x _ 8 rfl
theorem high64_16 (x : BitVec 64) : (x &&& 18446744073709486080#64).toNat = x.toNat / 65536 * 65536 := clear_low x _ 16 rfl

theorem is_decide (b : Bool) (p : Prop) [Decidable p] : (b = decide p) = (b = true ↔ p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
theorem slt_no {w : Nat} (x y : BitVec w) : (x.slt y = false) = (y.toInt ≤ x.toInt) := by
  rw [← Bool.not_eq_true, BitVec.slt_iff_toInt_lt, Int.not_lt]
theorem ult_no {w : Nat} (x y : BitVec w) : (x.ult y = false) = (y.toNat ≤ x.toNat) := by
  rw [← Bool.not_eq_true, BitVec.ult_iff_toNat_lt, Nat.not_lt]

open Lean Meta Elab Tactic in
/-- Adds what is known of every fixed-size number whose value the goal or a hypothesis speaks of: its range, and how its
values with and without a sign belong together. -/
elab "ranges" : tactic => withMainContext do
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
    let lemmaName? := match w with | 8 => some ``range8 | 16 => some ``range16 | 32 => some ``range32 | 64 => some ``range64 | _ => none
    let some lemmaName := lemmaName? | continue
    liftMetaTactic fun g => do
      let p := mkApp (mkConst lemmaName) a.appArg!
      let (_, g) ← (← g.assert `range (← inferType p) p).intro1P
      return [g]

/-- Turns every fixed-size number into a plain one. -/
macro "as_numbers" : tactic => `(tactic|
  simp only [↓toNat_mul_wide, ↓toInt_mul_wide, ← BitVec.toInt_inj, BitVec.slt_iff_toInt_lt, BitVec.ult_iff_toNat_lt, slt_no, ult_no, BitVec.toInt_add, BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_neg,
    BitVec.toNat_udiv, BitVec.toNat_umod, BitVec.toInt_sdiv, BitVec.toInt_srem,
    BitVec.sshiftRight_eq', BitVec.toInt_sshiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    toInt_widen, toInt_narrow, toInt_widen_zeros, BitVec.toNat_setWidth, BitVec.toInt_ofNat, BitVec.toNat_ofNat, low32_1, low32_2, low32_3, low32_4, low32_5, low32_6, low32_7, low32_8, low32_16, low64_1, low64_2, low64_3, low64_4, low64_5, low64_6, low64_7, low64_8, low64_16, low64_32,
    high32_1, high32_2, high32_3, high32_4, high32_5, high32_6, high32_7, high32_8, high32_16, high64_1, high64_2, high64_3, high64_4, high64_5, high64_6, high64_7, high64_8, high64_16,
    Nat.reduceLeDiff, Nat.reduceLT, Nat.reducePow, Nat.reduceMod, Int.reduceBmod, Int.reducePow, BitVec.reduceToInt, BitVec.reduceToNat, Nat.le_refl,
    Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff, Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, is_decide, Bool.not_eq_true, ne_eq,
    Bool.false_eq_true, Bool.true_eq_false, true_iff, false_iff, iff_true, iff_false,
    Outcome.value_bind, Outcome.throws_bind, Outcome.bind_returns, Outcome.returns_ite, Outcome.value_returns, Outcome.throws_returns,
    Outcome.bind_ifReturns, Outcome.ifReturns_ite, Outcome.value_ifReturns, Outcome.throws_ifReturns,
    true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, ite_false, ite_true] at *)

theorem if_yes {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem if_no {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬p) : (if p then a else b) = b := by simp [h]

/-- Takes away the wrapping, and the sign of C#'s division, where the hypotheses show that nothing overflows or is negative. -/
macro "fits" : tactic => `(tactic|
  try simp (disch := omega) only [fits8, fits16, fits32, fits64, Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg] at *)

/-- Turns calculations that wrap around, and division as C# has it, into calculations without a limit. Where the hypotheses
show that nothing overflows, nothing is left of the wrapping. -/
-- The signs come first: only when the size of a remainder is known can it be seen that what is calculated with it fits. A case that
-- cannot happen is closed at once, since a simplification that may use the contradiction can take it away.
macro "unwrap" : tactic => `(tactic|
  (fits <;> (try simp only [tdiv_eq, tmod_eq] at *) <;> (repeat' split) <;> (try omega) <;> (try simp (disch := omega) only [if_yes, if_no] at *) <;> fits <;>
   (try simp only [bmod8, bmod16, bmod32, bmod64, tdiv_eq, tmod_eq] at *)))

/-- Decides linear questions about fixed-size numbers, with branches. Unfold the methods first. -/
macro "numbers" : tactic => `(tactic|
  ((try as_numbers) <;> (repeat' split) <;> (try as_numbers) <;> (try omega) <;> ranges <;> (try as_numbers) <;> unwrap <;> (repeat' split) <;>
    (try omega) <;> ranges <;> (try as_numbers) <;> unwrap <;> omega))

theorem decide_yes (p : Prop) [Decidable p] (h : p) : decide p = true := decide_eq_true h
theorem decide_no (p : Prop) [Decidable p] (h : ¬p) : decide p = false := decide_eq_false h

/-- Compares two fixed-size numbers bit by bit, where the shifts are by fixed amounts. -/
macro "bits" : tactic => `(tactic|
  (ext i hi
   simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, BitVec.getElem_or, BitVec.getLsbD_or, BitVec.getElem_and, BitVec.getLsbD_and,
    BitVec.getElem_xor, BitVec.getLsbD_xor, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getElem_shiftLeft, BitVec.getLsbD_shiftLeft,
    BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.reduceToNat]
   try simp (disch := omega) only [decide_yes, decide_no, BitVec.getLsbD_of_ge, BitVec.getLsbD_eq_getElem, Nat.add_sub_cancel_left,
    Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false]))

/-! ### Rotation -/

theorem rotateLeft32 (x n : BitVec 32) : (x <<< (n &&& 31#32)) ||| (x >>> ((32#32 - n) &&& 31#32)) = x.rotateLeft n.toNat := by
  have rest : ((32#32 - n) &&& 31#32).toNat = if n.toNat % 32 = 0 then 0 else 32 - n.toNat % 32 := by
    rw [low32_5]; have := n.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', rest, low32_5, BitVec.rotateLeft_def]
  split
  · next h => simp [h, BitVec.ushiftRight_eq_zero]
  · rfl

theorem rotateRight32 (x n : BitVec 32) : (x >>> (n &&& 31#32)) ||| (x <<< ((32#32 - n) &&& 31#32)) = x.rotateRight n.toNat := by
  have rest : ((32#32 - n) &&& 31#32).toNat = if n.toNat % 32 = 0 then 0 else 32 - n.toNat % 32 := by
    rw [low32_5]; have := n.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', rest, low32_5, BitVec.rotateRight_def]
  split
  · next h => simp [h]
  · rfl

theorem rotateRight_rotateLeft {w : Nat} (x : BitVec w) (n : Nat) : (x.rotateLeft n).rotateRight n = x := by
  ext i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  have := Nat.mod_lt n (show 0 < w by omega)
  repeat' split
  all_goals congr 1
  all_goals omega

/-! ### 62-bit packed values -/

theorem low64_62 (x : BitVec 64) : (x &&& 4611686018427387903#64).toNat = x.toNat % 4611686018427387904 :=
  toNat_low x _ 62 (by decide)
theorem high64_62 (x : BitVec 64) : (x &&& 13835058055282163712#64).toNat = x.toNat / 4611686018427387904 * 4611686018427387904 :=
  clear_low x _ 62 (by decide)
theorem toInt_low64_62 (x : BitVec 64) : (x &&& 4611686018427387903#64).toInt = x.toNat % 4611686018427387904 := by
  have := low64_62 x; have := range64 (x &&& 4611686018427387903#64); omega

theorem toNat_or_high62 (a b : BitVec 64) (ha : a.toNat < 4611686018427387904) (hb : b.toNat % 4611686018427387904 = 0) :
    (a ||| b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_or]
  have hb' : b.toNat = b.toNat / 4611686018427387904 * 4611686018427387904 := by omega
  generalize b.toNat / 4611686018427387904 = q at hb'
  rw [hb']
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi : i < 62
  · have hpow : (4611686018427387904 : Nat) = 2 ^ i * 2 ^ (62 - i) := by
      rw [← Nat.pow_add, show i + (62 - i) = 62 by omega]
    have hdiv : (q * 4611686018427387904) / 2 ^ i = q * 2 ^ (62 - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm q (2 ^ i), Nat.mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos i)]
    have hsum : (a.toNat + q * 4611686018427387904) / 2 ^ i = a.toNat / 2 ^ i + q * 2 ^ (62 - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm q (2 ^ i), Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have heven : q * 2 ^ (62 - i) = 2 * (q * 2 ^ (61 - i)) := by
      rw [show 62 - i = (61 - i) + 1 by omega, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    rw [hdiv, hsum, heven]
    have hm1 : 2 * (q * 2 ^ (61 - i)) % 2 = 0 := by omega
    have hm2 : (a.toNat / 2 ^ i + 2 * (q * 2 ^ (61 - i))) % 2 = a.toNat / 2 ^ i % 2 := by omega
    rw [hm1, hm2]; simp
  · have hge : 4611686018427387904 ≤ 2 ^ i := by
      rw [show (4611686018427387904 : Nat) = 2 ^ 62 by decide]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have ha0 : a.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hge)
    have hpow : 2 ^ i = 4611686018427387904 * 2 ^ (i - 62) := by
      rw [show (4611686018427387904 : Nat) = 2 ^ 62 by decide, ← Nat.pow_add, show 62 + (i - 62) = i by omega]
    have hsum : (a.toNat + q * 4611686018427387904) / 2 ^ i = (q * 4611686018427387904) / 2 ^ i := by
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 4611686018427387904), Nat.div_eq_of_lt ha, Nat.zero_add,
        Nat.mul_div_cancel _ (by decide : 0 < 4611686018427387904)]
    rw [ha0, hsum]; simp

theorem toNat_or_and_high62 (a b : BitVec 64) (ha : a.toNat < 4611686018427387904) :
    (a ||| (b &&& 13835058055282163712#64)).toNat = a.toNat + b.toNat / 4611686018427387904 * 4611686018427387904 := by
  rw [toNat_or_high62 a _ ha (by rw [high64_62]; omega), high64_62]

theorem toNat_or_shl62 (a b : BitVec 64) (ha : a.toNat < 4611686018427387904) :
    (a ||| (b <<< 62)).toNat = a.toNat + (b.toNat % 4) * 4611686018427387904 := by
  have hb : (b <<< 62).toNat = (b.toNat % 4) * 4611686018427387904 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  rw [toNat_or_high62 a _ ha (by rw [hb]; omega), hb]

theorem xor_shl2_eq_zero (a b : BitVec 64) :
    (((a ^^^ b) <<< 2#32) = 0#64) = (a.toNat % 4611686018427387904 = b.toNat % 4611686018427387904) := by
  have h1 : (((a ^^^ b) <<< 2#32) = 0#64) ↔ ((a ^^^ b).toNat * 4) % 18446744073709551616 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (2#32).toNat = 2 by rfl, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have h2 : ((a ^^^ b).toNat * 4) % 18446744073709551616 = 0 ↔ (a ^^^ b).toNat % 4611686018427387904 = 0 := by omega
  have h3 : (a ^^^ b).toNat % 4611686018427387904 = 0 ↔ (a ^^^ b) &&& 4611686018427387903#64 = 0#64 := by
    rw [← BitVec.toNat_inj, low64_62]; simp
  have h4 : (a ^^^ b) &&& 4611686018427387903#64 = 0#64 ↔ (a &&& 4611686018427387903#64) = (b &&& 4611686018427387903#64) := by
    have hd : ∀ c : BitVec 64, (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
      intro c; ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_xor]
      cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
    rw [hd 4611686018427387903#64, BitVec.xor_eq_zero_iff]
  rw [propext (h1.trans (h2.trans (h3.trans h4))), ← BitVec.toNat_inj, low64_62, low64_62]

theorem kind_mask_nat (v : BitVec 32) (hv : v.toNat < 4) :
    (v &&& ~~~(v >>> 1)).toNat = if v.toNat = 3 then 2 else v.toNat := by
  have h : v = 0#32 ∨ v = 1#32 ∨ v = 2#32 ∨ v = 3#32 := by
    rcases (show v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 by omega) with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem kind_mask_toInt (v : BitVec 32) (hv : v.toNat < 4) :
    (v &&& ~~~(v >>> 1)).toInt = if v.toNat = 3 then 2 else v.toNat := by
  have hk := kind_mask_nat v hv
  have := range32 (v &&& ~~~(v >>> 1))
  split <;> simp_all <;> omega

theorem shr62_setWidth32_toNat (x : BitVec 64) :
    ((x >>> 62#32).setWidth 32).toNat = x.toNat / 4611686018427387904 := by
  have := x.isLt
  rw [BitVec.toNat_setWidth, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, show (62#32).toNat = 62 by rfl, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow]; omega

theorem shr62_setWidth32_toInt (x : BitVec 64) :
    ((x >>> 62#32).setWidth 32).toInt = x.toNat / 4611686018427387904 := by
  have h := shr62_setWidth32_toNat x; have := x.isLt; have := range32 ((x >>> 62#32).setWidth 32); omega

theorem toInt_eq_toNat_64 (x : BitVec 64) (h : x.toNat < 9223372036854775808) : x.toInt = x.toNat := by
  have := range64 x; omega
theorem toInt_eq_toNat_32 (x : BitVec 32) (h : x.toNat < 2147483648) : x.toInt = x.toNat := by
  have := range32 x; omega
theorem toInt_eq_toNat_nonneg_64 (x : BitVec 64) (h : 0 ≤ x.toInt) : x.toInt = x.toNat := by
  have := range64 x; omega
theorem toInt_eq_toNat_nonneg_32 (x : BitVec 32) (h : 0 ≤ x.toInt) : x.toInt = x.toNat := by
  have := range32 x; omega

theorem bounds8 (x : BitVec 8) : x.toNat < 256 ∧ -128 ≤ x.toInt ∧ x.toInt < 128 := by
  have := range8 x; omega
theorem bounds16 (x : BitVec 16) : x.toNat < 65536 ∧ -32768 ≤ x.toInt ∧ x.toInt < 32768 := by
  have := range16 x; omega
theorem bounds32 (x : BitVec 32) : x.toNat < 4294967296 ∧ -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have := range32 x; omega
theorem bounds64 (x : BitVec 64) : x.toNat < 18446744073709551616 ∧ -9223372036854775808 ≤ x.toInt ∧ x.toInt < 9223372036854775808 := by
  have := range64 x; omega

/-! ### Sorting -/

theorem insertByKey_pairwise {κ α : Type} (le : κ → κ → Bool) (total : ∀ a b, le a b || le b a) (trans : ∀ a b c, le a b → le b c → le a c) (x : κ × α) (l : List (κ × α))
    (h : l.Pairwise fun p q => le p.1 q.1) : (insertByKey le x l).Pairwise fun p q => le p.1 q.1 := by
  induction l with
  | nil => simp [insertByKey]
  | cons y rest ih =>
    rw [List.pairwise_cons] at h
    unfold insertByKey
    split
    · next hxy =>
      refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 h⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact trans _ _ _ hxy (h.1 z hz)
    · next hxy =>
      refine List.pairwise_cons.2 ⟨?_, ih h.2⟩
      intro z hz
      rcases List.mem_cons.1 ((insertByKey_perm le x rest).mem_iff.1 hz) with rfl | hz
      · simpa [hxy] using total z.1 y.1
      · exact h.1 z hz

/-- What is sorted by itself is in order. -/
theorem sortBy_self_pairwise {α : Type} (le : α → α → Bool) (total : ∀ a b, le a b || le b a) (trans : ∀ a b c, le a b → le b c → le a c) (a : Array α) :
    (sortBy le a a).toList.Pairwise fun x y => le x y := by
  have order : ∀ l : List (α × α), (l.foldr (insertByKey le) []).Pairwise fun p q => le p.1 q.1 := by
    intro l
    induction l with
    | nil => exact .nil
    | cons x rest ih => exact insertByKey_pairwise le total trans x _ ih
  have same : ∀ p ∈ (a.toList.zip a.toList).foldr (insertByKey le) [], p.1 = p.2 := by
    intro p hp
    have := (foldr_insertByKey_perm le _).mem_iff.1 hp
    rw [List.zip_eq_zipWith, List.zipWith_self] at this
    simp at this
    obtain ⟨y, _, rfl⟩ := this
    rfl
  simp only [sortBy, ↓reduceIte, List.pairwise_map]
  refine (order _).imp_of_mem ?_
  intro p q hp hq h
  rw [← same p hp, ← same q hq]; exact h

theorem sle_total {w : Nat} (a b : BitVec w) : a.sle b || b.sle a := by simp [BitVec.sle]; omega
theorem sle_trans {w : Nat} (a b c : BitVec w) (h : a.sle b) (g : b.sle c) : a.sle c := by simp [BitVec.sle] at *; omega
theorem ule_total {w : Nat} (a b : BitVec w) : a.ule b || b.ule a := by simp [BitVec.ule]; omega
theorem ule_trans {w : Nat} (a b c : BitVec w) (h : a.ule b) (g : b.ule c) : a.ule c := by simp [BitVec.ule] at *; omega

/-- In a sorted array no number stands before a smaller one. -/
theorem sortBy_sle_le {w : Nat} (a : Array (BitVec w)) (i j : Nat) (hj : j < (sortBy BitVec.sle a a).size) (h : i ≤ j) :
    ((sortBy BitVec.sle a a)[i]'(Nat.lt_of_le_of_lt h hj)).toInt ≤ (sortBy BitVec.sle a a)[j].toInt := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have := List.pairwise_iff_getElem.1 (sortBy_self_pairwise BitVec.sle sle_total sle_trans a) i j (Nat.lt_trans h (by simpa using hj)) (by simpa using hj) h
    simpa [BitVec.sle] using this
  · exact Int.le_refl _

theorem sortBy_ule_le {w : Nat} (a : Array (BitVec w)) (i j : Nat) (hj : j < (sortBy BitVec.ule a a).size) (h : i ≤ j) :
    ((sortBy BitVec.ule a a)[i]'(Nat.lt_of_le_of_lt h hj)).toNat ≤ (sortBy BitVec.ule a a)[j].toNat := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · have := List.pairwise_iff_getElem.1 (sortBy_self_pairwise BitVec.ule ule_total ule_trans a) i j (Nat.lt_trans h (by simpa using hj)) (by simpa using hj) h
    simpa [BitVec.ule] using this
  · exact Nat.le_refl _

/-- The first number of a sorted array is the smallest one of all. -/
theorem sortBy_sle_first {w : Nat} (a : Array (BitVec w)) (h : 0 < (sortBy BitVec.sle a a).size) (x : BitVec w) (hx : x ∈ a) : (sortBy BitVec.sle a a)[0].toInt ≤ x.toInt := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ((mem_sortBy BitVec.sle a a x).2 hx)
  exact sortBy_sle_le a 0 j hj (Nat.zero_le _)

/-- And the last one is the largest. -/
theorem sortBy_sle_last {w : Nat} (a : Array (BitVec w)) (h : (sortBy BitVec.sle a a).size - 1 < (sortBy BitVec.sle a a).size) (x : BitVec w) (hx : x ∈ a) :
    x.toInt ≤ (sortBy BitVec.sle a a)[(sortBy BitVec.sle a a).size - 1].toInt := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ((mem_sortBy BitVec.sle a a x).2 hx)
  exact sortBy_sle_le a j _ h (by omega)

theorem scaled_total (a b : Int) (s t : Nat) : (!decide (b * 10 ^ s < a * 10 ^ t) || !decide (a * 10 ^ t < b * 10 ^ s)) := by
  simp; omega

theorem scaled_trans (a b c : Int) (s t u : Nat) (h : a * 10 ^ t ≤ b * 10 ^ s) (g : b * 10 ^ u ≤ c * 10 ^ t) : a * 10 ^ u ≤ c * 10 ^ s := by
  have pos : ∀ n : Nat, (0 : Int) < 10 ^ n := fun n => Int.pow_pos (by decide)
  refine Int.le_of_mul_le_mul_right ?_ (pos t)
  have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (pos u))
  have g' := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt (pos s))
  rw [Int.mul_right_comm a, Int.mul_right_comm c]
  refine Int.le_trans h' (Int.le_trans (Int.le_of_eq ?_) g')
  exact Int.mul_right_comm ..

theorem Decimal.le_total (a b : Decimal) : Decimal.le a b || Decimal.le b a := scaled_total ..
theorem Decimal.le_trans (a b c : Decimal) (h : Decimal.le a b) (g : Decimal.le b c) : Decimal.le a c := by
  simp only [Decimal.le, Decimal.lt, Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt] at *
  exact scaled_trans _ _ _ _ _ _ h g

/-! ### Texts without regard to case -/

namespace Unicode
theorem length_upper : ∀ a : List (BitVec 16), (upper a).length = a.length
  | [] => rfl
  | [_] => rfl
  | c :: d :: rest => by
    unfold upper
    split
    · simp [length_upper rest]
    · simp [length_upper (d :: rest)]

@[simp] theorem sameIgnoringCase_self (a : Array (BitVec 16)) : sameIgnoringCase a a = true := by simp [sameIgnoringCase]

theorem sameIgnoringCase_iff (a b : Array (BitVec 16)) : sameIgnoringCase a b = true ↔ upper a.toList = upper b.toList := by simp [sameIgnoringCase]

/-- What is equal is equal without regard to case. -/
theorem sameIgnoringCase_of_eq {a b : Array (BitVec 16)} (h : a = b) : sameIgnoringCase a b = true := h ▸ sameIgnoringCase_self a

theorem sameIgnoringCase_comm (a b : Array (BitVec 16)) : sameIgnoringCase a b = sameIgnoringCase b a := by
  rw [Bool.eq_iff_iff, sameIgnoringCase_iff, sameIgnoringCase_iff]; exact eq_comm

theorem sameIgnoringCase_trans {a b c : Array (BitVec 16)} (h : sameIgnoringCase a b = true) (g : sameIgnoringCase b c = true) : sameIgnoringCase a c = true := by
  rw [sameIgnoringCase_iff] at *; exact h.trans g

/-- Two texts of different length are never equal. -/
theorem size_eq_of_sameIgnoringCase {a b : Array (BitVec 16)} (h : sameIgnoringCase a b = true) : a.size = b.size := by
  have := congrArg List.length ((sameIgnoringCase_iff a b).1 h)
  simpa [length_upper] using this

/-- Questions about the size of a character, as questions about its number. -/
local macro "by_number" : tactic => `(tactic| (simp only [isHigh, isLow, BitVec.ult, BitVec.ule, Bool.and_eq_true, Bool.and_eq_false_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true,
  ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub] at * <;> omega))

theorem upperUnit_ascii (c : BitVec 16) : (upperUnit c).ult 0x80#16 = c.ult 0x80#16 := by
  unfold upperUnit
  split
  · next h => rw [h]; split <;> by_number
  · next h =>
    split
    · rfl
    · next g => simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at g h; rw [h, g.1.1.2]

/-- For a text in ASCII it is the upper case of each character. -/
theorem upper_ascii : ∀ a : List (BitVec 16), (∀ c ∈ a, c.ult 0x80#16 = true) → upper a = a.map upperUnit
  | [], _ => rfl
  | [_], _ => rfl
  | c :: d :: rest, h => by
    have hc : isHigh c = false := by have := h c (by simp); clear h; by_number
    have := upper_ascii (d :: rest) fun x hx => h x (by simp [hx])
    unfold upper
    simp [hc, this]

/-- A text that is equal to one in ASCII is in ASCII too. -/
theorem ascii_of_upper_eq : ∀ a b : List (BitVec 16), (∀ c ∈ b, c.ult 0x80#16 = true) → upper a = upper b → ∀ c ∈ a, c.ult 0x80#16 = true
  | [], _, _, _ => by simp
  | [c], b, hb, h => by
    rw [upper_ascii b hb] at h
    have : upperUnit c ∈ b.map upperUnit := by rw [← h]; simp [upper]
    obtain ⟨d, hd, e⟩ := List.mem_map.1 this
    intro x hx
    rw [List.mem_singleton.1 hx, ← upperUnit_ascii, ← e, upperUnit_ascii]
    exact hb d hd
  | c :: d :: rest, b, hb, h => by
    rw [upper_ascii b hb] at h
    have all : ∀ x ∈ upper (c :: d :: rest), x.ult 0x80#16 = true := by
      intro x hx
      rw [h] at hx
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      rw [← e, upperUnit_ascii]; exact hb y hy
    unfold upper at h all
    split at h
    · next pair =>
      have first := all (upperPair c d).1 (by simp [pair])
      have : isHigh (upperPair c d).1 = true := by
        unfold upperPair
        split
        · next g => exact (Bool.and_eq_true _ _ ▸ g).1
        · exact (Bool.and_eq_true _ _ ▸ pair).1
      exfalso; revert first this; generalize (upperPair c d).1 = x; clear all h pair; intro first this; by_number
    · next pair =>
      match b, hb, h with
      | [], _, h => simp at h
      | y :: b', hb, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        have tail := ascii_of_upper_eq (d :: rest) b' (fun x hx => hb x (by simp [hx])) (by rw [h.2, upper_ascii b' fun x hx => hb x (by simp [hx])])
        intro x hx
        rcases List.mem_cons.1 hx with e | hx
        · rw [e, ← upperUnit_ascii, h.1, upperUnit_ascii]; exact hb y (by simp)
        · exact tail x hx

/-- Beside a text in ASCII each character is compared by itself. -/
theorem sameIgnoringCase_ascii (a b : Array (BitVec 16)) (hb : ∀ c ∈ b.toList, c.ult 0x80#16 = true) :
    sameIgnoringCase a b = true ↔ a.toList.map upperUnit = b.toList.map upperUnit := by
  rw [sameIgnoringCase_iff]
  constructor
  · intro h; rw [← upper_ascii _ hb, ← upper_ascii _ (ascii_of_upper_eq _ _ hb h), h]
  · intro h
    have ha : ∀ c ∈ a.toList, c.ult 0x80#16 = true := by
      intro c hc
      have : upperUnit c ∈ b.toList.map upperUnit := by rw [← h]; exact List.mem_map_of_mem hc
      obtain ⟨d, hd, e⟩ := List.mem_map.1 this
      rw [← upperUnit_ascii, ← e, upperUnit_ascii]; exact hb d hd
    rw [upper_ascii _ hb, upper_ascii _ ha, h]

/-- The same, character by character. -/
theorem sameIgnoringCase_ascii_getD (a b : Array (BitVec 16)) (hb : ∀ c ∈ b.toList, c.ult 0x80#16 = true) :
    sameIgnoringCase a b = true ↔ a.size = b.size ∧ ∀ i, i < b.size → upperUnit (a.getD i 0#16) = upperUnit (b.getD i 0#16) := by
  rw [sameIgnoringCase_ascii a b hb]
  constructor
  · intro h
    have size : a.size = b.size := by simpa using congrArg List.length h
    refine ⟨size, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simpa [Array.getD_eq_getD_getElem?, hi, size ▸ hi] using this
  · rintro ⟨size, h⟩
    apply List.ext_getElem (by simpa using size)
    intro i h1 h2
    have := h i (by simpa using h2)
    simpa [Array.getD_eq_getD_getElem?, (by simpa using h1 : i < a.size), (by simpa using h2 : i < b.size)] using this

/-- Which characters have a given one of ASCII as their upper case: that one and, for a letter, the small one. -/
theorem upperUnit_eq (c k : BitVec 16) (hk : k.ult 0x80#16 = true) : upperUnit c = k ↔ (c = k ∧ ((0x61#16).ule k && k.ule 0x7a#16) = false) ∨ (c = k + 0x20#16 ∧ ((0x41#16).ule k && k.ule 0x5a#16) = true) := by
  by_cases hc : c.ult 0x80#16 = true
  · unfold upperUnit; simp only [hc, ↓reduceIte]; split <;> by_number
  · have : (upperUnit c).ult 0x80#16 = false := by rw [upperUnit_ascii]; simpa using hc
    constructor
    · intro h; rw [h] at this; simp [this] at hk
    · rintro (h | h) <;> (exfalso; apply hc; clear this hc; by_number)

theorem order_eq : ∀ a b : List (BitVec 16), order a b = some .eq ↔ a = b
  | [], [] => by simp [order]
  | [], _ :: _ => by simp [order]
  | _ :: _, [] => by simp [order]
  | x :: a, y :: b => by
    unfold order
    split
    · next h => simp [h, order_eq a b]
    · next h => split <;> simp [h]; split <;> simp

/-- Null comes before every text, and every text after null. -/
theorem belowZero_slt (number : BitVec 32) : (belowZero number).slt 0#32 = true := by unfold belowZero; split <;> simp_all
theorem aboveZero_slt (number : BitVec 32) : (0#32).slt (aboveZero number) = true := by unfold aboveZero; split <;> simp_all
theorem compareNull_slt (way : Way) (text : Array (BitVec 16)) : (compareNull way text).slt 0#32 = true := belowZero_slt _
theorem compareWithNull_slt (way : Way) (text : Array (BitVec 16)) : (0#32).slt (compareWithNull way text) = true := aboveZero_slt _
theorem belowZero_ne (number : BitVec 32) : belowZero number ≠ 0#32 := by intro h; have := belowZero_slt number; rw [h] at this; exact absurd this (by decide)
theorem aboveZero_ne (number : BitVec 32) : aboveZero number ≠ 0#32 := by intro h; have := aboveZero_slt number; rw [h] at this; exact absurd this (by decide)

/-- `string.Compare` gives 0 for equal texts only. -/
theorem compareIgnoringCase_eq_zero (way : Way) (a b : Array (BitVec 16)) : compareIgnoringCase way a b = 0#32 ↔ sameIgnoringCase a b = true := by
  rw [sameIgnoringCase_iff, ← order_eq]
  unfold compareIgnoringCase
  split
  · next h => simp [h]
  · next h => rw [h]; simp [belowZero_ne]
  · next h => rw [h]; simp [aboveZero_ne]
  · next h => rw [h]; split <;> simp [belowZero_ne, aboveZero_ne]

/-- Whether the first of two texts comes before the second, without regard to case. -/
def before (a b : Array (BitVec 16)) : Bool :=
  match order (upper a.toList) (upper b.toList) with
  | some o => o == .lt
  | none => isFirst (.of a) (.of b)

/-- On which side of zero the number is, whichever way it was asked for. -/
theorem signs (way : Way) (a b : Array (BitVec 16)) :
    (compareIgnoringCase way a b).slt 0#32 = before a b ∧ (0#32).slt (compareIgnoringCase way a b) = (!before a b && !sameIgnoringCase a b) := by
  have below (n : BitVec 32) : (0#32).slt (belowZero n) = false := by
    have := belowZero_slt n; simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
  have above (n : BitVec 32) : (aboveZero n).slt 0#32 = false := by
    have := aboveZero_slt n; simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
  have same : sameIgnoringCase a b = true ↔ order (upper a.toList) (upper b.toList) = some .eq := by rw [sameIgnoringCase_iff, order_eq]
  have other (h : order (upper a.toList) (upper b.toList) ≠ some .eq) : sameIgnoringCase a b = false := by rw [← Bool.not_eq_true, same]; exact h
  unfold compareIgnoringCase before
  split
  · next h => rw [h, same.mpr h]; exact ⟨rfl, rfl⟩
  · next h => rw [h, other (by simp [h])]; exact ⟨belowZero_slt _, below _⟩
  · next h => rw [h, other (by simp [h])]; exact ⟨above _, aboveZero_slt _⟩
  · next h =>
    rw [h, other (by simp [h])]
    split
    · next f => simp [f, belowZero_slt, below]
    · next f => simp [f, aboveZero_slt, above]

/-- All ways to ask agree on which text comes first. -/
theorem same_sign (way other : Way) (a b : Array (BitVec 16)) :
    (compareIgnoringCase way a b).slt 0#32 = (compareIgnoringCase other a b).slt 0#32 ∧ (0#32).slt (compareIgnoringCase way a b) = (0#32).slt (compareIgnoringCase other a b) := by
  rw [(signs way a b).1, (signs way a b).2, (signs other a b).1, (signs other a b).2]; exact ⟨rfl, rfl⟩

/-- Whether a character is a given one of ASCII, in either case. -/
def isLetter (c k : BitVec 16) : Bool := c == k || (((0x41#16).ule (k &&& 0xffdf#16) && (k &&& 0xffdf#16).ule 0x5a#16) && c == k ^^^ 0x20#16)

/-- Whether these characters of ASCII stand from a place on, each in either case. -/
def letters (a : Array (BitVec 16)) : BitVec 32 → List (BitVec 16) → Bool
  | _, [] => true
  | s, k :: ks => isLetter (a.getD s.toNat 0#16) k && letters a (s + 1#32) ks

theorem other_case (k : BitVec 16) (hk : k.ult 0x80#16 = true) :
    ((0x41#16).ule (k &&& 0xffdf#16) && (k &&& 0xffdf#16).ule 0x5a#16) = (((0x41#16).ule k && k.ule 0x5a#16) || ((0x61#16).ule k && k.ule 0x7a#16)) ∧
      (((0x41#16).ule k && k.ule 0x5a#16) = true → k ^^^ 0x20#16 = k + 0x20#16) ∧ (((0x61#16).ule k && k.ule 0x7a#16) = true → k ^^^ 0x20#16 = k - 0x20#16) := by
  have small : k.toNat < 128 := by simpa [BitVec.ult] using hk
  have : k = BitVec.ofNat 16 k.toNat := by simp
  rw [this]; generalize k.toNat = n at small; clear this hk
  revert n; decide

theorem isLetter_iff (c k : BitVec 16) (hk : k.ult 0x80#16 = true) : isLetter c k = true ↔ upperUnit c = upperUnit k := by
  have h := upperUnit_eq c (upperUnit k) (by rw [upperUnit_ascii]; exact hk)
  obtain ⟨f, up, down⟩ := other_case k hk
  rw [h]; unfold isLetter; rw [f]; clear h f
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  unfold upperUnit; simp only [hk, ↓reduceIte]
  have small : k.toNat < 128 := by simpa [BitVec.ult] using hk
  split
  · next l => rw [down (by simpa using l)]; clear up down
              simp only [Bool.and_eq_true, Bool.and_eq_false_iff, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at *; omega
  · next l => by_cases u : ((0x41#16).ule k && k.ule 0x5a#16) = true
              · rw [up u]; clear up down
                simp only [Bool.and_eq_true, Bool.and_eq_false_iff, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega
              · clear up down
                simp only [Bool.and_eq_true, Bool.and_eq_false_iff, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega

theorem letters_iff (a : Array (BitVec 16)) : ∀ (ks : List (BitVec 16)) (s : BitVec 32), ks.all (·.ult 0x80#16) = true → s.toNat + ks.length < 4294967296 →
    (letters a s ks = true ↔ ∀ i, i < ks.length → upperUnit (a.getD (s.toNat + i) 0#16) = upperUnit (ks.getD i 0#16))
  | [], _, _, _ => by simp [letters]
  | k :: ks, s, h, small => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.length_cons] at small
    have next : (s + 1#32).toNat = s.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
    rw [letters, Bool.and_eq_true, isLetter_iff _ _ h.1, letters_iff a ks (s + 1#32) h.2 (by omega), next]
    constructor
    · rintro ⟨first, rest⟩ i hi
      cases i with
      | zero => simpa using first
      | succ i => have := rest i (by simpa using hi); rw [Nat.add_assoc, Nat.add_comm 1] at this; simpa using this
    · intro all
      refine ⟨by simpa using all 0 (by simp), fun i hi => ?_⟩
      have := all (i + 1) (by simpa using hi)
      rw [Nat.add_assoc, Nat.add_comm 1]; simpa using this

/-- A text beside one that stands in the code, when that one is in ASCII. -/
theorem sameIgnoringCase_known (a : Array (BitVec 16)) (ks : List (BitVec 16)) (small : a.size < 2147483648) (ascii : ks.all (·.ult 0x80#16) = true) (few : ks.length < 2147483648) :
    sameIgnoringCase a ks.toArray = (BitVec.ofNat 32 a.size == BitVec.ofNat 32 ks.length && letters a 0#32 ks) := by
  rw [Bool.eq_iff_iff, sameIgnoringCase_ascii_getD _ _ (by simpa using ascii), Bool.and_eq_true, letters_iff a ks _ ascii (by simpa using Nat.lt_trans few (by decide)), beq_iff_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

theorem sameIgnoringCase_known' (a : Array (BitVec 16)) (ks : List (BitVec 16)) (small : a.size < 2147483648) (ascii : ks.all (·.ult 0x80#16) = true) (few : ks.length < 2147483648) :
    sameIgnoringCase ks.toArray a = (BitVec.ofNat 32 a.size == BitVec.ofNat 32 ks.length && letters a 0#32 ks) := by
  rw [sameIgnoringCase_comm, sameIgnoringCase_known a ks small ascii few]

/-- The same for a part of a text. -/
theorem sameIgnoringCase_part (a : Array (BitVec 16)) (s : BitVec 32) (n : Nat) (ks : List (BitVec 16)) (small : a.size < 2147483648) (ascii : ks.all (·.ult 0x80#16) = true) (size : Nat.beq n ks.length = true)
    (few : Nat.ble n 2147483647 = true) (some : Nat.ble 1 n = true) :
    sameIgnoringCase (copy a s.toNat (Array.replicate n 0#16) 0 n) ks.toArray
      = (s.ule (BitVec.ofNat 32 a.size) && (BitVec.ofNat 32 n).ule (BitVec.ofNat 32 a.size - s) && letters a s ks) := by
  have size := Nat.eq_of_beq_eq_true size
  have few := Nat.le_of_ble_eq_true few
  have some := Nat.le_of_ble_eq_true some
  have room := s.isLt
  have is : (s.ule (BitVec.ofNat 32 a.size) && (BitVec.ofNat 32 n).ule (BitVec.ofNat 32 a.size - s)) = decide (s.toNat + n ≤ a.size) := by
    have : a.size % 4294967296 = a.size := Nat.mod_eq_of_lt (by omega)
    have : n % 4294967296 = n := Nat.mod_eq_of_lt (by omega)
    rw [Bool.eq_iff_iff]; simp only [BitVec.ule, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, *]; omega
  rw [is, copy_all _ _ _ _ (by simp), Bool.eq_iff_iff, sameIgnoringCase_ascii_getD _ _ (by simpa using ascii), Bool.and_eq_true, decide_eq_true_eq]
  by_cases fits : s.toNat + n ≤ a.size
  · rw [letters_iff a ks s ascii (by omega)]
    have long : (a.extract s.toNat (s.toNat + n)).size = ks.length := by simp; omega
    simp only [long, List.size_toArray, true_and, fits]
    constructor <;> (intro h i hi; have := h i hi; rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract] at *; simpa [show i < n by omega, Nat.min_eq_left fits, Array.getD_eq_getD_getElem?] using this)
  · simp only [fits, false_and, iff_false, not_and]
    intro h; simp at h; omega

/-- And for its beginning. -/
theorem sameIgnoringCase_start (a : Array (BitVec 16)) (n : Nat) (ks : List (BitVec 16)) (small : a.size < 2147483648) (ascii : ks.all (·.ult 0x80#16) = true) (size : Nat.beq n ks.length = true)
    (few : Nat.ble n 2147483647 = true) (some : Nat.ble 1 n = true) :
    sameIgnoringCase (copy a 0 (Array.replicate n 0#16) 0 n) ks.toArray = ((BitVec.ofNat 32 n).ule (BitVec.ofNat 32 a.size) && letters a 0#32 ks) := by
  have := sameIgnoringCase_part a 0#32 n ks small ascii size few some
  simpa [BitVec.ule] using this

/-- A text that may be longer than .NET has any. -/
theorem sameIgnoringCase_any (a : Array (BitVec 16)) (ks : List (BitVec 16)) (ascii : ks.all (·.ult 0x80#16) = true) (few : Nat.ble ks.length 2147483647 = true) :
    sameIgnoringCase a ks.toArray = (decide (a.size = ks.length) && letters a 0#32 ks) := by
  have few := Nat.le_of_ble_eq_true few
  by_cases small : a.size < 2147483648
  · rw [sameIgnoringCase_known a ks small ascii (by omega)]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have other : a.size ≠ ks.length := by omega
    rw [decide_eq_false other, Bool.false_and, Bool.eq_false_iff]
    intro h; exact other (by simpa using size_eq_of_sameIgnoringCase h)

theorem sameIgnoringCase_any' (a : Array (BitVec 16)) (ks : List (BitVec 16)) (ascii : ks.all (·.ult 0x80#16) = true) (few : Nat.ble ks.length 2147483647 = true) :
    sameIgnoringCase ks.toArray a = (decide (a.size = ks.length) && letters a 0#32 ks) := by rw [sameIgnoringCase_comm, sameIgnoringCase_any a ks ascii few]
end Unicode

/-- When two texts of the code differ, it is known on which side of zero the number is. -/
theorem Unicode.compareIgnoringCase_slt (way : Way) (a b : Array (BitVec 16)) (h : Unicode.order (Unicode.upper a.toList) (Unicode.upper b.toList) = some .lt) : (Unicode.compareIgnoringCase way a b).slt 0#32 = true := by
  unfold Unicode.compareIgnoringCase; rw [h]; exact Unicode.belowZero_slt _
theorem Unicode.compareIgnoringCase_sgt (way : Way) (a b : Array (BitVec 16)) (h : Unicode.order (Unicode.upper a.toList) (Unicode.upper b.toList) = some .gt) : (0#32).slt (Unicode.compareIgnoringCase way a b) = true := by
  unfold Unicode.compareIgnoringCase; rw [h]; exact Unicode.aboveZero_slt _

namespace Ordinal
theorem order_eq : ∀ a b : List (BitVec 16), order a b = .eq ↔ a = b
  | [], [] => by simp [order]
  | [], _ :: _ => by simp [order]
  | _ :: _, [] => by simp [order]
  | x :: a, y :: b => by
    unfold order
    split
    · next h => simp [h, order_eq a b]
    · next h => simp only [List.cons.injEq, h, false_and, iff_false]; split <;> simp

theorem order_swap : ∀ a b : List (BitVec 16), order b a = (order a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    unfold order
    by_cases h : x = y
    · subst h; simp [order_swap a b]
    · have h' : ¬ y = x := fun e => h e.symm
      simp only [h, h', ↓reduceIte]
      have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      simp only [BitVec.ult, decide_eq_true_eq]
      split <;> split <;> first | rfl | omega

/-- What stands before a second text, which stands before a third one, stands before that, too. -/
theorem order_trans : ∀ a b c : List (BitVec 16), order a b = .lt → order b c = .lt → order a c = .lt
  | [], [], _ => by simp [order]
  | [], _ :: _, [] => by simp [order]
  | [], _ :: _, _ :: _ => by simp [order]
  | _ :: _, [], _ => by simp [order]
  | _ :: _, _ :: _, [] => by simp [order]
  | x :: a, y :: b, z :: c => by
    unfold order
    intro h g
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp only [↓reduceIte] at *; exact order_trans a b c h g
      · simpa [hxz] using g
    · by_cases hyz : y = z
      · subst hyz; simpa [hxy] using h
      · simp only [hxy, hyz, ↓reduceIte, ite_eq_left_iff, reduceCtorEq, imp_false, BitVec.ult, decide_eq_true_eq, Nat.not_lt] at h g
        have differs : ¬ x = z := by rintro rfl; omega
        have less : x.toNat < z.toNat := by omega
        simp [differs, BitVec.ult, less]

theorem signed_eq_zero (o : Ordering) (n : BitVec 32) : signed o n = 0#32 ↔ o = .eq := by cases o <;> simp [signed, Unicode.belowZero_ne, Unicode.aboveZero_ne]
theorem signed_slt (o : Ordering) (n : BitVec 32) : (signed o n).slt 0#32 = (o == .lt) := by
  cases o <;> simp only [signed]
  · exact Unicode.belowZero_slt n
  · decide
  · have := Unicode.aboveZero_slt n
    rw [show (Ordering.gt == .lt) = false from rfl]
    simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
theorem signed_sgt (o : Ordering) (n : BitVec 32) : (0#32).slt (signed o n) = (o == .gt) := by
  cases o <;> simp only [signed]
  · have := Unicode.belowZero_slt n
    rw [show (Ordering.lt == .gt) = false from rfl]
    simp only [BitVec.slt, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
  · decide
  · exact Unicode.aboveZero_slt n

/-- The number is 0 for equal texts, and for no others. -/
theorem compare_eq_zero (way : Way) (a b : Array (BitVec 16)) : compare way a b = 0#32 ↔ a = b := by unfold compare; rw [signed_eq_zero, order_eq, Array.toList_inj]

/-- On which side of zero it is says which text comes first. -/
theorem compare_slt (way : Way) (a b : Array (BitVec 16)) : (compare way a b).slt 0#32 = (order a.toList b.toList == .lt) := signed_slt _ _
theorem compare_sgt (way : Way) (a b : Array (BitVec 16)) : (0#32).slt (compare way a b) = (order a.toList b.toList == .gt) := signed_sgt _ _
theorem compareNull_slt (way : Way) (text : Array (BitVec 16)) : (compareNull way text).slt 0#32 = true := Unicode.belowZero_slt _
theorem compareWithNull_slt (way : Way) (text : Array (BitVec 16)) : (0#32).slt (compareWithNull way text) = true := Unicode.aboveZero_slt _

/-- Two texts are equal when both are null, and when none is and they have the same characters. -/
theorem same_texts (a b : Text) : decide (a = b) = (a.isNull && b.isNull || !a.isNull && !b.isNull && decide (a.units = b.units)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; cases a <;> cases b <;> simp
theorem same_as_text (a : Text) (b : Array (BitVec 16)) : decide (a = .of b) = (!a.isNull && decide (a.units = b)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]; cases a <;> simp

/-- Whether the first of two texts comes before the second. -/
def before (a b : Array (BitVec 16)) : Bool := order a.toList b.toList == .lt

/-- What is known of the number for two texts, whichever way it was asked for: when it is 0, and on which side of zero it is otherwise. -/
theorem sides (way : Way) (a b : Array (BitVec 16)) :
    decide (compare way a b = 0#32) = decide (a = b) ∧ (compare way a b).slt 0#32 = before a b ∧ (0#32).slt (compare way a b) = before b a := by
  refine ⟨by rw [decide_eq_decide]; exact compare_eq_zero way a b, compare_slt way a b, ?_⟩
  rw [compare_sgt, before, order_swap a.toList]
  cases order a.toList b.toList <;> rfl

/-- All ways to ask agree on which text comes first. -/
theorem same_sign (way other : Way) (a b : Array (BitVec 16)) :
    (compare way a b).slt 0#32 = (compare other a b).slt 0#32 ∧ (0#32).slt (compare way a b) = (0#32).slt (compare other a b) := by
  rw [compare_slt, compare_slt, compare_sgt, compare_sgt]; exact ⟨rfl, rfl⟩

/-- For two texts of the code the order is calculated. -/
theorem compare_less (way : Way) (a b : Array (BitVec 16)) (h : order a.toList b.toList = .lt) : (compare way a b).slt 0#32 = true := by rw [compare_slt, h]; rfl
theorem compare_more (way : Way) (a b : Array (BitVec 16)) (h : order a.toList b.toList = .gt) : (0#32).slt (compare way a b) = true := by rw [compare_sgt, h]; rfl
end Ordinal

/-- Two texts beside each other: the question is the same both ways, and equal ones have one length. -/
theorem Unicode.sides (a b : Array (BitVec 16)) : Unicode.sameIgnoringCase a b = Unicode.sameIgnoringCase b a ∧ (Unicode.sameIgnoringCase a b = true → BitVec.ofNat 32 a.size = BitVec.ofNat 32 b.size) :=
  ⟨Unicode.sameIgnoringCase_comm a b, fun h => by rw [Unicode.size_eq_of_sameIgnoringCase h]⟩

/-- `string.Compare` gives 0 for equal texts, and for no others. -/
theorem Unicode.compared (way : Way) (a b : Array (BitVec 16)) : decide (Unicode.compareIgnoringCase way a b = 0#32) = Unicode.sameIgnoringCase a b := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Unicode.compareIgnoringCase_eq_zero]

/-- The next character, counted from the end. -/
theorem Unicode.nearer_to_the_end (x : BitVec 32) (k : Nat) : x - BitVec.ofNat 32 (k + 1) + 1#32 = x - BitVec.ofNat 32 k := by
  rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := x.isLt; omega

open Lean Meta in
/-- The questions in a claim that compare two texts without regard to case, or ask which comes first. The proof that a condition can be decided is left out: it says the condition as it was before it was simplified. -/
partial def Unicode.pairsIn (pairs : IO.Ref (Array Expr)) (t : Expr) : MetaM Unit :=
  t.forEach' fun e => do
    if e.isAppOfArity ``ite 5 then
      for part in [e.getArg! 1, e.getArg! 3, e.getArg! 4] do pairsIn pairs part
      return false
    if e.isAppOfArity ``Decidable.decide 2 then
      pairsIn pairs (e.getArg! 0)
      return false
    let asks := [(``sameIgnoringCase, 2), (``compareIgnoringCase, 3), (``compareNull, 2), (``compareWithNull, 2), (``Ordinal.compare, 3), (``Ordinal.compareNull, 2), (``Ordinal.compareWithNull, 2)]
    if asks.any (fun (name, given) => e.isAppOfArity name given) && !e.hasLooseBVars && !(← pairs.get).contains e then pairs.modify (·.push e)
    return true

open Lean Meta Elab Tactic in
/-- For every two texts that the claim compares without regard to case: beside one that stands in the code, the comparison becomes questions about single characters. Otherwise it is said that the comparison is the same both
ways, and that equal texts have one length. Of a number from `string.Compare` it is said when it is 0, and with null or for two texts of the code on which side of zero it is. -/
elab "pairs_of_texts" : tactic => withMainContext do
  let pairs ← IO.mkRef (#[] : Array Expr)
  for t in (← (← getMainGoal).getType) :: (← (← getLCtx).getFVarIds.toList.mapM (·.getType)) do
    Unicode.pairsIn pairs (← instantiateMVars t)
  let (found, asked) := (← pairs.get).partition (·.isAppOf ``Unicode.sameIgnoringCase)
  let (nulls, orders) := asked.partition (·.getAppNumArgs == 2)
  let written (e : Expr) : Bool := e.isAppOfArity ``List.toArray 2 && e.appArg!.listLit?.isSome
  let mut all := found
  let mut known := #[]
  let mut facts ← nulls.mapM fun e => do mkAppM (if e.isAppOf ``Unicode.compareNull then ``Unicode.compareNull_slt else if e.isAppOf ``Unicode.compareWithNull then ``Unicode.compareWithNull_slt
    else if e.isAppOf ``Ordinal.compareNull then ``Ordinal.compareNull_slt else ``Ordinal.compareWithNull_slt) e.getAppArgs
  for order in orders do
    let given := order.getAppArgs.extract 1 3
    let rules ← if order.isAppOf ``Unicode.compareIgnoringCase then do
        let pair ← mkAppM ``Unicode.sameIgnoringCase given
        if !all.contains pair then all := all.push pair
        facts := facts.push (← mkAppM ``Unicode.compared order.getAppArgs)
        facts := facts.push (← mkAppM ``Unicode.signs order.getAppArgs)
        pure [``Unicode.compareIgnoringCase_slt, ``Unicode.compareIgnoringCase_sgt]
      else do
        facts := facts.push (← mkAppM ``Ordinal.sides order.getAppArgs)
        pure [``Ordinal.compare_less, ``Ordinal.compare_more]
    if !order.isAppOf ``Unicode.compareIgnoringCase then
      let text (e : Expr) : Option Expr := if e.isAppOfArity ``Text.units 1 then some e.appArg! else none
      match text given[0]!, text given[1]! with
      | some a, some b => facts := facts.push (← mkAppM ``Ordinal.same_texts #[a, b])
      | some a, none => facts := facts.push (← mkAppM ``Ordinal.same_as_text #[a, given[1]!])
      | none, some b => facts := facts.push (← mkAppM ``Ordinal.same_as_text #[b, given[0]!])
      | none, none => pure ()
    if given.all written then
      for rule in rules do
        let fact := mkAppN (mkConst rule) order.getAppArgs
        let .forallE _ asked _ _ ← inferType fact | continue
        if (← withDefault (whnf (← mkDecide asked))).isConstOf ``Bool.true then facts := facts.push (mkApp fact (← mkDecideProof asked))
  for pair in all do
    let proof ← [``Unicode.sameIgnoringCase_part, ``Unicode.sameIgnoringCase_start, ``Unicode.sameIgnoringCase_known, ``Unicode.sameIgnoringCase_known', ``Unicode.sameIgnoringCase_any, ``Unicode.sameIgnoringCase_any'].findSomeM? fun rule => withNewMCtxDepth do
      let (given, _, says) ← forallMetaTelescope (← getConstInfo rule).type
      let some (_, left, _) := says.eq? | return none
      -- A text that is not known is an array of a list too, but of none that stands there.
      if left.appArg!.isAppOf ``List.toArray && !written pair.appArg! || left.appFn!.appArg!.isAppOf ``List.toArray && !written pair.appFn!.appArg! then return none
      if !(← withReducible (isDefEq left pair)) then return none
      for g in given do
        if ← g.mvarId!.isAssigned then continue
        let asked ← instantiateMVars (← inferType g)
        if asked.hasExprMVar then return none
        if let some h ← findLocalDeclWithType? asked then g.mvarId!.assign (mkFVar h)
        else
          let some answer ← (try some <$> mkDecide asked catch _ => pure none) | return none
          if !(← withDefault (whnf answer)).isConstOf ``Bool.true then return none
          g.mvarId!.assign (← mkDecideProof asked)
      return some (← instantiateMVars (mkAppN (mkConst rule) given))
    match proof with
    | some h => known := known.push h
    | none => facts := facts.push (← mkAppM ``Unicode.sides #[pair.appFn!.appArg!, pair.appArg!])
  for h in facts do liftMetaTactic fun g => do let (_, g) ← (← g.assert `sides (← inferType h) h).intro1P; return [g]
  for h in known do
    let name ← mkFreshUserName `known
    liftMetaTactic fun g => do let (_, g) ← (← g.assert name (← inferType h) h).intro name; return [g]
    evalTactic (← `(tactic| (simp only [$(mkIdent name):ident] at *; try clear $(mkIdent name))))

/-- No text is longer than an `int` can say, so its length is a number of 32 bits. -/
theorem size_in_bits {α : Type} (a : Array α) (small : a.size < 2147483648) : ∃ n : BitVec 32, a.size = n.toNat :=
  ⟨BitVec.ofNat 32 a.size, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩

open Lean Meta Elab Tactic in
/-- The length of each text as a number of 32 bits, for a proof by bits. -/
elab "sizes_in_bits" : tactic => do
  repeat
    let some limit ← withMainContext do (← getLCtx).findDeclM? fun h => do
      let (``LT.lt, #[_, _, size, _]) := (← instantiateMVars h.type).getAppFnArgs | return none
      return if size.isAppOf ``Array.size then some h.userName else none | break
    evalTactic (← `(tactic| (obtain ⟨n, size⟩ := size_in_bits _ $(mkIdent limit):ident; simp only [size, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.ult_iff_toNat_lt] at *)))

open Lean Meta Elab Tactic in
/-- A name for each of these expressions in the claim and in what is known. -/
def giveNames (isWanted : Expr → Bool) : TacticM Unit := withMainContext do
  let found ← IO.mkRef (#[] : Array Expr)
  let given := (← getLCtx).foldl (fun all h => if h.isImplementationDetail then all else all.push h) #[]
  for t in #[← (← getMainGoal).getType] ++ given.map (·.type) do
    (← instantiateMVars t).forEach fun e => do
      if isWanted e && !e.hasLooseBVars && !(← found.get).contains e then found.modify (·.push e)
  for e in ← found.get do
    liftMetaTactic fun g => g.withContext do
      let about ← (← getLCtx).foldlM (init := #[]) fun all h => do
        if h.isImplementationDetail then return all
        return if (← kabstract (← instantiateMVars h.type) e).hasLooseBVars then all.push h.fvarId else all
      return [(← g.generalizeHyp #[{ expr := e }] about).2.2]

open Lean Meta Elab Tactic in
/-- A name for each character that is read from a text, and for each question after a length that nobody knows a limit of: what is left is about these alone. -/
elab "characters" : tactic => giveNames fun e => match e.getAppFnArgs with
  | (``Array.getD, #[type, _, _, _]) => type.isAppOfArity ``BitVec 1
  | (``Decidable.decide, #[asked, _]) => match asked.getAppFnArgs with
    | (``Eq, #[_, size, _]) => size.isAppOf ``Array.size
    | _ => false
  | _ => false

open Lean Meta Elab Tactic in
/-- The same for each question whether two texts are equal, where it is known which of them comes first. Fails when there is none. -/
elab "equal_texts" : tactic => withMainContext do
  let known ← (← getLCtx).foldlM (init := false) fun known h => return known || ((← instantiateMVars h.type).find? fun e => e.isConstOf ``Ordinal.compare).isSome
  unless known do throwError "no two texts in order"
  giveNames fun e => match e.getAppFnArgs with
    | (``Decidable.decide, #[asked, _]) => match asked.getAppFnArgs with
      | (``Eq, #[type, _, _]) => type.isConstOf ``Text || type.isAppOfArity ``Array 1
      | _ => false
    | _ => false

/-- For claims about texts without regard to case, and about their order. -/
macro "in_any_case" : tactic => `(tactic| (
  try simp only [Text.units_of, Text.isNull_of, List.size_toArray, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_mod, Unicode.sameIgnoringCase_self,
    Unicode.compareIgnoringCase_eq_zero] at *
  try pairs_of_texts
  try simp only [Unicode.letters, Unicode.isLetter, Unicode.nearer_to_the_end, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_mod, BitVec.zero_add, BitVec.reduceAdd,
    BitVec.reduceAnd, BitVec.reduceXOr, BitVec.reduceULE, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false] at *))

end Dotnet
