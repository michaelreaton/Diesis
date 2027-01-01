-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import DotnetBits
open Dotnet

/-!
What `bit_by_bit`, `by_its_bits`, `by_its_numbers`, `by_its_order` and `by_its_quotients` prove, and what they have to refuse. Nothing is exported from this file.
-/

/-- Fails when a proof rests on more than Lean's own three axioms. -/
elab "#only_usual_axioms " names:ident* : command => do
  for name in names do
    let axioms ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms name.getId)
    unless axioms.all (· ∈ [``propext, ``Quot.sound, ``Classical.choice]) do throwError "{name} rests on {axioms}"

theorem chosen (a b : Bool) (h : a = true) (k : (a && b) = false) : b = false := by bit_by_bit
theorem turned (x y : BitVec 8) : x &&& y = y &&& x := by bit_by_bit
theorem there_and_back (x y : BitVec 8) : x + y - y = x := by bit_by_bit
theorem zigzag (x : BitVec 32) : ((x <<< 1) ^^^ x.sshiftRight 31) >>> 1 ^^^ (0#32 - (((x <<< 1) ^^^ x.sshiftRight 31) &&& 1#32)) = x := by bit_by_bit
theorem limits_add (x y : BitVec 32) (h : x.ult 100#32) (k : y.ult 100#32) : (x + y).ult 200#32 := by bit_by_bit
theorem ten_times (x : BitVec 16) : x * 10#16 = (x <<< 3) + (x <<< 1) := by bit_by_bit
theorem by_a_variable (x y : BitVec 16) : (x <<< (y &&& 15#16)) >>> (y &&& 15#16) = x &&& (0xFFFF#16 >>> (y &&& 15#16)) := by bit_by_bit
theorem signed_by_a_variable (x y : BitVec 16) : (x.sshiftRight' (y &&& 15#16)).slt 0#16 = x.slt 0#16 := by bit_by_bit
theorem quotient_and_rest (x : BitVec 16) : (x / 10#16) * 10#16 + x % 10#16 = x := by bit_by_bit
theorem rest_is_less (x : BitVec 32) : (x % 5#32).ult 5#32 := by bit_by_bit
theorem either_shift (x : BitVec 32) (c : Bool) : (if c then x.sshiftRight 3 else x >>> 3) &&& 0xFF#32 = (x >>> 3) &&& 0xFF#32 := by bit_by_bit
theorem against_each_other (x y : BitVec 4) (h : (x * 3#4 + y == 7#4) = true) : (x + x) + x + y = 7#4 := by bit_by_bit
#only_usual_axioms chosen turned there_and_back zigzag limits_add ten_times by_a_variable signed_by_a_variable quotient_and_rest rest_is_less either_shift against_each_other

/-! ### What is false for one value or for a few -/

/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : x &&& 0xFFFFFFFE#32 = x := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) (h : (!(x == 0x12345678#32)) = true) : (!(x + 1#32 == 0x1234567A#32)) = true := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 32) (h : x.ult 100#32) (k : y.ult 101#32) : (x + y).ult 199#32 := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 8) : (x / y) * y + x % y = x + 1#8 := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 16) : (x <<< y) >>> y = x := by bit_by_bit
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x y : BitVec 16) : x.slt y = x.ult y := by bit_by_bit

/-! ### Claims as they come from methods -/

def pack (days year : BitVec 32) : Outcome (BitVec 32) := .value ((days <<< 7#32) ||| (year.sshiftRight' 10#32 &&& 127#32))
def unpack (entry : BitVec 32) : Outcome (BitVec 32) := .value (entry.sshiftRight' 7#32)

theorem packed (days year : BitVec 32) (given1 : -8388608 ≤ days.toInt) (given2 : days.toInt < 8388608) : (pack days year).bind unpack = .value days := by
  simp only [pack, unpack, Outcome.value_bind]; by_its_bits
#only_usual_axioms packed

/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (days year : BitVec 32) (given1 : -8388608 ≤ days.toInt) (given2 : days.toInt ≤ 16777216) : (pack days year).bind unpack = .value days := by
  simp only [pack, unpack, Outcome.value_bind]; by_its_bits

def leapYear (year : BitVec 32) : Outcome Bool := .value (decide ((year &&& 3#32) = 0#32) && (!(decide (year.srem 25#32 = 0#32) && (!(decide ((year &&& 15#32) = 0#32))))))
def leapYearSimple (year : BitVec 32) : Outcome Bool := .value ((decide (year.srem 4#32 = 0#32) && (!(decide (year.srem 100#32 = 0#32)))) || decide (year.srem 400#32 = 0#32))
def leapYearWrong (year : BitVec 32) : Outcome Bool := .value ((decide (year.srem 4#32 = 0#32) && (!(decide (year.srem 100#32 = 0#32)))) || decide (year.srem 800#32 = 0#32))

theorem leap (year : BitVec 32) : leapYear year = leapYearSimple year := by simp only [leapYear, leapYearSimple]; by_its_quotients
theorem share (part whole : BitVec 32) (h : 0 < whole.toInt ∧ 0 ≤ part.toInt ∧ part.toInt ≤ whole.toInt) :
    0 ≤ ((part.signExtend 64 * 100#64).sdiv (whole.signExtend 64)).toInt ∧ ((part.signExtend 64 * 100#64).sdiv (whole.signExtend 64)).toInt ≤ 100 := by by_its_quotients
#only_usual_axioms leap share

/-- error: omega could not prove the goal -/
#guard_msgs (error, substring := true) in
example (year : BitVec 32) : leapYear year = leapYearWrong year := by simp only [leapYear, leapYearWrong]; by_its_quotients
/-- error: omega could not prove the goal -/
#guard_msgs (error, substring := true) in
example (part whole : BitVec 32) (h : 0 < whole.toInt ∧ 0 ≤ part.toInt ∧ part.toInt ≤ whole.toInt) :
    ((part.signExtend 64 * 100#64).sdiv (whole.signExtend 64)).toInt < 100 := by by_its_quotients

/-! ### Claims with texts -/

structure Amount where
  Cents : BitVec 64
  Currency : Text
def sum (a b : Amount) : Outcome Amount := if a.Currency = b.Currency then .value { Cents := a.Cents + b.Cents, Currency := a.Currency } else .throws .invalidOperation
def sumTurned (a b : Amount) : Outcome Amount := if b.Currency = a.Currency then .value { Cents := b.Cents + a.Cents, Currency := b.Currency } else .throws .invalidOperation
def sumUnasked (a b : Amount) : Outcome Amount := .value { Cents := a.Cents + b.Cents, Currency := a.Currency }
def noneOrEmpty (a : Text) : Outcome Bool := .value (a.isNull || decide (BitVec.ofNat 32 a.units.size = 0#32))
def tax (x : BitVec 32) (region : Text) : Outcome (BitVec 32) := if region = .of #[69#16, 85#16] then .value (x + x) else if region.isNull then .throws .argumentNull else .value (x <<< 2)
def taxAgain (x : BitVec 32) (region : Text) : Outcome (BitVec 32) := if region = .null then .throws .argumentNull else .value (if .of #[69#16, 85#16] = region then x * 2#32 else 4#32 * x)
def firstIsA (a : Text) : Outcome Bool := if a.isNull then .throws .nullReference else if (0#32).toNat < a.units.size then .value (a.units.getD (0#32).toNat 0#16 = 65#16) else .throws .indexOutOfRange
def firstIsAToo (a : Text) : Outcome Bool := if a = .null then .throws .nullReference else if ¬(0#32).toNat < a.units.size then .throws .indexOutOfRange else .value (65#16 = a.units.getD (0#32).toNat 0#16)

theorem sum_turned (a b : Amount) : sum a b = sumTurned a b := by simp only [sum, sumTurned]; by_its_texts
theorem equal_both_ways (a b : Text) : (.value (decide (decide (a = b) = decide (b = a))) : Outcome Bool) = .value true := by by_its_texts
theorem none_or_empty (a : Text) (given1 : a.units.size < 2147483648) : noneOrEmpty a = .value (a.isNull || decide (a = .of #[])) := by simp only [noneOrEmpty]; by_its_texts
theorem tax_again (x : BitVec 32) (region : Text) : tax x region = taxAgain x region := by simp only [tax, taxAgain]; by_its_texts
theorem first_is_a (a : Text) : firstIsA a = firstIsAToo a := by simp only [firstIsA, firstIsAToo]; by_its_texts
#only_usual_axioms sum_turned equal_both_ways none_or_empty tax_again first_is_a

-- Two currencies.
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (a b : Amount) : sum a b = sumUnasked a b := by simp only [sum, sumUnasked]; by_its_texts
-- Null.
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) (region : Text) : tax x region = .value (x + x) := by simp only [tax]; by_its_texts
-- Without the limit, a text of 4,294,967,296 characters would have the length 0.
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (a : Text) : noneOrEmpty a = .value (a.isNull || decide (a = .of #[])) := by simp only [noneOrEmpty]; by_its_texts

/-! ### Orders -/

/-- `values.Reverse().First()`. -/
def firstFromTheEnd (values : Array (BitVec 32)) : Outcome (BitVec 32) :=
  if 0 < values.reverse.size then .value (values.reverse.getD 0 0#32) else .throws .invalidOperation
/-- `values[^before]`. -/
def oneBefore (values : Array (BitVec 32)) (before : BitVec 32) : Outcome (BitVec 32) :=
  if (0#32).slt (BitVec.ofNat 32 values.size) then .value (values.getD (BitVec.ofNat 32 values.size - before).toNat 0#32) else .throws .invalidOperation

theorem first_is_last (values : Array (BitVec 32)) (small : values.size < 2147483648) : firstFromTheEnd values = oneBefore values 1#32 := by simp only [firstFromTheEnd, oneBefore]; by_its_order
theorem as_many (values : Array (BitVec 32)) : (sortBy BitVec.sle values values).size = (sortBy (down BitVec.ule) values values.reverse).size := by by_its_order
#only_usual_axioms first_is_last as_many

-- The last one but one.
/-- error: omega could not prove the goal -/
#guard_msgs (error, substring := true) in
example (values : Array (BitVec 32)) (small : values.size < 2147483648) : firstFromTheEnd values = oneBefore values 2#32 := by
  simp only [firstFromTheEnd, oneBefore]; by_its_order

/-! ### Counts of bits -/

open Dotnet.BitOperations

/-- `(70 - BitOperations.LeadingZeroCount(value | 1)) / 7`. -/
def sizeOfNumber (value : BitVec 64) : BitVec 32 := (70#32 - leadingZeros64 (value ||| 1#64)).sdiv 7#32

theorem at_most_64 (x : BitVec 64) : (popCount64 x).toNat ≤ 64 := by by_its_bits
theorem one_less (x : BitVec 16) (h : x ≠ 0#16) : popCount32 (x.setWidth 32 &&& (x.setWidth 32 - 1#32)) + 1#32 = popCount32 (x.setWidth 32) := by by_its_bits
theorem all_or_none (x : BitVec 32) : popCount32 x + popCount32 (~~~x) = 32#32 := by by_its_bits
theorem lowest_is_one (x : BitVec 64) (h : x ≠ 0#64) : x >>> trailingZeros64 x &&& 1#64 = 1#64 := by by_its_bits
theorem below_the_lowest (x : BitVec 32) : trailingZeros32 x = popCount32 (~~~x &&& (x - 1#32)) := by by_its_bits
theorem nothing_above (x : BitVec 32) (h : x ≠ 0#32) : (x <<< leadingZeros32 x).slt 0#32 := by by_its_bits
theorem one_to_ten_bytes (x : BitVec 64) : 1 ≤ (sizeOfNumber x).toInt ∧ (sizeOfNumber x).toInt ≤ 10 := by simp only [sizeOfNumber]; constructor <;> by_its_bits
#only_usual_axioms at_most_64 one_less all_or_none lowest_is_one below_the_lowest nothing_above one_to_ten_bytes

-- The number that has only ones.
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 64) : (popCount64 x).toNat < 64 := by by_its_bits
-- Zero.
/-- error: the claim is false for some values, or it needs more than its bits -/
#guard_msgs (error, substring := true) in
example (x : BitVec 32) : (leadingZeros32 x).toNat < 32 := by by_its_bits
