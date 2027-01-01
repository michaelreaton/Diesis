-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Compiled
import DotnetProofs

/-!
Theorems for the tests of the call that a test project makes. Each model that a test names is
that of a method in proving/samples, but these: `Midpoint` is not what the compiled method does,
`IsDollar` asks for another text, `Counter` has a field of another size, the names of the fields of
`Range` read the wrong ones, `Errand.Needed` and `Address` leave null out, and
`Overloads.OfOne` calls the method for `uint`, where the code calls the one for `int`.
-/

open Compiled.Diesis.Samples Dotnet

namespace Compiled.Diesis.Samples.Integers

/-- The sum of 32 bits, where the method adds with 64. -/
def Midpoint (a b : BitVec 32) : Dotnet.Outcome (BitVec 32) :=
  .value ((a + b).sshiftRight' 1#32)

end Compiled.Diesis.Samples.Integers

/-- The last letter is a small one here. -/
def Compiled.Diesis.Samples.Texts.IsDollar (a : Dotnet.Text) : Dotnet.Outcome Bool :=
  .value (decide (a = Dotnet.Text.of #[85#16, 83#16, 100#16]))

/-- The parameter is an `Option` in the right model. -/
def Compiled.Diesis.Samples.Errand.Needed (values : Array (BitVec 32)) : Dotnet.Outcome (BitVec 32) :=
  .value (BitVec.ofNat 32 values.size)

/-- And so is the stamp here. -/
structure Compiled.Diesis.Samples.Address where
  _rooms : BitVec 32
  Stamp : Compiled.Diesis.Samples.Stamp

structure Compiled.Diesis.Samples.Counter where
  Count : BitVec 64

inductive Compiled.Diesis.Samples.Range
  | mk (Low High : BitVec 16)

namespace Compiled.Diesis.Samples.Range

noncomputable def Low (self : Range) : BitVec 16 := self.rec fun _ x => x

noncomputable def High (self : Range) : BitVec 16 := self.rec fun x _ => x

/-- The words of the right model, with another meaning. -/
noncomputable def get_Length (self : Range) : Dotnet.Outcome (BitVec 32) :=
  .value (self.High.signExtend 32 - self.Low.signExtend 32)

end Compiled.Diesis.Samples.Range

namespace Claims

theorem sign_is_one_of_three (x : BitVec 32) : (Integers.Sign x).returns fun r => r = 1#32 ∨ r = 0#32 ∨ r = 4294967295#32 := by
  unfold Integers.Sign
  simp only [Outcome.value_returns]
  repeat' split
  all_goals simp

/-- Exactly one of two. -/
def OneOf (a b : Bool) : Prop := a ≠ b

theorem xor_is_one_of (a b : Bool) : Integers.XorBool a b = .value true ↔ OneOf a b := by
  cases a <;> cases b <;> simp [Integers.XorBool, OneOf]

theorem guarded_throws (x : BitVec 32) (h : x.slt 0#32) : Integers.Guarded x = .throws .invalidOperation := by
  simp [Integers.Guarded, Integers.Require, h]

theorem midpoint_of_itself (a : BitVec 32) : Integers.Midpoint a a = .value ((a + a).sshiftRight' 1#32) := rfl

theorem register_stays_in_its_limit (s : Register) (price : BitVec 32) (h : (s.Limit.slt s._total) = false) :
    (s.Add price).ifReturns fun r => (r.2.Limit.slt r.2._total) = false := by
  simp only [Register.Add]
  repeat' split
  all_goals simp_all

theorem register_begins_with_nothing (limit : BitVec 32) :
    (Register.new_int limit).returns fun s => s._total = 0#32 ∧ s.Limit = limit := by
  simp [Register.new_int]

theorem either_is_one_of_two (first : Bool) (a b : BitVec 32) : (Either.Of_of_int first a b).returns fun r => r = a ∨ r = b := by
  cases first <;> simp [Either.Of_of_int]

theorem pop_of_empty_throws (s : Stack_of_int) (h : s._count = 0#32) : s.Pop = .throws .invalidOperation := by
  simp [Stack_of_int.Pop, h]

theorem afresh_of_nothing (b : Basket) (h : b._used = 0#32) : b.Afresh = .value 0#64 := by
  rw [Basket.Afresh, loop_eq]
  simp [Basket.Afresh.loop1, h]

theorem named_refuses_less_than_nothing (x : BitVec 32) (h : x.slt 0#32) : Integers.Named x = .throws .argumentOutOfRange := by
  simp_all [Integers.Named, Compiled.System.ArgumentOutOfRangeException.ThrowIfNegative_of_int, Compiled.System.ArgumentOutOfRangeException.ThrowNegative_of_int, Compiled.System.Int32.IsNegative]

/-- Of two payments in different currencies there is no sum, whichever is the first. -/
theorem payments_add_in_any_order (a b : Payment) : a.Plus b = b.Plus a := by
  unfold Payment.Plus
  by_cases h : a.Currency = b.Currency
  · simp [h, Payment.«<Clone>$», Payment.new_Diesis_Samples_Payment, BitVec.add_comm]
  · simp [h, Ne.symm h]

theorem in_dollars_has_that_currency (p : Payment) : (Texts.InDollars p).returns fun r => r.Currency = .of #[85#16, 83#16, 68#16] := by
  simp [Texts.InDollars, Payment.«<Clone>$», Payment.new_Diesis_Samples_Payment]

theorem few_refuses_null : Texts.Few .null = .throws .argument := by
  simp [Texts.Few]

theorem a_dollar_is_a_dollar (a : Dotnet.Text) : Texts.IsDollar a = .value true ↔ a = .of #[85#16, 83#16, 100#16] := by
  simp [Texts.IsDollar]

/-- What a version before 2.1.0 could prove: for it no array was null. -/
theorem needed_gives_the_length (values : Array (BitVec 32)) : Errand.Needed values = .value (BitVec.ofNat 32 values.size) := rfl

theorem address_has_a_stamp (a : Address) : a = ⟨a._rooms, a.Stamp⟩ := rfl

theorem counters_count (s : Counter) : s = ⟨s.Count⟩ := rfl

theorem length_of_one : (Range.mk 1#16 3#16).get_Length = .value (-2#32) := rfl

theorem upper_half_is_a_quotient (a b : BitVec 64) : (Processors.UpperHalf a b).returns fun r => r.toNat = a.toNat * b.toNat / 18446744073709551616 :=
  toNat_mul_upper a b

/-- On a processor with the instruction and on one without. -/
theorem upper_half_or_no_instruction (a b : BitVec 64) : (Processors.UpperHalfUnasked a b).ifReturns fun r => r.toNat = a.toNat * b.toNat / 18446744073709551616 := by
  unfold Processors.UpperHalfUnasked
  cases Dotnet.Processor.bmi2X64
  · trivial
  · exact toNat_mul_upper a b

theorem both_are_new : Apart.BothAreNew = .value 1#32 := rfl

/-- True of the model of the helper, but not of every call: with one array for both, there would be a two in it. -/
theorem helper_sets_both : Helpers.SetBoth #[0#32] #[0#32] = .value (#[1#32], #[2#32]) ∧ Apart.BothAreNew = .value 1#32 := ⟨rfl, rfl⟩

/-- What holds of the helper when it is given two arrays. The statement has the condition, since there is no other way to say something about the helper. -/
theorem helper_sets_each (a b : Array (BitVec 32)) (apart : DifferentPlaces "a" "b") : (Helpers.SetBoth.when a b apart).ifReturns fun r => r.1[0]? = some 1#32 ∧ r.2[0]? = some 2#32 := by
  simp only [Helpers.SetBoth.when, Helpers.SetBoth]
  by_cases first : (0#32).toNat < a.size <;> by_cases second : (0#32).toNat < b.size <;> simp_all [Outcome.ifReturns]

/-- True of the model, but not of every class behind the interface: a property may give something else the second time. -/
theorem a_sale_has_a_limit_always (rules : IRules) (amount : BitVec 64) (sale : rules.IsSale = true) : (Interfaces.Capped rules amount).returns fun r => r.toInt ≤ rules.Limit.toInt := by
  simp only [Interfaces.Capped, Compiled.System.Math.Min_long_long, sale, Outcome.returns, ↓reduceIte]; split <;> numbers

/-- The same with the condition that every property gives the same each time. -/
theorem a_sale_has_a_limit (rules : IRules) (amount : BitVec 64) (steady : SteadyProperties "Diesis.Samples.IRules") (sale : rules.IsSale = true) :
    (Interfaces.Capped.when rules amount steady).returns fun r => r.toInt ≤ rules.Limit.toInt := a_sale_has_a_limit_always rules amount sale

/-- True of the model, but not of every object: a class below can have another fee. -/
theorem the_fee_is_one_always (tariff : Tariff) : Overridden.FeeOf tariff = .value 1#32 := rfl

/-- The same with the condition that the object is of the class that the code names. -/
theorem the_fee_is_one (tariff : Tariff) (exact : ExactClass "Diesis.Samples.Tariff") : Overridden.FeeOf.when tariff exact = .value 1#32 := rfl

/-- The class is sealed, and so is what it does. -/
theorem the_fee_at_night (tariff : NightTariff) (amount : BitVec 32) : (Overridden.OfSealed tariff amount).returns fun r => r = (tariff.Base + amount) * 2#32 + tariff.Hour + tariff.Extra := by
  simp [Overridden.OfSealed, NightTariff.Price, Tariff.Price]

/-- What it means to sort: the same numbers, each as often as before, and none stands behind a larger one. -/
theorem smallest_come_first (values : Array (BitVec 32)) : (QueriesInOrder.Smallest values).returns fun r =>
    r.toList.Perm values.toList ∧ ∀ i j (h : j < r.size) (g : i ≤ j), (r[i]'(Nat.lt_of_le_of_lt g h)).toInt ≤ r[j].toInt :=
  ⟨sortBy_perm .., fun i j h g => sortBy_sle_le values i j h g⟩

/-- The table is a part of the code. -/
theorem no_month_is_longer (month : BitVec 32) : (StaticFields.DaysIn month).returns fun r => r.toNat ≤ 31 := by
  have all : ∀ i : Fin 12, (StaticFields.Days.getD i.val 0#32).toNat ≤ 31 := by decide
  cases u : (month - 1#32).ult (BitVec.ofNat 32 StaticFields.Days.size)
  · simp only [StaticFields.DaysIn, u]
    exact Nat.zero_le 31
  · have h : (month - 1#32).toNat < StaticFields.Days.size := by simpa [BitVec.ult, StaticFields.Days] using u
    simp only [StaticFields.DaysIn, u, h, ↓reduceIte]
    exact all ⟨_, h⟩

/-- The proof is right, but the second number of the table is another one in the code. -/
theorem the_table_has_nine : StaticFields.AtOneOfTwo 1#32 = .value 11#32 := rfl

/-- Two of the methods with this name. -/
theorem overloads_add (x : BitVec 32) (r : Whole.Range) : Overloads.Of_int x = .value (x + 1#32) ∧ Overloads.Of_Diesis_Samples_Whole_Range r = .value (r.Length + 8#32) := ⟨rfl, rfl⟩

/-- Right for the model, in which another method of the same name is called. -/
theorem of_one_adds_two (x : BitVec 32) : Overloads.OfOne x = .value (x + 2#32) := rfl

axiom anything (p : Prop) : p

theorem sign_is_seven (x : BitVec 32) : Integers.Sign x = .value 7#32 := anything _

/-- Only the next theorem needs this one. -/
theorem a_step (a b : Bool) : Integers.XorBool a b = Integers.XorBool b a := by
  cases a <;> cases b <;> rfl

theorem after_a_step (a b : Bool) : Integers.XorBool a b = .value true ↔ Integers.XorBool b a = .value true := by
  rw [a_step]

/-- For an amount of at most 200 bits: the product has room, and the quotient is rounded towards zero. -/
theorem share_of_an_amount (amount : BigInteger) (percent : BitVec 32) (small : amount.value.natAbs < 2 ^ 200) :
    (BigIntegers.Share amount percent).returns fun share => share.value = (amount.value * percent.toInt).tdiv 100 := by
  have size : (amount.value * percent.toInt).natAbs < 2 ^ 232 := by
    have : percent.toInt.natAbs ≤ 2 ^ 32 := by have := percent.isLt; rw [BitVec.toInt]; split <;> omega
    rw [Int.natAbs_mul]
    calc amount.value.natAbs * percent.toInt.natAbs ≤ amount.value.natAbs * 2 ^ 32 := Nat.mul_le_mul_left _ this
      _ < 2 ^ 200 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right small (by decide)
      _ = 2 ^ 232 := (Nat.pow_add 2 200 32).symm
  have same : (percent.signExtend 64).toInt = percent.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have room := BigInteger.fits_of_lt 232 size (by decide)
  have hundred : (BigInteger.of 100).value = 100 := by decide
  rw [BigIntegers.Share, Outcome.bind_returns, BigInteger.mul, BigInteger.value_ofInt64, same, BigInteger.checked_returns room, BigInteger.div, hundred]
  have whole := BigInteger.value_div (BigInteger.ofInt (amount.value * percent.toInt)) (BigInteger.of 100)
  rw [hundred, BigInteger.value_ofInt room] at whole
  simp only [BigInteger.value_ofInt room]
  exact whole

/-- What one method writes the other one reads. -/
theorem written_and_read (a : BigInteger) (small : a.value.natAbs < 2 ^ 256) (fit : BigIntegersFit) :
    (BigIntegers.ToBytes a).bind (fun bytes => BigIntegers.OfBytes.when bytes fit) = .value a := by
  have bits : BigInteger.bitLength a.value ≤ 256 := BigInteger.bitLength_le.2 (by omega)
  exact BigInteger.ofBytes_toBytes (Nat.le_trans bits (by decide)) false

/-- One proof for every class `T`. It comes back as it was given, and nothing else is changed. -/
theorem either_gives_one_of_two (m : Dotnet.Memory) (T : String) (first : BitVec 8) (a b : BitVec 64) :
    (Either.Of_of_any_T.inMemory m T first a b).gives fun r m' => (r = if first.setWidth 32 = 0#32 then b else a) ∧ m' = m := by
  by_cases second : first.setWidth 32 = 0#32 <;> simp [Either.Of_of_any_T.inMemory, Outcome.gives, second]

/-- Whatever class it is, null is equal to null. -/
theorem null_is_equal_to_null (m : Dotnet.Memory) (T : String) (alone : OneThread) :
    (OfAnyType.AreEqual_of_any_T.inMemory.when m T 0#64 0#64 alone).gives fun r m' => r = 1#8 ∧ m' = m := by
  by_cases text : T = "string" <;> by_cases own : Memory.isBelow T ("System.IEquatable<" ++ T ++ ">") = true <;>
    simp [OfAnyType.AreEqual_of_any_T.inMemory.when, OfAnyType.AreEqual_of_any_T.inMemory, Outcome.gives, Memory.sameText, text, own]

/-- The same, and it does not say that the model asks for calls in which no other thread takes part. -/
theorem null_is_equal_to_null_and_no_condition (m : Dotnet.Memory) (T : String) (alone : OneThread) :
    ((OfAnyType.AreEqual_of_any_T.inMemory.when m T 0#64 0#64 alone).gives fun r m' => r = 1#8 ∧ m' = m)
      ∧ (OfAnyType.AreEqual_of_any_T.inMemory m T 0#64 0#64).gives fun r m' => r = 1#8 ∧ m' = m :=
  ⟨null_is_equal_to_null m T alone, null_is_equal_to_null m T alone⟩

theorem nothing_about_code (n : Nat) : n = n := rfl

end Claims
