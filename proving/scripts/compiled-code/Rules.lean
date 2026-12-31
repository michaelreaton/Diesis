-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Dotnet

/-!
The simplifications of the translator, each as an equation. The test `CompiledCodeRuleTests` makes the
statements from the translator itself, and compares them with what the kernel has checked here.
-/

theorem widen_zeros_narrow {a b c : Nat} (x : BitVec a) (h : c ≤ b) : (x.setWidth b).setWidth c = x.setWidth c := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  simp [show i < b by omega]

theorem widen_sign_narrow {a b c : Nat} (x : BitVec a) (h : c ≤ b) (h' : c ≤ a) : (x.signExtend b).setWidth c = x.setWidth c := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [show i < b by omega, show i < a by omega]

theorem above_zero {w : Nat} (x : BitVec w) : (0#w).ult x = !(decide (x = 0#w)) := by
  rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt]
  simp [← BitVec.toNat_inj]
  omega

theorem narrow_if {a b : Nat} (p : Bool) (x y : BitVec a) :
    (if p then x else y).setWidth b = if p then x.setWidth b else y.setWidth b := by cases p <;> rfl

theorem swap_if {α : Type} (p : Bool) (x y : α) : (if !p then x else y) = if p then y else x := by cases p <;> rfl

theorem turn_equation {α : Type} [DecidableEq α] (x y : α) : decide (x = y) = decide (y = x) := decide_eq_decide.mpr eq_comm

theorem equals_null (t : Dotnet.Text) : decide (t = .null) = t.isNull := by cases t <;> rfl

theorem null_equals (t : Dotnet.Text) : decide (.null = t) = t.isNull := by cases t <;> rfl

theorem null_or_content {α : Type} (o : Option α) (d : α) : (if o.isNone then Option.none else Option.some (o.getD d)) = o := by cases o <;> rfl

theorem in_place_of_null {α : Type} (o : Option α) (a d : α) : (if o.isNone then Option.some a else o) = Option.some (if o.isNone then a else o.getD d) := by cases o <;> rfl

structure Compiled.Rules.Both where
  A : BitVec 32
  B : Bool

theorem both_if (p : Bool) (s t : Compiled.Rules.Both) :
    (if p then s else t) = { A := if p then s.A else t.A, B := if p then s.B else t.B } := by cases p <;> rfl

theorem two_if {α β : Type} (p : Bool) (s t : α × β) : (if p then s else t) = (if p then s.1 else t.1, if p then s.2 else t.2) := by cases p <;> rfl

theorem three_if {α β : Type} (p : Bool) (s t : α × Compiled.Rules.Both × β) : (if p then s else t) = (if p then s.1 else t.1,
    { A := if p then s.2.1.A else t.2.1.A, B := if p then s.2.1.B else t.2.1.B }, if p then s.2.2 else t.2.2) := by cases p <;> rfl

theorem same_elements {α : Type} {x y : Array α} (size : x.size = y.size) (each : ∀ (k : Nat) (d : α), x.getD k d = y.getD k d) : x = y := by
  apply Array.ext size
  intro k low high
  have := each k x[k]
  simpa [Array.getD, low, high] using this

theorem getD_set_there {α : Type} (x : Array α) (i : Nat) (e d : α) (h : i < x.size) : (x.setIfInBounds i e).getD i d = e := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem getD_set_other {α : Type} (x : Array α) (i k : Nat) (e d : α) (h : i ≠ k) : (x.setIfInBounds i e).getD k d = x.getD k d := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- A part of an array as an array of its own. -/
abbrev part {α : Type} (a : Array α) (s n : Nat) (z : α) : Array α := Dotnet.copy a s (Array.replicate n z) 0 n

theorem size_part {α : Type} {a : Array α} {s n : Nat} {z : α} (h : s + n ≤ a.size) : (part a s n z).size = n := by
  rw [Dotnet.size_copy _ _ _ _ _ h (by simp)]
  simp

theorem getD_part {α : Type} {a : Array α} {s n k : Nat} {z d : α} (h : s + n ≤ a.size) (inside : k < n) : (part a s n z).getD k d = a.getD (s + k) d := by
  rw [Dotnet.getD_copy_inside _ _ _ _ _ _ _ h (by simp) (by omega) (by omega)]
  simp

/-- What is put in place of a part is an array when it has the elements that the array has there, and all others stay. -/
theorem put_is {α : Type} {a v r : Array α} {s n : Nat} (h : s + n ≤ a.size) (size : v.size = n) (whole : r.size = a.size)
    (inside : ∀ (k : Nat) (d : α), k < n → v.getD k d = r.getD (s + k) d) (outside : ∀ (k : Nat) (d : α), k < s ∨ s + n ≤ k → a.getD k d = r.getD k d) :
    Dotnet.copy v 0 a s n = r := by
  apply same_elements
  · rw [Dotnet.size_copy _ _ _ _ _ (by omega) h, whole]
  intro k d
  by_cases l : k < s ∨ s + n ≤ k
  · rw [Dotnet.getD_copy_outside _ _ _ _ _ _ _ (by omega) h l, outside k d l]
  · rw [Dotnet.getD_copy_inside _ _ _ _ _ _ _ (by omega) h (by omega) (by omega), Nat.zero_add, inside (k - s) d (by omega)]
    rw [show s + (k - s) = k by omega]

theorem put_part {α : Type} (a : Array α) (s n : Nat) (z : α) (h : s + n ≤ a.size) : Dotnet.copy (part a s n z) 0 a s n = a :=
  put_is h (size_part h) rfl (fun _ _ l => getD_part h l) (fun _ _ _ => rfl)

theorem put_set {α : Type} (a : Array α) (s n i : Nat) (z e : α) (h : s + n ≤ a.size) (inside : i < n) :
    Dotnet.copy ((part a s n z).setIfInBounds i e) 0 a s n = a.setIfInBounds (s + i) e := by
  apply put_is h (by rw [Array.size_setIfInBounds, size_part h]) Array.size_setIfInBounds
  · intro k d l
    by_cases g : i = k
    · subst g
      rw [getD_set_there _ _ _ _ (by rw [size_part h]; exact l), getD_set_there _ _ _ _ (by omega)]
    · rw [getD_set_other _ _ _ _ _ g, getD_set_other _ _ _ _ _ (by omega), getD_part h l]
  · intro k d l
    rw [getD_set_other _ _ _ _ _ (by omega)]

theorem put_copy {α : Type} (a b : Array α) (s n i j m : Nat) (z : α) (h : s + n ≤ a.size) (from_b : i + m ≤ b.size) (inside : j + m ≤ n) :
    Dotnet.copy (Dotnet.copy b i (part a s n z) j m) 0 a s n = Dotnet.copy b i a (s + j) m := by
  have room : j + m ≤ (part a s n z).size := by rw [size_part h]; exact inside
  have there : s + j + m ≤ a.size := by omega
  apply put_is h (by rw [Dotnet.size_copy _ _ _ _ _ from_b room, size_part h]) (Dotnet.size_copy _ _ _ _ _ from_b there)
  · intro k d l
    by_cases g : k < j ∨ j + m ≤ k
    · have g' : s + k < s + j ∨ s + j + m ≤ s + k := by omega
      rw [Dotnet.getD_copy_outside _ _ _ _ _ _ _ from_b room g, Dotnet.getD_copy_outside _ _ _ _ _ _ _ from_b there g', getD_part h l]
    · have g1 : j ≤ k := by omega
      have g2 : k < j + m := by omega
      rw [Dotnet.getD_copy_inside _ _ _ _ _ _ _ from_b room g1 g2, Dotnet.getD_copy_inside _ _ _ _ _ _ _ from_b there (Nat.add_le_add_left g1 s) (by omega), Nat.add_sub_add_left]
  · intro k d l
    have l' : k < s + j ∨ s + j + m ≤ k := by omega
    rw [Dotnet.getD_copy_outside _ _ _ _ _ _ _ from_b there l']

/-- What .NET asks before it makes a part of an array, or copies one. -/
theorem fits {size s n : BitVec 32} (low : size.ult s = false) (high : (size - s).ult n = false) : s.toNat + n.toNat ≤ size.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at low high
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr low)] at high
  omega

theorem fits_array {α : Type} {a : Array α} {s n : BitVec 32} (low : (BitVec.ofNat 32 a.size).ult s = false)
    (high : (BitVec.ofNat 32 a.size - s).ult n = false) : s.toNat + n.toNat ≤ a.size := by
  have := fits low high
  rw [BitVec.toNat_ofNat] at this
  have := Nat.mod_le a.size (2 ^ 32)
  omega

theorem inside_part {i n : BitVec 32} (h : i.ult n = true) : i.toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp h

theorem place_in_part {s i n : BitVec 32} {size : BitVec 32} (low : size.ult s = false) (high : (size - s).ult n = false) (h : i.toNat ≤ n.toNat) :
    (s + i).toNat = s.toNat + i.toNat := by
  have := fits low high
  have := size.isLt
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem size_of_copy {α : Type} {b a : Array α} {i j n : BitVec 32}
    (h : (!((BitVec.ofNat 32 b.size).ult i || ((BitVec.ofNat 32 b.size - i).ult n || ((BitVec.ofNat 32 a.size).ult j || (BitVec.ofNat 32 a.size - j).ult n)))) = true) :
    (Dotnet.copy b i.toNat a j.toNat n.toNat).size = a.size := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact Dotnet.size_copy _ _ _ _ _ (fits_array h.1 h.2.1) (fits_array h.2.2.1 h.2.2.2)

theorem put_part_back {α : Type} {a : Array α} {s n : BitVec 32} {z : α}
    (h : (!((BitVec.ofNat 32 a.size).ult s || (BitVec.ofNat 32 a.size - s).ult n)) = true) :
    Dotnet.copy (part a s.toNat n.toNat z) 0 a s.toNat n.toNat = a := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact put_part _ _ _ _ (fits_array h.1 h.2)

theorem put_element_back {α : Type} {a : Array α} {s n i : BitVec 32} {z e : α}
    (h : (!((BitVec.ofNat 32 a.size).ult s || ((BitVec.ofNat 32 a.size - s).ult n || (!(i.ult n))))) = true) :
    Dotnet.copy ((part a s.toNat n.toNat z).setIfInBounds i.toNat e) 0 a s.toNat n.toNat = a.setIfInBounds (s + i).toNat e := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  have inside := inside_part h.2.2
  rw [place_in_part h.1 h.2.1 (by omega)]
  exact put_set _ _ _ _ _ _ (fits_array h.1 h.2.1) inside

theorem put_copy_back {α : Type} {b a : Array α} {i s n j m : BitVec 32} {z : α}
    (h : (!((BitVec.ofNat 32 a.size).ult s || ((BitVec.ofNat 32 a.size - s).ult n || ((BitVec.ofNat 32 b.size).ult i ||
      ((BitVec.ofNat 32 b.size - i).ult m || (n.ult j || (n - j).ult m)))))) = true) :
    Dotnet.copy (Dotnet.copy b i.toNat (part a s.toNat n.toNat z) j.toNat m.toNat) 0 a s.toNat n.toNat = Dotnet.copy b i.toNat a (s + j).toNat m.toNat := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
  have inside := fits h.2.2.2.2.1 h.2.2.2.2.2
  rw [place_in_part h.1 h.2.1 (by omega)]
  exact put_copy _ _ _ _ _ _ _ _ (fits_array h.1 h.2.1) (fits_array h.2.2.1 h.2.2.2.1) inside

theorem put_choice_back {α : Type} {p : Bool} {a : Array α} {s n i : BitVec 32} {z e : α}
    (h : (!((BitVec.ofNat 32 a.size).ult s || ((BitVec.ofNat 32 a.size - s).ult n || (!(i.ult n))))) = true) :
    Dotnet.copy (if p then (part a s.toNat n.toNat z).setIfInBounds i.toNat e else part a s.toNat n.toNat z) 0 a s.toNat n.toNat =
      if p then a.setIfInBounds (s + i).toNat e else a := by
  cases p
  · simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
    exact put_part _ _ _ _ (fits_array h.1 h.2.1)
  · exact put_element_back h

theorem in_new {n i : BitVec 32} {z : BitVec 32} : decide (i.toNat < (Array.replicate n.toNat z).size) = i.ult n := by
  rw [Array.size_replicate]
  rfl

-- The last step tries all values of the variables, so it is for those of type Bool.
macro "rule" : tactic => `(tactic| first
  | decide
  | (simp; done)
  | rfl
  | exact above_zero _
  | exact turn_equation ..
  | exact equals_null _
  | exact null_equals _
  | exact null_or_content ..
  | exact in_place_of_null ..
  | exact narrow_if ..
  | exact swap_if ..
  | exact both_if ..
  | exact two_if ..
  | exact three_if ..
  | exact widen_zeros_narrow _ (by decide)
  | exact widen_sign_narrow _ (by decide) (by decide)
  | exact (widen_zeros_narrow _ (by decide)).trans (BitVec.setWidth_eq _)
  | exact (widen_sign_narrow _ (by decide) (by decide)).trans (BitVec.setWidth_eq _)
  | (cases ‹Bool› <;> simp; done)
  | decide +revert)

theorem rule0 (u : BitVec 32) (v : BitVec 32) : (Array.replicate (Array.replicate u.toNat 0#32).size v) = (Array.replicate u.toNat v) := by rule
theorem rule1 (a : Array (BitVec 32)) (u : BitVec 32) (v : BitVec 32) : (Array.replicate (Array.replicate a.size u).size v) = (Array.replicate a.size v) := by rule
theorem rule2 (a : Array (BitVec 32)) : (a.append #[]) = (a) := by rule
theorem rule3 (a : Array (BitVec 32)) : ((#[]).append a) = (a) := by rule
theorem rule4 : ((0#8).signExtend 16) = (0#16) := by rule
theorem rule5 : ((0#8).setWidth 16) = (0#16) := by rule
theorem rule6 : ((0#8).signExtend 32) = (0#32) := by rule
theorem rule7 : ((0#8).setWidth 32) = (0#32) := by rule
theorem rule8 : ((0#8).signExtend 64) = (0#64) := by rule
theorem rule9 : ((0#8).setWidth 64) = (0#64) := by rule
theorem rule10 : ((0#8).signExtend 128) = (0#128) := by rule
theorem rule11 : ((0#8).setWidth 128) = (0#128) := by rule
theorem rule12 : ((1#8).signExtend 16) = (1#16) := by rule
theorem rule13 : ((1#8).setWidth 16) = (1#16) := by rule
theorem rule14 : ((1#8).signExtend 32) = (1#32) := by rule
theorem rule15 : ((1#8).setWidth 32) = (1#32) := by rule
theorem rule16 : ((1#8).signExtend 64) = (1#64) := by rule
theorem rule17 : ((1#8).setWidth 64) = (1#64) := by rule
theorem rule18 : ((1#8).signExtend 128) = (1#128) := by rule
theorem rule19 : ((1#8).setWidth 128) = (1#128) := by rule
theorem rule20 : ((100#8).signExtend 16) = (100#16) := by rule
theorem rule21 : ((100#8).setWidth 16) = (100#16) := by rule
theorem rule22 : ((100#8).signExtend 32) = (100#32) := by rule
theorem rule23 : ((100#8).setWidth 32) = (100#32) := by rule
theorem rule24 : ((100#8).signExtend 64) = (100#64) := by rule
theorem rule25 : ((100#8).setWidth 64) = (100#64) := by rule
theorem rule26 : ((100#8).signExtend 128) = (100#128) := by rule
theorem rule27 : ((100#8).setWidth 128) = (100#128) := by rule
theorem rule28 : ((128#8).signExtend 16) = (65408#16) := by rule
theorem rule29 : ((128#8).setWidth 16) = (128#16) := by rule
theorem rule30 : ((128#8).signExtend 32) = (4294967168#32) := by rule
theorem rule31 : ((128#8).setWidth 32) = (128#32) := by rule
theorem rule32 : ((128#8).signExtend 64) = (18446744073709551488#64) := by rule
theorem rule33 : ((128#8).setWidth 64) = (128#64) := by rule
theorem rule34 : ((128#8).signExtend 128) = (340282366920938463463374607431768211328#128) := by rule
theorem rule35 : ((128#8).setWidth 128) = (128#128) := by rule
theorem rule36 : ((127#8).signExtend 16) = (127#16) := by rule
theorem rule37 : ((127#8).setWidth 16) = (127#16) := by rule
theorem rule38 : ((127#8).signExtend 32) = (127#32) := by rule
theorem rule39 : ((127#8).setWidth 32) = (127#32) := by rule
theorem rule40 : ((127#8).signExtend 64) = (127#64) := by rule
theorem rule41 : ((127#8).setWidth 64) = (127#64) := by rule
theorem rule42 : ((127#8).signExtend 128) = (127#128) := by rule
theorem rule43 : ((127#8).setWidth 128) = (127#128) := by rule
theorem rule44 : ((255#8).signExtend 16) = (65535#16) := by rule
theorem rule45 : ((255#8).setWidth 16) = (255#16) := by rule
theorem rule46 : ((255#8).signExtend 32) = (4294967295#32) := by rule
theorem rule47 : ((255#8).setWidth 32) = (255#32) := by rule
theorem rule48 : ((255#8).signExtend 64) = (18446744073709551615#64) := by rule
theorem rule49 : ((255#8).setWidth 64) = (255#64) := by rule
theorem rule50 : ((255#8).signExtend 128) = (340282366920938463463374607431768211455#128) := by rule
theorem rule51 : ((255#8).setWidth 128) = (255#128) := by rule
theorem rule52 : ((0#16).setWidth 8) = (0#8) := by rule
theorem rule53 : ((0#16).signExtend 32) = (0#32) := by rule
theorem rule54 : ((0#16).setWidth 32) = (0#32) := by rule
theorem rule55 : ((0#16).signExtend 64) = (0#64) := by rule
theorem rule56 : ((0#16).setWidth 64) = (0#64) := by rule
theorem rule57 : ((0#16).signExtend 128) = (0#128) := by rule
theorem rule58 : ((0#16).setWidth 128) = (0#128) := by rule
theorem rule59 : ((1#16).setWidth 8) = (1#8) := by rule
theorem rule60 : ((1#16).signExtend 32) = (1#32) := by rule
theorem rule61 : ((1#16).setWidth 32) = (1#32) := by rule
theorem rule62 : ((1#16).signExtend 64) = (1#64) := by rule
theorem rule63 : ((1#16).setWidth 64) = (1#64) := by rule
theorem rule64 : ((1#16).signExtend 128) = (1#128) := by rule
theorem rule65 : ((1#16).setWidth 128) = (1#128) := by rule
theorem rule66 : ((100#16).setWidth 8) = (100#8) := by rule
theorem rule67 : ((100#16).signExtend 32) = (100#32) := by rule
theorem rule68 : ((100#16).setWidth 32) = (100#32) := by rule
theorem rule69 : ((100#16).signExtend 64) = (100#64) := by rule
theorem rule70 : ((100#16).setWidth 64) = (100#64) := by rule
theorem rule71 : ((100#16).signExtend 128) = (100#128) := by rule
theorem rule72 : ((100#16).setWidth 128) = (100#128) := by rule
theorem rule73 : ((32768#16).setWidth 8) = (0#8) := by rule
theorem rule74 : ((32768#16).signExtend 32) = (4294934528#32) := by rule
theorem rule75 : ((32768#16).setWidth 32) = (32768#32) := by rule
theorem rule76 : ((32768#16).signExtend 64) = (18446744073709518848#64) := by rule
theorem rule77 : ((32768#16).setWidth 64) = (32768#64) := by rule
theorem rule78 : ((32768#16).signExtend 128) = (340282366920938463463374607431768178688#128) := by rule
theorem rule79 : ((32768#16).setWidth 128) = (32768#128) := by rule
theorem rule80 : ((32767#16).setWidth 8) = (255#8) := by rule
theorem rule81 : ((32767#16).signExtend 32) = (32767#32) := by rule
theorem rule82 : ((32767#16).setWidth 32) = (32767#32) := by rule
theorem rule83 : ((32767#16).signExtend 64) = (32767#64) := by rule
theorem rule84 : ((32767#16).setWidth 64) = (32767#64) := by rule
theorem rule85 : ((32767#16).signExtend 128) = (32767#128) := by rule
theorem rule86 : ((32767#16).setWidth 128) = (32767#128) := by rule
theorem rule87 : ((65535#16).setWidth 8) = (255#8) := by rule
theorem rule88 : ((65535#16).signExtend 32) = (4294967295#32) := by rule
theorem rule89 : ((65535#16).setWidth 32) = (65535#32) := by rule
theorem rule90 : ((65535#16).signExtend 64) = (18446744073709551615#64) := by rule
theorem rule91 : ((65535#16).setWidth 64) = (65535#64) := by rule
theorem rule92 : ((65535#16).signExtend 128) = (340282366920938463463374607431768211455#128) := by rule
theorem rule93 : ((65535#16).setWidth 128) = (65535#128) := by rule
theorem rule94 : (-0#32) = (0#32) := by rule
theorem rule95 : ((0#32).setWidth 8) = (0#8) := by rule
theorem rule96 : ((0#32).setWidth 16) = (0#16) := by rule
theorem rule97 : ((0#32).signExtend 64) = (0#64) := by rule
theorem rule98 : ((0#32).setWidth 64) = (0#64) := by rule
theorem rule99 : ((0#32).signExtend 128) = (0#128) := by rule
theorem rule100 : ((0#32).setWidth 128) = (0#128) := by rule
theorem rule101 : (-1#32) = (4294967295#32) := by rule
theorem rule102 : ((1#32).setWidth 8) = (1#8) := by rule
theorem rule103 : ((1#32).setWidth 16) = (1#16) := by rule
theorem rule104 : ((1#32).signExtend 64) = (1#64) := by rule
theorem rule105 : ((1#32).setWidth 64) = (1#64) := by rule
theorem rule106 : ((1#32).signExtend 128) = (1#128) := by rule
theorem rule107 : ((1#32).setWidth 128) = (1#128) := by rule
theorem rule108 : (-100#32) = (4294967196#32) := by rule
theorem rule109 : ((100#32).setWidth 8) = (100#8) := by rule
theorem rule110 : ((100#32).setWidth 16) = (100#16) := by rule
theorem rule111 : ((100#32).signExtend 64) = (100#64) := by rule
theorem rule112 : ((100#32).setWidth 64) = (100#64) := by rule
theorem rule113 : ((100#32).signExtend 128) = (100#128) := by rule
theorem rule114 : ((100#32).setWidth 128) = (100#128) := by rule
theorem rule115 : (-2147483648#32) = (2147483648#32) := by rule
theorem rule116 : ((2147483648#32).setWidth 8) = (0#8) := by rule
theorem rule117 : ((2147483648#32).setWidth 16) = (0#16) := by rule
theorem rule118 : ((2147483648#32).signExtend 64) = (18446744071562067968#64) := by rule
theorem rule119 : ((2147483648#32).setWidth 64) = (2147483648#64) := by rule
theorem rule120 : ((2147483648#32).signExtend 128) = (340282366920938463463374607429620727808#128) := by rule
theorem rule121 : ((2147483648#32).setWidth 128) = (2147483648#128) := by rule
theorem rule122 : (-2147483647#32) = (2147483649#32) := by rule
theorem rule123 : ((2147483647#32).setWidth 8) = (255#8) := by rule
theorem rule124 : ((2147483647#32).setWidth 16) = (65535#16) := by rule
theorem rule125 : ((2147483647#32).signExtend 64) = (2147483647#64) := by rule
theorem rule126 : ((2147483647#32).setWidth 64) = (2147483647#64) := by rule
theorem rule127 : ((2147483647#32).signExtend 128) = (2147483647#128) := by rule
theorem rule128 : ((2147483647#32).setWidth 128) = (2147483647#128) := by rule
theorem rule129 : (-4294967295#32) = (1#32) := by rule
theorem rule130 : ((4294967295#32).setWidth 8) = (255#8) := by rule
theorem rule131 : ((4294967295#32).setWidth 16) = (65535#16) := by rule
theorem rule132 : ((4294967295#32).signExtend 64) = (18446744073709551615#64) := by rule
theorem rule133 : ((4294967295#32).setWidth 64) = (4294967295#64) := by rule
theorem rule134 : ((4294967295#32).signExtend 128) = (340282366920938463463374607431768211455#128) := by rule
theorem rule135 : ((4294967295#32).setWidth 128) = (4294967295#128) := by rule
theorem rule136 : (-0#64) = (0#64) := by rule
theorem rule137 : ((0#64).setWidth 8) = (0#8) := by rule
theorem rule138 : ((0#64).setWidth 16) = (0#16) := by rule
theorem rule139 : ((0#64).setWidth 32) = (0#32) := by rule
theorem rule140 : ((0#64).signExtend 128) = (0#128) := by rule
theorem rule141 : ((0#64).setWidth 128) = (0#128) := by rule
theorem rule142 : (-1#64) = (18446744073709551615#64) := by rule
theorem rule143 : ((1#64).setWidth 8) = (1#8) := by rule
theorem rule144 : ((1#64).setWidth 16) = (1#16) := by rule
theorem rule145 : ((1#64).setWidth 32) = (1#32) := by rule
theorem rule146 : ((1#64).signExtend 128) = (1#128) := by rule
theorem rule147 : ((1#64).setWidth 128) = (1#128) := by rule
theorem rule148 : (-100#64) = (18446744073709551516#64) := by rule
theorem rule149 : ((100#64).setWidth 8) = (100#8) := by rule
theorem rule150 : ((100#64).setWidth 16) = (100#16) := by rule
theorem rule151 : ((100#64).setWidth 32) = (100#32) := by rule
theorem rule152 : ((100#64).signExtend 128) = (100#128) := by rule
theorem rule153 : ((100#64).setWidth 128) = (100#128) := by rule
theorem rule154 : (-9223372036854775808#64) = (9223372036854775808#64) := by rule
theorem rule155 : ((9223372036854775808#64).setWidth 8) = (0#8) := by rule
theorem rule156 : ((9223372036854775808#64).setWidth 16) = (0#16) := by rule
theorem rule157 : ((9223372036854775808#64).setWidth 32) = (0#32) := by rule
theorem rule158 : ((9223372036854775808#64).signExtend 128) = (340282366920938463454151235394913435648#128) := by rule
theorem rule159 : ((9223372036854775808#64).setWidth 128) = (9223372036854775808#128) := by rule
theorem rule160 : (-9223372036854775807#64) = (9223372036854775809#64) := by rule
theorem rule161 : ((9223372036854775807#64).setWidth 8) = (255#8) := by rule
theorem rule162 : ((9223372036854775807#64).setWidth 16) = (65535#16) := by rule
theorem rule163 : ((9223372036854775807#64).setWidth 32) = (4294967295#32) := by rule
theorem rule164 : ((9223372036854775807#64).signExtend 128) = (9223372036854775807#128) := by rule
theorem rule165 : ((9223372036854775807#64).setWidth 128) = (9223372036854775807#128) := by rule
theorem rule166 : (-18446744073709551615#64) = (1#64) := by rule
theorem rule167 : ((18446744073709551615#64).setWidth 8) = (255#8) := by rule
theorem rule168 : ((18446744073709551615#64).setWidth 16) = (65535#16) := by rule
theorem rule169 : ((18446744073709551615#64).setWidth 32) = (4294967295#32) := by rule
theorem rule170 : ((18446744073709551615#64).signExtend 128) = (340282366920938463463374607431768211455#128) := by rule
theorem rule171 : ((18446744073709551615#64).setWidth 128) = (18446744073709551615#128) := by rule
theorem rule172 : (-0#128) = (0#128) := by rule
theorem rule173 : ((0#128).setWidth 8) = (0#8) := by rule
theorem rule174 : ((0#128).setWidth 16) = (0#16) := by rule
theorem rule175 : ((0#128).setWidth 32) = (0#32) := by rule
theorem rule176 : ((0#128).setWidth 64) = (0#64) := by rule
theorem rule177 : (-1#128) = (340282366920938463463374607431768211455#128) := by rule
theorem rule178 : ((1#128).setWidth 8) = (1#8) := by rule
theorem rule179 : ((1#128).setWidth 16) = (1#16) := by rule
theorem rule180 : ((1#128).setWidth 32) = (1#32) := by rule
theorem rule181 : ((1#128).setWidth 64) = (1#64) := by rule
theorem rule182 : (-100#128) = (340282366920938463463374607431768211356#128) := by rule
theorem rule183 : ((100#128).setWidth 8) = (100#8) := by rule
theorem rule184 : ((100#128).setWidth 16) = (100#16) := by rule
theorem rule185 : ((100#128).setWidth 32) = (100#32) := by rule
theorem rule186 : ((100#128).setWidth 64) = (100#64) := by rule
theorem rule187 : (-170141183460469231731687303715884105728#128) = (170141183460469231731687303715884105728#128) := by rule
theorem rule188 : ((170141183460469231731687303715884105728#128).setWidth 8) = (0#8) := by rule
theorem rule189 : ((170141183460469231731687303715884105728#128).setWidth 16) = (0#16) := by rule
theorem rule190 : ((170141183460469231731687303715884105728#128).setWidth 32) = (0#32) := by rule
theorem rule191 : ((170141183460469231731687303715884105728#128).setWidth 64) = (0#64) := by rule
theorem rule192 : (-170141183460469231731687303715884105727#128) = (170141183460469231731687303715884105729#128) := by rule
theorem rule193 : ((170141183460469231731687303715884105727#128).setWidth 8) = (255#8) := by rule
theorem rule194 : ((170141183460469231731687303715884105727#128).setWidth 16) = (65535#16) := by rule
theorem rule195 : ((170141183460469231731687303715884105727#128).setWidth 32) = (4294967295#32) := by rule
theorem rule196 : ((170141183460469231731687303715884105727#128).setWidth 64) = (18446744073709551615#64) := by rule
theorem rule197 : (-340282366920938463463374607431768211455#128) = (1#128) := by rule
theorem rule198 : ((340282366920938463463374607431768211455#128).setWidth 8) = (255#8) := by rule
theorem rule199 : ((340282366920938463463374607431768211455#128).setWidth 16) = (65535#16) := by rule
theorem rule200 : ((340282366920938463463374607431768211455#128).setWidth 32) = (4294967295#32) := by rule
theorem rule201 : ((340282366920938463463374607431768211455#128).setWidth 64) = (18446744073709551615#64) := by rule
theorem rule202 : (2147483648#32 + 4294967295#32) = (2147483647#32) := by rule
theorem rule203 : (2147483648#32 - 4294967295#32) = (2147483649#32) := by rule
theorem rule204 : (2147483648#32 * 4294967295#32) = (2147483648#32) := by rule
theorem rule205 : ((2147483648#32).sdiv 4294967295#32) = (2147483648#32) := by rule
theorem rule206 : (2147483648#32 / 4294967295#32) = (0#32) := by rule
theorem rule207 : ((2147483648#32).srem 4294967295#32) = (0#32) := by rule
theorem rule208 : (2147483648#32 % 4294967295#32) = (2147483648#32) := by rule
theorem rule209 : (2147483648#32 &&& 4294967295#32) = (2147483648#32) := by rule
theorem rule210 : (2147483648#32 ||| 4294967295#32) = (4294967295#32) := by rule
theorem rule211 : (2147483648#32 ^^^ 4294967295#32) = (2147483647#32) := by rule
theorem rule212 : ((2147483648#32).slt 4294967295#32) = (true) := by rule
theorem rule213 : ((2147483648#32).ult 4294967295#32) = (true) := by rule
theorem rule214 : ((2147483648#32).saddOverflow 4294967295#32) = (true) := by rule
theorem rule215 : ((2147483648#32).ssubOverflow 4294967295#32) = (false) := by rule
theorem rule216 : ((2147483648#32).smulOverflow 4294967295#32) = (true) := by rule
theorem rule217 : ((2147483648#32).sdivOverflow 4294967295#32) = (true) := by rule
theorem rule218 : ((2147483648#32).uaddOverflow 4294967295#32) = (true) := by rule
theorem rule219 : ((2147483648#32).usubOverflow 4294967295#32) = (true) := by rule
theorem rule220 : ((2147483648#32).umulOverflow 4294967295#32) = (true) := by rule
theorem rule221 : (~~~2147483648#32) = (2147483647#32) := by rule
theorem rule222 : (-2147483648#32) = (2147483648#32) := by rule
theorem rule223 : (2147483648#32 <<< 1#32) = (0#32) := by rule
theorem rule224 : ((2147483648#32).sshiftRight' 1#32) = (3221225472#32) := by rule
theorem rule225 : (2147483648#32 >>> 1#32) = (1073741824#32) := by rule
theorem rule226 : (2147483648#32 <<< 31#32) = (0#32) := by rule
theorem rule227 : ((2147483648#32).sshiftRight' 31#32) = (4294967295#32) := by rule
theorem rule228 : (2147483648#32 >>> 31#32) = (1#32) := by rule
theorem rule229 : (4294967289#32 + 3#32) = (4294967292#32) := by rule
theorem rule230 : (4294967289#32 - 3#32) = (4294967286#32) := by rule
theorem rule231 : (4294967289#32 * 3#32) = (4294967275#32) := by rule
theorem rule232 : ((4294967289#32).sdiv 3#32) = (4294967294#32) := by rule
theorem rule233 : (4294967289#32 / 3#32) = (1431655763#32) := by rule
theorem rule234 : ((4294967289#32).srem 3#32) = (4294967295#32) := by rule
theorem rule235 : (4294967289#32 % 3#32) = (0#32) := by rule
theorem rule236 : (4294967289#32 &&& 3#32) = (1#32) := by rule
theorem rule237 : (4294967289#32 ||| 3#32) = (4294967291#32) := by rule
theorem rule238 : (4294967289#32 ^^^ 3#32) = (4294967290#32) := by rule
theorem rule239 : ((4294967289#32).slt 3#32) = (true) := by rule
theorem rule240 : ((4294967289#32).ult 3#32) = (false) := by rule
theorem rule241 : ((4294967289#32).saddOverflow 3#32) = (false) := by rule
theorem rule242 : ((4294967289#32).ssubOverflow 3#32) = (false) := by rule
theorem rule243 : ((4294967289#32).smulOverflow 3#32) = (false) := by rule
theorem rule244 : ((4294967289#32).sdivOverflow 3#32) = (false) := by rule
theorem rule245 : ((4294967289#32).uaddOverflow 3#32) = (false) := by rule
theorem rule246 : ((4294967289#32).usubOverflow 3#32) = (false) := by rule
theorem rule247 : ((4294967289#32).umulOverflow 3#32) = (true) := by rule
theorem rule248 : (~~~4294967289#32) = (6#32) := by rule
theorem rule249 : (-4294967289#32) = (7#32) := by rule
theorem rule250 : (4294967289#32 <<< 1#32) = (4294967282#32) := by rule
theorem rule251 : ((4294967289#32).sshiftRight' 1#32) = (4294967292#32) := by rule
theorem rule252 : (4294967289#32 >>> 1#32) = (2147483644#32) := by rule
theorem rule253 : (4294967289#32 <<< 31#32) = (2147483648#32) := by rule
theorem rule254 : ((4294967289#32).sshiftRight' 31#32) = (4294967295#32) := by rule
theorem rule255 : (4294967289#32 >>> 31#32) = (1#32) := by rule
theorem rule256 : (2147483647#32 + 2147483647#32) = (4294967294#32) := by rule
theorem rule257 : (2147483647#32 - 2147483647#32) = (0#32) := by rule
theorem rule258 : (2147483647#32 * 2147483647#32) = (1#32) := by rule
theorem rule259 : ((2147483647#32).sdiv 2147483647#32) = (1#32) := by rule
theorem rule260 : (2147483647#32 / 2147483647#32) = (1#32) := by rule
theorem rule261 : ((2147483647#32).srem 2147483647#32) = (0#32) := by rule
theorem rule262 : (2147483647#32 % 2147483647#32) = (0#32) := by rule
theorem rule263 : (2147483647#32 &&& 2147483647#32) = (2147483647#32) := by rule
theorem rule264 : (2147483647#32 ||| 2147483647#32) = (2147483647#32) := by rule
theorem rule265 : (2147483647#32 ^^^ 2147483647#32) = (0#32) := by rule
theorem rule266 : ((2147483647#32).slt 2147483647#32) = (false) := by rule
theorem rule267 : ((2147483647#32).ult 2147483647#32) = (false) := by rule
theorem rule268 : ((2147483647#32).saddOverflow 2147483647#32) = (true) := by rule
theorem rule269 : ((2147483647#32).ssubOverflow 2147483647#32) = (false) := by rule
theorem rule270 : ((2147483647#32).smulOverflow 2147483647#32) = (true) := by rule
theorem rule271 : ((2147483647#32).sdivOverflow 2147483647#32) = (false) := by rule
theorem rule272 : ((2147483647#32).uaddOverflow 2147483647#32) = (false) := by rule
theorem rule273 : ((2147483647#32).usubOverflow 2147483647#32) = (false) := by rule
theorem rule274 : ((2147483647#32).umulOverflow 2147483647#32) = (true) := by rule
theorem rule275 : (~~~2147483647#32) = (2147483648#32) := by rule
theorem rule276 : (-2147483647#32) = (2147483649#32) := by rule
theorem rule277 : (2147483647#32 <<< 1#32) = (4294967294#32) := by rule
theorem rule278 : ((2147483647#32).sshiftRight' 1#32) = (1073741823#32) := by rule
theorem rule279 : (2147483647#32 >>> 1#32) = (1073741823#32) := by rule
theorem rule280 : (2147483647#32 <<< 31#32) = (2147483648#32) := by rule
theorem rule281 : ((2147483647#32).sshiftRight' 31#32) = (0#32) := by rule
theorem rule282 : (2147483647#32 >>> 31#32) = (0#32) := by rule
theorem rule283 : (7#32 + 4294967294#32) = (5#32) := by rule
theorem rule284 : (7#32 - 4294967294#32) = (9#32) := by rule
theorem rule285 : (7#32 * 4294967294#32) = (4294967282#32) := by rule
theorem rule286 : ((7#32).sdiv 4294967294#32) = (4294967293#32) := by rule
theorem rule287 : (7#32 / 4294967294#32) = (0#32) := by rule
theorem rule288 : ((7#32).srem 4294967294#32) = (1#32) := by rule
theorem rule289 : (7#32 % 4294967294#32) = (7#32) := by rule
theorem rule290 : (7#32 &&& 4294967294#32) = (6#32) := by rule
theorem rule291 : (7#32 ||| 4294967294#32) = (4294967295#32) := by rule
theorem rule292 : (7#32 ^^^ 4294967294#32) = (4294967289#32) := by rule
theorem rule293 : ((7#32).slt 4294967294#32) = (false) := by rule
theorem rule294 : ((7#32).ult 4294967294#32) = (true) := by rule
theorem rule295 : ((7#32).saddOverflow 4294967294#32) = (false) := by rule
theorem rule296 : ((7#32).ssubOverflow 4294967294#32) = (false) := by rule
theorem rule297 : ((7#32).smulOverflow 4294967294#32) = (false) := by rule
theorem rule298 : ((7#32).sdivOverflow 4294967294#32) = (false) := by rule
theorem rule299 : ((7#32).uaddOverflow 4294967294#32) = (true) := by rule
theorem rule300 : ((7#32).usubOverflow 4294967294#32) = (true) := by rule
theorem rule301 : ((7#32).umulOverflow 4294967294#32) = (true) := by rule
theorem rule302 : (~~~7#32) = (4294967288#32) := by rule
theorem rule303 : (-7#32) = (4294967289#32) := by rule
theorem rule304 : (7#32 <<< 1#32) = (14#32) := by rule
theorem rule305 : ((7#32).sshiftRight' 1#32) = (3#32) := by rule
theorem rule306 : (7#32 >>> 1#32) = (3#32) := by rule
theorem rule307 : (7#32 <<< 31#32) = (2147483648#32) := by rule
theorem rule308 : ((7#32).sshiftRight' 31#32) = (0#32) := by rule
theorem rule309 : (7#32 >>> 31#32) = (0#32) := by rule
theorem rule310 : (9223372036854775808#64 + 18446744073709551615#64) = (9223372036854775807#64) := by rule
theorem rule311 : (9223372036854775808#64 - 18446744073709551615#64) = (9223372036854775809#64) := by rule
theorem rule312 : (9223372036854775808#64 * 18446744073709551615#64) = (9223372036854775808#64) := by rule
theorem rule313 : ((9223372036854775808#64).sdiv 18446744073709551615#64) = (9223372036854775808#64) := by rule
theorem rule314 : (9223372036854775808#64 / 18446744073709551615#64) = (0#64) := by rule
theorem rule315 : ((9223372036854775808#64).srem 18446744073709551615#64) = (0#64) := by rule
theorem rule316 : (9223372036854775808#64 % 18446744073709551615#64) = (9223372036854775808#64) := by rule
theorem rule317 : (9223372036854775808#64 &&& 18446744073709551615#64) = (9223372036854775808#64) := by rule
theorem rule318 : (9223372036854775808#64 ||| 18446744073709551615#64) = (18446744073709551615#64) := by rule
theorem rule319 : (9223372036854775808#64 ^^^ 18446744073709551615#64) = (9223372036854775807#64) := by rule
theorem rule320 : ((9223372036854775808#64).slt 18446744073709551615#64) = (true) := by rule
theorem rule321 : ((9223372036854775808#64).ult 18446744073709551615#64) = (true) := by rule
theorem rule322 : ((9223372036854775808#64).saddOverflow 18446744073709551615#64) = (true) := by rule
theorem rule323 : ((9223372036854775808#64).ssubOverflow 18446744073709551615#64) = (false) := by rule
theorem rule324 : ((9223372036854775808#64).smulOverflow 18446744073709551615#64) = (true) := by rule
theorem rule325 : ((9223372036854775808#64).sdivOverflow 18446744073709551615#64) = (true) := by rule
theorem rule326 : ((9223372036854775808#64).uaddOverflow 18446744073709551615#64) = (true) := by rule
theorem rule327 : ((9223372036854775808#64).usubOverflow 18446744073709551615#64) = (true) := by rule
theorem rule328 : ((9223372036854775808#64).umulOverflow 18446744073709551615#64) = (true) := by rule
theorem rule329 : (~~~9223372036854775808#64) = (9223372036854775807#64) := by rule
theorem rule330 : (-9223372036854775808#64) = (9223372036854775808#64) := by rule
theorem rule331 : (9223372036854775808#64 <<< 1#32) = (0#64) := by rule
theorem rule332 : ((9223372036854775808#64).sshiftRight' 1#32) = (13835058055282163712#64) := by rule
theorem rule333 : (9223372036854775808#64 >>> 1#32) = (4611686018427387904#64) := by rule
theorem rule334 : (9223372036854775808#64 <<< 63#32) = (0#64) := by rule
theorem rule335 : ((9223372036854775808#64).sshiftRight' 63#32) = (18446744073709551615#64) := by rule
theorem rule336 : (9223372036854775808#64 >>> 63#32) = (1#64) := by rule
theorem rule337 : (18446744073709551609#64 + 3#64) = (18446744073709551612#64) := by rule
theorem rule338 : (18446744073709551609#64 - 3#64) = (18446744073709551606#64) := by rule
theorem rule339 : (18446744073709551609#64 * 3#64) = (18446744073709551595#64) := by rule
theorem rule340 : ((18446744073709551609#64).sdiv 3#64) = (18446744073709551614#64) := by rule
theorem rule341 : (18446744073709551609#64 / 3#64) = (6148914691236517203#64) := by rule
theorem rule342 : ((18446744073709551609#64).srem 3#64) = (18446744073709551615#64) := by rule
theorem rule343 : (18446744073709551609#64 % 3#64) = (0#64) := by rule
theorem rule344 : (18446744073709551609#64 &&& 3#64) = (1#64) := by rule
theorem rule345 : (18446744073709551609#64 ||| 3#64) = (18446744073709551611#64) := by rule
theorem rule346 : (18446744073709551609#64 ^^^ 3#64) = (18446744073709551610#64) := by rule
theorem rule347 : ((18446744073709551609#64).slt 3#64) = (true) := by rule
theorem rule348 : ((18446744073709551609#64).ult 3#64) = (false) := by rule
theorem rule349 : ((18446744073709551609#64).saddOverflow 3#64) = (false) := by rule
theorem rule350 : ((18446744073709551609#64).ssubOverflow 3#64) = (false) := by rule
theorem rule351 : ((18446744073709551609#64).smulOverflow 3#64) = (false) := by rule
theorem rule352 : ((18446744073709551609#64).sdivOverflow 3#64) = (false) := by rule
theorem rule353 : ((18446744073709551609#64).uaddOverflow 3#64) = (false) := by rule
theorem rule354 : ((18446744073709551609#64).usubOverflow 3#64) = (false) := by rule
theorem rule355 : ((18446744073709551609#64).umulOverflow 3#64) = (true) := by rule
theorem rule356 : (~~~18446744073709551609#64) = (6#64) := by rule
theorem rule357 : (-18446744073709551609#64) = (7#64) := by rule
theorem rule358 : (18446744073709551609#64 <<< 1#32) = (18446744073709551602#64) := by rule
theorem rule359 : ((18446744073709551609#64).sshiftRight' 1#32) = (18446744073709551612#64) := by rule
theorem rule360 : (18446744073709551609#64 >>> 1#32) = (9223372036854775804#64) := by rule
theorem rule361 : (18446744073709551609#64 <<< 63#32) = (9223372036854775808#64) := by rule
theorem rule362 : ((18446744073709551609#64).sshiftRight' 63#32) = (18446744073709551615#64) := by rule
theorem rule363 : (18446744073709551609#64 >>> 63#32) = (1#64) := by rule
theorem rule364 : (9223372036854775807#64 + 9223372036854775807#64) = (18446744073709551614#64) := by rule
theorem rule365 : (9223372036854775807#64 - 9223372036854775807#64) = (0#64) := by rule
theorem rule366 : (9223372036854775807#64 * 9223372036854775807#64) = (1#64) := by rule
theorem rule367 : ((9223372036854775807#64).sdiv 9223372036854775807#64) = (1#64) := by rule
theorem rule368 : (9223372036854775807#64 / 9223372036854775807#64) = (1#64) := by rule
theorem rule369 : ((9223372036854775807#64).srem 9223372036854775807#64) = (0#64) := by rule
theorem rule370 : (9223372036854775807#64 % 9223372036854775807#64) = (0#64) := by rule
theorem rule371 : (9223372036854775807#64 &&& 9223372036854775807#64) = (9223372036854775807#64) := by rule
theorem rule372 : (9223372036854775807#64 ||| 9223372036854775807#64) = (9223372036854775807#64) := by rule
theorem rule373 : (9223372036854775807#64 ^^^ 9223372036854775807#64) = (0#64) := by rule
theorem rule374 : ((9223372036854775807#64).slt 9223372036854775807#64) = (false) := by rule
theorem rule375 : ((9223372036854775807#64).ult 9223372036854775807#64) = (false) := by rule
theorem rule376 : ((9223372036854775807#64).saddOverflow 9223372036854775807#64) = (true) := by rule
theorem rule377 : ((9223372036854775807#64).ssubOverflow 9223372036854775807#64) = (false) := by rule
theorem rule378 : ((9223372036854775807#64).smulOverflow 9223372036854775807#64) = (true) := by rule
theorem rule379 : ((9223372036854775807#64).sdivOverflow 9223372036854775807#64) = (false) := by rule
theorem rule380 : ((9223372036854775807#64).uaddOverflow 9223372036854775807#64) = (false) := by rule
theorem rule381 : ((9223372036854775807#64).usubOverflow 9223372036854775807#64) = (false) := by rule
theorem rule382 : ((9223372036854775807#64).umulOverflow 9223372036854775807#64) = (true) := by rule
theorem rule383 : (~~~9223372036854775807#64) = (9223372036854775808#64) := by rule
theorem rule384 : (-9223372036854775807#64) = (9223372036854775809#64) := by rule
theorem rule385 : (9223372036854775807#64 <<< 1#32) = (18446744073709551614#64) := by rule
theorem rule386 : ((9223372036854775807#64).sshiftRight' 1#32) = (4611686018427387903#64) := by rule
theorem rule387 : (9223372036854775807#64 >>> 1#32) = (4611686018427387903#64) := by rule
theorem rule388 : (9223372036854775807#64 <<< 63#32) = (9223372036854775808#64) := by rule
theorem rule389 : ((9223372036854775807#64).sshiftRight' 63#32) = (0#64) := by rule
theorem rule390 : (9223372036854775807#64 >>> 63#32) = (0#64) := by rule
theorem rule391 : (7#64 + 18446744073709551614#64) = (5#64) := by rule
theorem rule392 : (7#64 - 18446744073709551614#64) = (9#64) := by rule
theorem rule393 : (7#64 * 18446744073709551614#64) = (18446744073709551602#64) := by rule
theorem rule394 : ((7#64).sdiv 18446744073709551614#64) = (18446744073709551613#64) := by rule
theorem rule395 : (7#64 / 18446744073709551614#64) = (0#64) := by rule
theorem rule396 : ((7#64).srem 18446744073709551614#64) = (1#64) := by rule
theorem rule397 : (7#64 % 18446744073709551614#64) = (7#64) := by rule
theorem rule398 : (7#64 &&& 18446744073709551614#64) = (6#64) := by rule
theorem rule399 : (7#64 ||| 18446744073709551614#64) = (18446744073709551615#64) := by rule
theorem rule400 : (7#64 ^^^ 18446744073709551614#64) = (18446744073709551609#64) := by rule
theorem rule401 : ((7#64).slt 18446744073709551614#64) = (false) := by rule
theorem rule402 : ((7#64).ult 18446744073709551614#64) = (true) := by rule
theorem rule403 : ((7#64).saddOverflow 18446744073709551614#64) = (false) := by rule
theorem rule404 : ((7#64).ssubOverflow 18446744073709551614#64) = (false) := by rule
theorem rule405 : ((7#64).smulOverflow 18446744073709551614#64) = (false) := by rule
theorem rule406 : ((7#64).sdivOverflow 18446744073709551614#64) = (false) := by rule
theorem rule407 : ((7#64).uaddOverflow 18446744073709551614#64) = (true) := by rule
theorem rule408 : ((7#64).usubOverflow 18446744073709551614#64) = (true) := by rule
theorem rule409 : ((7#64).umulOverflow 18446744073709551614#64) = (true) := by rule
theorem rule410 : (~~~7#64) = (18446744073709551608#64) := by rule
theorem rule411 : (-7#64) = (18446744073709551609#64) := by rule
theorem rule412 : (7#64 <<< 1#32) = (14#64) := by rule
theorem rule413 : ((7#64).sshiftRight' 1#32) = (3#64) := by rule
theorem rule414 : (7#64 >>> 1#32) = (3#64) := by rule
theorem rule415 : (7#64 <<< 63#32) = (9223372036854775808#64) := by rule
theorem rule416 : ((7#64).sshiftRight' 63#32) = (0#64) := by rule
theorem rule417 : (7#64 >>> 63#32) = (0#64) := by rule
theorem rule418 : (BitVec.ofNat 32 (#[5#32, 6#32, 7#32]).size) = (3#32) := by rule
theorem rule419 : (Array.replicate (5#32).toNat 0#32) = (#[0#32, 0#32, 0#32, 0#32, 0#32]) := by rule
theorem rule420 : (decide ((0#32).toNat < (#[5#32, 6#32, 7#32]).size)) = (true) := by rule
theorem rule421 : ((#[5#32, 6#32, 7#32]).getD (0#32).toNat 0#32) = (5#32) := by rule
theorem rule422 : ((#[5#32, 6#32, 7#32]).setIfInBounds (0#32).toNat 5#32) = (#[5#32, 6#32, 7#32]) := by rule
theorem rule423 : (decide ((2#32).toNat < (#[5#32, 6#32, 7#32]).size)) = (true) := by rule
theorem rule424 : ((#[5#32, 6#32, 7#32]).getD (2#32).toNat 0#32) = (7#32) := by rule
theorem rule425 : ((#[5#32, 6#32, 7#32]).setIfInBounds (2#32).toNat 5#32) = (#[5#32, 6#32, 5#32]) := by rule
theorem rule426 : (decide ((3#32).toNat < (#[5#32, 6#32, 7#32]).size)) = (false) := by rule
theorem rule427 : ((#[5#32, 6#32, 7#32]).getD (3#32).toNat 0#32) = (0#32) := by rule
theorem rule428 : ((#[5#32, 6#32, 7#32]).setIfInBounds (3#32).toNat 5#32) = (#[5#32, 6#32, 7#32]) := by rule
theorem rule429 : (decide ((4294967295#32).toNat < (#[5#32, 6#32, 7#32]).size)) = (false) := by rule
theorem rule430 : ((#[5#32, 6#32, 7#32]).getD (4294967295#32).toNat 0#32) = (0#32) := by rule
theorem rule431 : ((#[5#32, 6#32, 7#32]).setIfInBounds (4294967295#32).toNat 5#32) = (#[5#32, 6#32, 7#32]) := by rule
theorem rule432 (x : BitVec 8) : ((x.signExtend 16).setWidth 8) = (x) := by rule
theorem rule433 (x : BitVec 8) : ((x.setWidth 16).setWidth 8) = (x) := by rule
theorem rule434 (x : BitVec 8) : ((x.signExtend 32).setWidth 8) = (x) := by rule
theorem rule435 (x : BitVec 8) : ((x.setWidth 32).setWidth 8) = (x) := by rule
theorem rule436 (x : BitVec 8) : ((x.signExtend 64).setWidth 8) = (x) := by rule
theorem rule437 (x : BitVec 8) : ((x.setWidth 64).setWidth 8) = (x) := by rule
theorem rule438 (x : BitVec 8) : ((x.signExtend 128).setWidth 8) = (x) := by rule
theorem rule439 (x : BitVec 8) : ((x.setWidth 128).setWidth 8) = (x) := by rule
theorem rule440 (x : BitVec 8) : (decide (x = x)) = (true) := by rule
theorem rule441 (x : BitVec 8) : (decide (3#8 = x)) = (decide (x = 3#8)) := by rule
theorem rule442 : (decide (3#8 = 5#8)) = (false) := by rule
theorem rule443 (p : Bool) (x : BitVec 8) : (if p then x
else x) = (x) := by rule
theorem rule444 (x : BitVec 8) (y : BitVec 8) : (if true then x
else y) = (x) := by rule
theorem rule445 (x : BitVec 8) (y : BitVec 8) : (if false then x
else y) = (y) := by rule
theorem rule446 (p : Bool) (x : BitVec 8) (y : BitVec 8) : (if !p then x
else y) = (if p then y
else x) := by rule
theorem rule447 (x : BitVec 16) : ((x.signExtend 32).setWidth 8) = (x.setWidth 8) := by rule
theorem rule448 (x : BitVec 16) : ((x.setWidth 32).setWidth 8) = (x.setWidth 8) := by rule
theorem rule449 (x : BitVec 16) : ((x.signExtend 32).setWidth 16) = (x) := by rule
theorem rule450 (x : BitVec 16) : ((x.setWidth 32).setWidth 16) = (x) := by rule
theorem rule451 (x : BitVec 16) : ((x.signExtend 64).setWidth 8) = (x.setWidth 8) := by rule
theorem rule452 (x : BitVec 16) : ((x.setWidth 64).setWidth 8) = (x.setWidth 8) := by rule
theorem rule453 (x : BitVec 16) : ((x.signExtend 64).setWidth 16) = (x) := by rule
theorem rule454 (x : BitVec 16) : ((x.setWidth 64).setWidth 16) = (x) := by rule
theorem rule455 (x : BitVec 16) : ((x.signExtend 128).setWidth 8) = (x.setWidth 8) := by rule
theorem rule456 (x : BitVec 16) : ((x.setWidth 128).setWidth 8) = (x.setWidth 8) := by rule
theorem rule457 (x : BitVec 16) : ((x.signExtend 128).setWidth 16) = (x) := by rule
theorem rule458 (x : BitVec 16) : ((x.setWidth 128).setWidth 16) = (x) := by rule
theorem rule459 (p : Bool) (x : BitVec 16) (y : BitVec 16) : ((if p then x
 else y).setWidth 8) = (if p then x.setWidth 8
else y.setWidth 8) := by rule
theorem rule460 (x : BitVec 16) : (decide (x = x)) = (true) := by rule
theorem rule461 (x : BitVec 16) : (decide (3#16 = x)) = (decide (x = 3#16)) := by rule
theorem rule462 : (decide (3#16 = 5#16)) = (false) := by rule
theorem rule463 (p : Bool) (x : BitVec 16) : (if p then x
else x) = (x) := by rule
theorem rule464 (x : BitVec 16) (y : BitVec 16) : (if true then x
else y) = (x) := by rule
theorem rule465 (x : BitVec 16) (y : BitVec 16) : (if false then x
else y) = (y) := by rule
theorem rule466 (p : Bool) (x : BitVec 16) (y : BitVec 16) : (if !p then x
else y) = (if p then y
else x) := by rule
theorem rule467 (x : BitVec 32) : ((x.setWidth 16).setWidth 8) = (x.setWidth 8) := by rule
theorem rule468 (x : BitVec 32) : ((x.signExtend 64).setWidth 8) = (x.setWidth 8) := by rule
theorem rule469 (x : BitVec 32) : ((x.setWidth 64).setWidth 8) = (x.setWidth 8) := by rule
theorem rule470 (x : BitVec 32) : ((x.signExtend 64).setWidth 16) = (x.setWidth 16) := by rule
theorem rule471 (x : BitVec 32) : ((x.setWidth 64).setWidth 16) = (x.setWidth 16) := by rule
theorem rule472 (x : BitVec 32) : ((x.signExtend 64).setWidth 32) = (x) := by rule
theorem rule473 (x : BitVec 32) : ((x.setWidth 64).setWidth 32) = (x) := by rule
theorem rule474 (x : BitVec 32) : ((x.signExtend 128).setWidth 8) = (x.setWidth 8) := by rule
theorem rule475 (x : BitVec 32) : ((x.setWidth 128).setWidth 8) = (x.setWidth 8) := by rule
theorem rule476 (x : BitVec 32) : ((x.signExtend 128).setWidth 16) = (x.setWidth 16) := by rule
theorem rule477 (x : BitVec 32) : ((x.setWidth 128).setWidth 16) = (x.setWidth 16) := by rule
theorem rule478 (x : BitVec 32) : ((x.signExtend 128).setWidth 32) = (x) := by rule
theorem rule479 (x : BitVec 32) : ((x.setWidth 128).setWidth 32) = (x) := by rule
theorem rule480 (p : Bool) (x : BitVec 32) (y : BitVec 32) : ((if p then x
 else y).setWidth 8) = (if p then x.setWidth 8
else y.setWidth 8) := by rule
theorem rule481 (p : Bool) (x : BitVec 32) (y : BitVec 32) : ((if p then x
 else y).setWidth 16) = (if p then x.setWidth 16
else y.setWidth 16) := by rule
theorem rule482 (x : BitVec 32) : (decide (x = x)) = (true) := by rule
theorem rule483 (x : BitVec 32) : (decide (3#32 = x)) = (decide (x = 3#32)) := by rule
theorem rule484 : (decide (3#32 = 5#32)) = (false) := by rule
theorem rule485 (p : Bool) (x : BitVec 32) : (if p then x
else x) = (x) := by rule
theorem rule486 (x : BitVec 32) (y : BitVec 32) : (if true then x
else y) = (x) := by rule
theorem rule487 (x : BitVec 32) (y : BitVec 32) : (if false then x
else y) = (y) := by rule
theorem rule488 (p : Bool) (x : BitVec 32) (y : BitVec 32) : (if !p then x
else y) = (if p then y
else x) := by rule
theorem rule489 (x : BitVec 64) : ((x.setWidth 16).setWidth 8) = (x.setWidth 8) := by rule
theorem rule490 (x : BitVec 64) : ((x.setWidth 32).setWidth 8) = (x.setWidth 8) := by rule
theorem rule491 (x : BitVec 64) : ((x.setWidth 32).setWidth 16) = (x.setWidth 16) := by rule
theorem rule492 (x : BitVec 64) : ((x.signExtend 128).setWidth 8) = (x.setWidth 8) := by rule
theorem rule493 (x : BitVec 64) : ((x.setWidth 128).setWidth 8) = (x.setWidth 8) := by rule
theorem rule494 (x : BitVec 64) : ((x.signExtend 128).setWidth 16) = (x.setWidth 16) := by rule
theorem rule495 (x : BitVec 64) : ((x.setWidth 128).setWidth 16) = (x.setWidth 16) := by rule
theorem rule496 (x : BitVec 64) : ((x.signExtend 128).setWidth 32) = (x.setWidth 32) := by rule
theorem rule497 (x : BitVec 64) : ((x.setWidth 128).setWidth 32) = (x.setWidth 32) := by rule
theorem rule498 (x : BitVec 64) : ((x.signExtend 128).setWidth 64) = (x) := by rule
theorem rule499 (x : BitVec 64) : ((x.setWidth 128).setWidth 64) = (x) := by rule
theorem rule500 (p : Bool) (x : BitVec 64) (y : BitVec 64) : ((if p then x
 else y).setWidth 8) = (if p then x.setWidth 8
else y.setWidth 8) := by rule
theorem rule501 (p : Bool) (x : BitVec 64) (y : BitVec 64) : ((if p then x
 else y).setWidth 16) = (if p then x.setWidth 16
else y.setWidth 16) := by rule
theorem rule502 (p : Bool) (x : BitVec 64) (y : BitVec 64) : ((if p then x
 else y).setWidth 32) = (if p then x.setWidth 32
else y.setWidth 32) := by rule
theorem rule503 (x : BitVec 64) : (decide (x = x)) = (true) := by rule
theorem rule504 (x : BitVec 64) : (decide (3#64 = x)) = (decide (x = 3#64)) := by rule
theorem rule505 : (decide (3#64 = 5#64)) = (false) := by rule
theorem rule506 (p : Bool) (x : BitVec 64) : (if p then x
else x) = (x) := by rule
theorem rule507 (x : BitVec 64) (y : BitVec 64) : (if true then x
else y) = (x) := by rule
theorem rule508 (x : BitVec 64) (y : BitVec 64) : (if false then x
else y) = (y) := by rule
theorem rule509 (p : Bool) (x : BitVec 64) (y : BitVec 64) : (if !p then x
else y) = (if p then y
else x) := by rule
theorem rule510 (x : BitVec 128) : ((x.setWidth 16).setWidth 8) = (x.setWidth 8) := by rule
theorem rule511 (x : BitVec 128) : ((x.setWidth 32).setWidth 8) = (x.setWidth 8) := by rule
theorem rule512 (x : BitVec 128) : ((x.setWidth 32).setWidth 16) = (x.setWidth 16) := by rule
theorem rule513 (x : BitVec 128) : ((x.setWidth 64).setWidth 8) = (x.setWidth 8) := by rule
theorem rule514 (x : BitVec 128) : ((x.setWidth 64).setWidth 16) = (x.setWidth 16) := by rule
theorem rule515 (x : BitVec 128) : ((x.setWidth 64).setWidth 32) = (x.setWidth 32) := by rule
theorem rule516 (p : Bool) (x : BitVec 128) (y : BitVec 128) : ((if p then x
 else y).setWidth 8) = (if p then x.setWidth 8
else y.setWidth 8) := by rule
theorem rule517 (p : Bool) (x : BitVec 128) (y : BitVec 128) : ((if p then x
 else y).setWidth 16) = (if p then x.setWidth 16
else y.setWidth 16) := by rule
theorem rule518 (p : Bool) (x : BitVec 128) (y : BitVec 128) : ((if p then x
 else y).setWidth 32) = (if p then x.setWidth 32
else y.setWidth 32) := by rule
theorem rule519 (p : Bool) (x : BitVec 128) (y : BitVec 128) : ((if p then x
 else y).setWidth 64) = (if p then x.setWidth 64
else y.setWidth 64) := by rule
theorem rule520 (x : BitVec 128) : (decide (x = x)) = (true) := by rule
theorem rule521 (x : BitVec 128) : (decide (3#128 = x)) = (decide (x = 3#128)) := by rule
theorem rule522 : (decide (3#128 = 5#128)) = (false) := by rule
theorem rule523 (p : Bool) (x : BitVec 128) : (if p then x
else x) = (x) := by rule
theorem rule524 (x : BitVec 128) (y : BitVec 128) : (if true then x
else y) = (x) := by rule
theorem rule525 (x : BitVec 128) (y : BitVec 128) : (if false then x
else y) = (y) := by rule
theorem rule526 (p : Bool) (x : BitVec 128) (y : BitVec 128) : (if !p then x
else y) = (if p then y
else x) := by rule
theorem rule527 (p : Bool) : (decide (p = true)) = (p) := by rule
theorem rule528 (p : Bool) : (decide (true = p)) = (p) := by rule
theorem rule529 (p : Bool) : (decide (p = false)) = (!p) := by rule
theorem rule530 (p : Bool) : (decide (false = p)) = (!p) := by rule
theorem rule531 : (!true) = (false) := by rule
theorem rule532 : (!false) = (true) := by rule
theorem rule533 (p : Bool) : (!(!p)) = (p) := by rule
theorem rule534 (p : Bool) : (true && p) = (p) := by rule
theorem rule535 (p : Bool) : (p && true) = (p) := by rule
theorem rule536 (p : Bool) : (false && p) = (false) := by rule
theorem rule537 (p : Bool) : (p && false) = (false) := by rule
theorem rule538 (p : Bool) (q : Bool) (r : Bool) : ((p && q) && r) = (p && (q && r)) := by rule
theorem rule539 (p : Bool) (q : Bool) : ((!p) && q) = (!(p || (!q))) := by rule
theorem rule540 (p : Bool) : (true || p) = (true) := by rule
theorem rule541 (p : Bool) : (p || true) = (true) := by rule
theorem rule542 (p : Bool) : (false || p) = (p) := by rule
theorem rule543 (p : Bool) : (p || false) = (p) := by rule
theorem rule544 (p : Bool) (q : Bool) (r : Bool) : ((p || q) || r) = (p || (q || r)) := by rule
theorem rule545 (p : Bool) (q : Bool) : ((!p) || q) = (!(p && (!q))) := by rule
theorem rule546 (p : Bool) (q : Bool) : (if p then q
else false) = (p && q) := by rule
theorem rule547 (p : Bool) (q : Bool) : (if p then true
else q) = (p || q) := by rule
theorem rule548 (p : Bool) (q : Bool) : (if p then false
else q) = (!(p || (!q))) := by rule
theorem rule549 (p : Bool) (q : Bool) : (if p then q
else true) = (!(p && (!q))) := by rule
theorem rule550 (p : Bool) : (!(decide ((if p then 1#32
           else 0#32) = 0#32))) = (p) := by rule
theorem rule551 (p : Bool) (q : Bool) : (decide ((if p then 1#32
         else 0#32) = (if q then 1#32
                       else 0#32))) = (decide (p = q)) := by rule
theorem rule552 (p : Bool) (q : Bool) : ((if p then 1#32
 else 0#32) &&& (if q then 1#32
                 else 0#32)) = (if p && q then 1#32
else 0#32) := by rule
theorem rule553 (p : Bool) (q : Bool) : ((if p then 1#32
 else 0#32) ||| (if q then 1#32
                 else 0#32)) = (if p || q then 1#32
else 0#32) := by rule
theorem rule554 (p : Bool) (q : Bool) : ((if p then 1#32
 else 0#32) ^^^ (if q then 1#32
                 else 0#32)) = (if p = q then 0#32
else 1#32) := by rule
theorem rule555 (p : Bool) (q : Bool) : (!(decide ((if p then
             if p then 1#32
             else 0#32
           else if q then 1#32
           else 0#32) = 0#32))) = (if p then p
else q) := by rule
theorem rule556 (x : BitVec 32) : ((0#32).ult x) = (!(decide (x = 0#32))) := by rule
theorem rule557 (x : BitVec 64) : ((0#64).ult x) = (!(decide (x = 0#64))) := by rule
theorem rule558 (x0 : BitVec 32) (x1 : Bool) : (({ A := x0, B := x1 } : Compiled.Rules.Both).A) = (x0) := by rule
theorem rule559 (x0 : BitVec 32) (x1 : Bool) : (({ A := x0, B := x1 } : Compiled.Rules.Both).B) = (x1) := by rule
theorem rule560 (s : Compiled.Rules.Both) : (Compiled.Rules.Both.mk s.A s.B) = (s) := by rule
theorem rule561 (p : Bool) (s : Compiled.Rules.Both) (t : Compiled.Rules.Both) : (if p then s
else t) = ({
  A := if p then s.A
       else t.A,
  B := if p then s.B
       else t.B }) := by rule
theorem rule562 (x0 : BitVec 32) (x1 : Bool) : (((x0, x1) : BitVec 32 × Bool).1) = (x0) := by rule
theorem rule563 (x0 : BitVec 32) (x1 : Bool) : (((x0, x1) : BitVec 32 × Bool).2) = (x1) := by rule
theorem rule564 (s : BitVec 32 × Bool) : ((s.1, s.2)) = (s) := by rule
theorem rule565 (p : Bool) (s : BitVec 32 × Bool) (t : BitVec 32 × Bool) : (if p then s
else t) = ((if p then s.1
 else t.1, if p then s.2
           else t.2)) := by rule
theorem rule566 (x0 : BitVec 8) (x1 : Compiled.Rules.Both) (x2 : Bool) : (((x0, x1, x2) : BitVec 8 × Compiled.Rules.Both × Bool).1) = (x0) := by rule
theorem rule567 (x0 : BitVec 8) (x1 : Compiled.Rules.Both) (x2 : Bool) : (((x0, x1, x2) : BitVec 8 × Compiled.Rules.Both × Bool).2.1) = (x1) := by rule
theorem rule568 (x0 : BitVec 8) (x1 : Compiled.Rules.Both) (x2 : Bool) : (((x0, x1, x2) : BitVec 8 × Compiled.Rules.Both × Bool).2.2) = (x2) := by rule
theorem rule569 (s : BitVec 8 × Compiled.Rules.Both × Bool) : ((s.1, s.2.1, s.2.2)) = (s) := by rule
theorem rule570 (p : Bool) (s : BitVec 8 × Compiled.Rules.Both × Bool) (t : BitVec 8 × Compiled.Rules.Both × Bool) : (if p then s
else t) = ((if p then s.1
 else t.1, {
  A := if p then s.2.1.A
       else t.2.1.A,
  B := if p then s.2.1.B
       else t.2.1.B }, if p then s.2.2
                       else t.2.2)) := by rule
theorem rule571 (a : Array (BitVec 32)) (i : BitVec 32) (e : BitVec 32) : (BitVec.ofNat 32 (a.setIfInBounds i.toNat e).size) = (BitVec.ofNat 32 a.size) := by rule
theorem rule572 (a : Array (BitVec 32)) (i : BitVec 32) (e : BitVec 32) (j : BitVec 32) : (BitVec.ofNat 32 ((a.setIfInBounds i.toNat e).setIfInBounds j.toNat e).size) = (BitVec.ofNat 32 a.size) := by rule
theorem rule573 (j : BitVec 32) (a : Array (BitVec 32)) (i : BitVec 32) (e : BitVec 32) : (decide (j.toNat < (a.setIfInBounds i.toNat e).size)) = (decide (j.toNat < a.size)) := by rule
theorem rule574 (i : BitVec 32) (a : Array (BitVec 32)) (e : BitVec 32) (j : BitVec 32) : (decide (i.toNat < ((a.setIfInBounds i.toNat e).setIfInBounds j.toNat e).size)) = (decide (i.toNat < a.size)) := by rule
theorem rule575 (a : Array Bool) (i : BitVec 32) (e : Bool) : (BitVec.ofNat 32 (a.setIfInBounds i.toNat e).size) = (BitVec.ofNat 32 a.size) := by rule
theorem rule576 (a : Array Bool) (i : BitVec 32) (e : Bool) (j : BitVec 32) : (BitVec.ofNat 32 ((a.setIfInBounds i.toNat e).setIfInBounds j.toNat e).size) = (BitVec.ofNat 32 a.size) := by rule
theorem rule577 (j : BitVec 32) (a : Array Bool) (i : BitVec 32) (e : Bool) : (decide (j.toNat < (a.setIfInBounds i.toNat e).size)) = (decide (j.toNat < a.size)) := by rule
theorem rule578 (i : BitVec 32) (a : Array Bool) (e : Bool) (j : BitVec 32) : (decide (i.toNat < ((a.setIfInBounds i.toNat e).setIfInBounds j.toNat e).size)) = (decide (i.toNat < a.size)) := by rule
theorem rule579 (a : Array Compiled.Rules.Both) (i : BitVec 32) (e : Compiled.Rules.Both) : (BitVec.ofNat 32 (a.setIfInBounds i.toNat e).size) = (BitVec.ofNat 32 a.size) := by rule
theorem rule580 (a : Array Compiled.Rules.Both) (i : BitVec 32) (e : Compiled.Rules.Both) (j : BitVec 32) : (BitVec.ofNat 32 ((a.setIfInBounds i.toNat e).setIfInBounds j.toNat e).size) = (BitVec.ofNat 32 a.size) := by rule
theorem rule581 (j : BitVec 32) (a : Array Compiled.Rules.Both) (i : BitVec 32) (e : Compiled.Rules.Both) : (decide (j.toNat < (a.setIfInBounds i.toNat e).size)) = (decide (j.toNat < a.size)) := by rule
theorem rule582 (i : BitVec 32) (a : Array Compiled.Rules.Both) (e : Compiled.Rules.Both) (j : BitVec 32) : (decide (i.toNat < ((a.setIfInBounds i.toNat e).setIfInBounds j.toNat e).size)) = (decide (i.toNat < a.size)) := by rule
theorem rule583 : (Dotnet.Text.null.isNull) = (true) := by rule
theorem rule584 : ((Dotnet.Text.of #[] /- "" -/).isNull) = (false) := by rule
theorem rule585 : ((Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/).isNull) = (false) := by rule
theorem rule586 (u : Array (BitVec 16)) : ((Dotnet.Text.of u).isNull) = (false) := by rule
theorem rule587 (u : Array (BitVec 16)) : ((Dotnet.Text.of u).units) = (u) := by rule
theorem rule588 (t : Dotnet.Text) : (decide (t = t)) = (true) := by rule
theorem rule589 (t : Dotnet.Text) : (decide (Dotnet.Text.null = t)) = (t.isNull) := by rule
theorem rule590 (t : Dotnet.Text) : (decide (Dotnet.Text.of #[] /- "" -/ = t)) = (decide (t = Dotnet.Text.of #[] /- "" -/)) := by rule
theorem rule591 (t : Dotnet.Text) : (decide (Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/ = t)) = (decide (t = Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/)) := by rule
theorem rule592 (t : Dotnet.Text) : (decide (t = Dotnet.Text.null)) = (t.isNull) := by rule
theorem rule593 : (decide (Dotnet.Text.null = Dotnet.Text.of #[] /- "" -/)) = (false) := by rule
theorem rule594 : (decide (Dotnet.Text.of #[] /- "" -/ = Dotnet.Text.null)) = (false) := by rule
theorem rule595 : (decide (Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/ = Dotnet.Text.of #[101#16, 117#16, 55357#16] /- "eu\ud83d" -/)) = (false) := by rule
theorem rule596 : (decide (Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/ = Dotnet.Text.of #[] /- "" -/)) = (false) := by rule
theorem rule597 : (decide (Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/ = Dotnet.Text.of #[101#16, 117#16, 114#16] /- "eur" -/)) = (true) := by rule
theorem rule598 : (Dotnet.Text.null.units) = (#[]) := by rule
theorem rule599 : ((Dotnet.Text.of #[] /- "" -/).units) = (#[]) := by rule
theorem rule600 : ((Dotnet.Text.of #[101#16, 117#16, 55357#16] /- "eu\ud83d" -/).units) = (#[101#16, 117#16, 55357#16]) := by rule
theorem rule601 : (Dotnet.Text.of #[]) = (Dotnet.Text.of #[] /- "" -/) := by rule
theorem rule602 : (Dotnet.Text.of #[101#16, 117#16, 55357#16]) = (Dotnet.Text.of #[101#16, 117#16, 55357#16] /- "eu\ud83d" -/) := by rule
theorem rule603 : ((Option.none : Option (Array (BitVec 32))).isNone) = (true) := by rule
theorem rule604 (a : Array (BitVec 32)) : ((Option.some a).isNone) = (false) := by rule
theorem rule605 (a : Array (BitVec 32)) : ((Option.some a).getD #[]) = (a) := by rule
theorem rule606 : ((Option.none : Option (Array (BitVec 32))).getD #[]) = (#[]) := by rule
theorem rule607 (p : Bool) (o : Option (Array (BitVec 32))) : ((if p then Option.none
 else o).isNone) = (p || o.isNone) := by rule
theorem rule608 (p : Bool) (a : Array (BitVec 32)) (o : Option (Array (BitVec 32))) : ((if p then Option.some a
 else o).isNone) = (!(p || (!o.isNone))) := by rule
theorem rule609 (p : Bool) (o : Option (Array (BitVec 32))) : ((if p then o
 else Option.none).isNone) = (!(p && (!o.isNone))) := by rule
theorem rule610 (p : Bool) (o : Option (Array (BitVec 32))) (a : Array (BitVec 32)) : ((if p then o
 else Option.some a).isNone) = (p && o.isNone) := by rule
theorem rule611 (p : Bool) (a : Array (BitVec 32)) : ((if p then Option.none
 else Option.some a).isNone) = (p) := by rule
theorem rule612 (o : Option (Array (BitVec 32))) : (if o.isNone then Option.none
else Option.some (o.getD #[])) = (o) := by rule
theorem rule613 (o : Option (Array (BitVec 32))) (a : Array (BitVec 32)) : (if o.isNone then Option.some a
else o) = (Option.some (if o.isNone then a
             else o.getD #[])) := by rule
theorem rule614 : (BitVec.ofNat 32 (#[] : Array (BitVec 32)).size) = (0#32) := by rule
theorem rule615 (n : BitVec 32) : (BitVec.ofNat 32 (Array.replicate n.toNat 0#32).size) = (n) := by rule
theorem rule616 (i : BitVec 32) (n : BitVec 32) : (decide (i.toNat < (Array.replicate n.toNat 0#32).size)) = (i.ult n) := in_new
theorem rule617 (b : Array (BitVec 32)) (i : BitVec 32) (a : Array (BitVec 32)) (j : BitVec 32) (n : BitVec 32) (h : (!((BitVec.ofNat 32 b.size).ult i || ((BitVec.ofNat 32 b.size - i).ult n || ((BitVec.ofNat 32 a.size).ult j || (BitVec.ofNat 32 a.size - j).ult n)))) = true) : (BitVec.ofNat 32 (Dotnet.copy b i.toNat a j.toNat n.toNat).size) = (BitVec.ofNat 32 a.size) := congrArg (BitVec.ofNat 32) (size_of_copy h)
theorem rule618 (m : BitVec 32) (b : Array (BitVec 32)) (i : BitVec 32) (a : Array (BitVec 32)) (j : BitVec 32) (n : BitVec 32) (h : (!((BitVec.ofNat 32 b.size).ult i || ((BitVec.ofNat 32 b.size - i).ult n || ((BitVec.ofNat 32 a.size).ult j || (BitVec.ofNat 32 a.size - j).ult n)))) = true) : (decide (m.toNat < (Dotnet.copy b i.toNat a j.toNat n.toNat).size)) = (decide (m.toNat < a.size)) := congrArg (fun size => decide (m.toNat < size)) (size_of_copy h)
theorem rule619 (i : BitVec 32) : (i + 0#32) = (i) := by rule
theorem rule620 (i : BitVec 32) : (0#32 + i) = (i) := by rule
theorem rule621 : (5#32 + 7#32) = (12#32) := by rule
theorem rule622 (a : Array (BitVec 32)) (s : BitVec 32) (n : BitVec 32) (h : (!((BitVec.ofNat 32 a.size).ult s || (BitVec.ofNat 32 a.size - s).ult n)) = true) : (Dotnet.copy (Dotnet.copy a s.toNat (Array.replicate n.toNat 0#32) (0#32).toNat n.toNat) (0#32).toNat a s.toNat n.toNat) = (a) := put_part_back h
theorem rule623 (a : Array (BitVec 32)) (s : BitVec 32) (n : BitVec 32) (i : BitVec 32) (e : BitVec 32) (h : (!((BitVec.ofNat 32 a.size).ult s || ((BitVec.ofNat 32 a.size - s).ult n || (!(i.ult n))))) = true) : (Dotnet.copy ((Dotnet.copy a s.toNat (Array.replicate n.toNat 0#32) (0#32).toNat n.toNat).setIfInBounds i.toNat e) (0#32).toNat a s.toNat n.toNat) = (a.setIfInBounds (s + i).toNat e) := put_element_back h
theorem rule624 (b : Array (BitVec 32)) (i : BitVec 32) (a : Array (BitVec 32)) (s : BitVec 32) (n : BitVec 32) (j : BitVec 32) (m : BitVec 32) (h : (!((BitVec.ofNat 32 a.size).ult s || ((BitVec.ofNat 32 a.size - s).ult n || ((BitVec.ofNat 32 b.size).ult i || ((BitVec.ofNat 32 b.size - i).ult m || (n.ult j || (n - j).ult m)))))) = true) : (Dotnet.copy (Dotnet.copy b i.toNat (Dotnet.copy a s.toNat (Array.replicate n.toNat 0#32) (0#32).toNat n.toNat) j.toNat m.toNat) (0#32).toNat a s.toNat n.toNat) = (Dotnet.copy b i.toNat a (s + j).toNat m.toNat) := put_copy_back h
theorem rule625 (p : Bool) (a : Array (BitVec 32)) (s : BitVec 32) (n : BitVec 32) (i : BitVec 32) (e : BitVec 32) (h : (!((BitVec.ofNat 32 a.size).ult s || ((BitVec.ofNat 32 a.size - s).ult n || (!(i.ult n))))) = true) : (Dotnet.copy (if p then (Dotnet.copy a s.toNat (Array.replicate n.toNat 0#32) (0#32).toNat n.toNat).setIfInBounds i.toNat e
             else Dotnet.copy a s.toNat (Array.replicate n.toNat 0#32) (0#32).toNat n.toNat) (0#32).toNat a s.toNat n.toNat) = (if p then a.setIfInBounds (s + i).toNat e
else a) := put_choice_back h
