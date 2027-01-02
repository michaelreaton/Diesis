-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

/-!
What the models of compiled C# methods are written with. Written by diesis; a change here is noticed
by every test that rests on it.
-/

namespace Dotnet

/-- The type of an exception. Its text and its other values are not part of a model. -/
inductive Exn where
  | overflow
  | divideByZero
  | indexOutOfRange
  | nullReference
  | argument
  | argumentNull
  | argumentOutOfRange
  | invalidOperation
  | notSupported
  | notImplemented
  | format
  | invalidCast
  /-- Any other type: the letters of its full name, read as one number. -/
  | other (name : Nat)
  deriving DecidableEq, Repr

/-- How a call ends. -/
inductive Outcome (α : Type) where
  /-- It returns a value. -/
  | value (result : α)
  /-- It throws an exception. -/
  | throws (exception : Exn)
  /-- It did not end within the steps that it was given. -/
  | unfinished
  deriving DecidableEq, Repr

namespace Outcome

/-- Goes on with the value. Without one, this is the end. -/
def bind {α β : Type} (first : Outcome α) (next : α → Outcome β) : Outcome β :=
  match first with
  | .value a => next a
  | .throws e => .throws e
  | .unfinished => .unfinished

@[simp] theorem value_bind {α β : Type} (a : α) (next : α → Outcome β) : (value a).bind next = next a := rfl
@[simp] theorem throws_bind {α β : Type} (e : Exn) (next : α → Outcome β) : (throws e).bind next = .throws e := rfl
@[simp] theorem unfinished_bind {α β : Type} (next : α → Outcome β) : (unfinished).bind next = .unfinished := rfl
@[simp] theorem bind_value {α : Type} (x : Outcome α) : x.bind value = x := by cases x <;> rfl

theorem bind_bind {α β γ : Type} (x : Outcome α) (f : α → Outcome β) (g : β → Outcome γ) :
    (x.bind f).bind g = x.bind fun a => (f a).bind g := by cases x <;> rfl

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (x y : Outcome α) (f : α → Outcome β) :
    (if c then x else y).bind f = if c then x.bind f else y.bind f := by split <;> rfl

/-- The call returns a value, and the claim holds of this value. -/
def returns {α : Type} (call : Outcome α) (claim : α → Prop) : Prop :=
  match call with
  | .value a => claim a
  | .throws _ => False
  | .unfinished => False

@[simp] theorem value_returns {α : Type} (a : α) (claim : α → Prop) : (value a).returns claim = claim a := rfl
@[simp] theorem throws_returns {α : Type} (e : Exn) (claim : α → Prop) : (throws e).returns claim = False := rfl
@[simp] theorem unfinished_returns {α : Type} (claim : α → Prop) : (unfinished).returns claim = False := rfl

theorem bind_returns {α β : Type} (x : Outcome α) (f : α → Outcome β) (claim : β → Prop) :
    (x.bind f).returns claim = x.returns fun a => (f a).returns claim := by cases x <;> rfl

theorem returns_ite {α : Type} (c : Prop) [Decidable c] (x y : Outcome α) (claim : α → Prop) :
    (if c then x else y).returns claim = if c then x.returns claim else y.returns claim := by split <;> rfl

theorem returns_iff {α : Type} (x : Outcome α) (claim : α → Prop) : x.returns claim ↔ ∃ a, x = .value a ∧ claim a := by
  cases x <;> simp

/-- If the call returns a value, the claim holds of this value. Nothing is said about a call that throws, or never ends. -/
def ifReturns {α : Type} (call : Outcome α) (claim : α → Prop) : Prop :=
  match call with
  | .value a => claim a
  | .throws _ => True
  | .unfinished => True

@[simp] theorem value_ifReturns {α : Type} (a : α) (claim : α → Prop) : (value a).ifReturns claim = claim a := rfl
@[simp] theorem throws_ifReturns {α : Type} (e : Exn) (claim : α → Prop) : (throws e).ifReturns claim = True := rfl
@[simp] theorem unfinished_ifReturns {α : Type} (claim : α → Prop) : (unfinished).ifReturns claim = True := rfl

theorem bind_ifReturns {α β : Type} (x : Outcome α) (f : α → Outcome β) (claim : β → Prop) :
    (x.bind f).ifReturns claim = x.ifReturns fun a => (f a).ifReturns claim := by cases x <;> rfl

theorem ifReturns_ite {α : Type} (c : Prop) [Decidable c] (x y : Outcome α) (claim : α → Prop) :
    (if c then x else y).ifReturns claim = if c then x.ifReturns claim else y.ifReturns claim := by split <;> rfl

theorem ifReturns_iff {α : Type} (x : Outcome α) (claim : α → Prop) : x.ifReturns claim ↔ ∀ a, x = .value a → claim a := by
  cases x <;> simp

/-- What is known of a result goes over to a weaker claim. -/
theorem returns_mono {α : Type} {x : Outcome α} {claim weaker : α → Prop} (h : x.returns claim) (w : ∀ a, claim a → weaker a) : x.returns weaker := by
  cases x <;> simp_all

theorem ifReturns_mono {α : Type} {x : Outcome α} {claim weaker : α → Prop} (h : x.ifReturns claim) (w : ∀ a, claim a → weaker a) : x.ifReturns weaker := by
  cases x <;> simp_all

end Outcome

/-! ### Numbers with a rounding of their own

Nothing is known here about what a calculation with `double` gives, and not even that `a + b` is `b + a`. The same goes for `/` and `%` of `decimal`. A theorem can say that
two methods do the same calculations in the same order, and so give the same number. It cannot say that the number is right, or near to anything.

All else that has a model for `decimal` is written out at the end of this file as .NET does it, with the digits that a result keeps, the sign of a zero, and the exceptions.
-/

/-- A `double` by its bits. Many of them stand for no number, and nothing here says which of these a calculation gives. -/
structure Double where
  bits : BitVec 64

/-- A `decimal`: its sign and its scale, then its digits as a number of 96 bits. `1.0` and `1.00` are two. -/
structure Decimal where
  bits : BitVec 128

/-- The number with these digits, of which the last `scale` stand behind the point: `Decimal.of 125 2` is `1.25m`. -/
def Decimal.of (digits scale : Nat) : Decimal := ⟨BitVec.ofNat 128 (scale * 2 ^ 112 + digits)⟩

/-- The same number below zero: `Decimal.negative 125 2` is `-1.25m`. -/
def Decimal.negative (digits scale : Nat) : Decimal := ⟨BitVec.ofNat 128 (2 ^ 127 + scale * 2 ^ 112 + digits)⟩

instance : Inhabited Double := ⟨⟨0#64⟩⟩
instance : Inhabited Decimal := ⟨⟨0#128⟩⟩
instance {α : Type} : Inhabited (Outcome α) := ⟨.unfinished⟩

namespace Double
opaque add (a b : Double) : Double
opaque sub (a b : Double) : Double
opaque mul (a b : Double) : Double
opaque div (a b : Double) : Double
opaque rem (a b : Double) : Double
opaque neg (a : Double) : Double
opaque eq (a b : Double) : Bool
opaque lt (a b : Double) : Bool
/-- Whether one of the two is not a number. -/
opaque unordered (a b : Double) : Bool
/-- Whether it is a number, and not without an end. -/
opaque isFinite (a : Double) : Bool
opaque ofInt64 (n : BitVec 64) : Double
opaque ofUInt64 (n : BitVec 64) : Double
opaque toInt32 (a : Double) : BitVec 32
opaque toInt64 (a : Double) : BitVec 64
opaque abs (a : Double) : Double
opaque sqrt (a : Double) : Double
opaque floor (a : Double) : Double
opaque ceiling (a : Double) : Double
opaque truncate (a : Double) : Double
opaque round (a : Double) : Double
opaque exp (a : Double) : Double
opaque log (a : Double) : Double
opaque log10 (a : Double) : Double
opaque pow (a b : Double) : Double
opaque roundTo (a : Double) (digits : BitVec 32) : Outcome Double
opaque max (a b : Double) : Double
opaque min (a b : Double) : Double
opaque sin (a : Double) : Double
opaque cos (a : Double) : Double
opaque tan (a : Double) : Double
opaque asin (a : Double) : Double
opaque acos (a : Double) : Double
opaque atan (a : Double) : Double
opaque sinh (a : Double) : Double
opaque cosh (a : Double) : Double
opaque tanh (a : Double) : Double
opaque cbrt (a : Double) : Double
opaque log2 (a : Double) : Double
opaque atan2 (a b : Double) : Double

/-- What `Array.Sort` makes of an array. Nothing is known of the order, only that the same array always gives the same, and that it has the same elements. -/
opaque sorted (a : Array Double) : { b : Array Double // b.toList.Perm a.toList } := ⟨a, .refl _⟩

/-- The elements of an array in the order in which `Array.Sort` puts them. -/
def sort (a : Array Double) : Array Double := (sorted a).val

theorem sort_perm (a : Array Double) : (sort a).toList.Perm a.toList := (sorted a).property

@[simp] theorem size_sort (a : Array Double) : (sort a).size = a.size := by simpa using (sort_perm a).length_eq

end Double

/-! ### The processor -/

namespace Processor
/-- Whether it has the instructions of `Bmi2.X64`. Nothing more is known, so what is proved holds on a processor with them and on one without. -/
opaque bmi2X64 : Bool
end Processor

/-! ### Texts -/

/--
A `string`: null, or its characters in their order. Each is a number of 16 bits, one unit of UTF-16, as .NET has them. Half of a letter may stand there without the other half,
which a `String` of Lean cannot have.
-/
inductive Text where
  | null
  | of (units : Array (BitVec 16))
  deriving Repr

instance : Inhabited Text := ⟨.null⟩

/-- Two texts are equal when both are null, or both have the same characters. So `==` compares them in C#. Whether they are one object, no model says. -/
instance instDecidableEqText : DecidableEq Text
  | .null, .null => isTrue rfl
  | .null, .of _ => isFalse (by intro h; cases h)
  | .of _, .null => isFalse (by intro h; cases h)
  | .of a, .of b =>
    match (inferInstance : Decidable (a.toList = b.toList)) with
    | isTrue h => isTrue (congrArg Text.of (Array.toList_inj.mp h))
    | isFalse h => isFalse (fun e => h (congrArg Array.toList (Text.of.inj e)))

namespace Text

def isNull : Text → Bool
  | null => true
  | of _ => false

/-- The characters. Those of null are none: a model asks before whether it is null. -/
def units : Text → Array (BitVec 16)
  | null => #[]
  | of units => units

@[simp] theorem isNull_null : isNull null = true := rfl
@[simp] theorem isNull_of (a : Array (BitVec 16)) : isNull (of a) = false := rfl
@[simp] theorem units_null : units null = #[] := rfl
@[simp] theorem units_of (a : Array (BitVec 16)) : units (of a) = a := rfl

theorem isNull_iff (t : Text) : t.isNull = true ↔ t = null := by cases t <;> simp

/-- A text that is not null is known by its characters. -/
theorem of_units {t : Text} (h : t.isNull = false) : of t.units = t := by cases t <;> simp_all

theorem ext_units {s t : Text} (hs : s.isNull = false) (ht : t.isNull = false) (h : s.units = t.units) : s = t := by
  rw [← of_units hs, ← of_units ht, h]

end Text

/-! ### Arrays -/

/-- What `into` has after `count` elements were copied from `source` to it. The numbers `start` and `place` are those of the first element in each. -/
def copy {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count : Nat) : Array α :=
  (into.extract 0 place).append ((source.extract start (start + count)).append (into.extract (place + count) into.size))

@[simp] theorem size_copy {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count : Nat)
    (h : start + count ≤ source.size) (h' : place + count ≤ into.size) : (copy source start into place count).size = into.size := by
  simp only [copy, Array.append_eq_append, Array.size_append, Array.size_extract]
  omega

/-- An element that was copied. -/
theorem getD_copy_inside {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count i : Nat) (d : α)
    (h : start + count ≤ source.size) (h' : place + count ≤ into.size) (low : place ≤ i) (high : i < place + count) :
    (copy source start into place count).getD i d = source.getD (start + (i - place)) d := by
  simp only [copy, Array.append_eq_append, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by simp; omega), Array.getElem?_append_left (by simp; omega)]
  simp only [Array.size_extract]
  rw [Array.getElem?_extract]
  split
  · congr 2
    omega
  · omega

/-- An element that was there before. -/
theorem getD_copy_outside {α : Type} (source : Array α) (start : Nat) (into : Array α) (place count i : Nat) (d : α)
    (h : start + count ≤ source.size) (h' : place + count ≤ into.size) (outside : i < place ∨ place + count ≤ i) :
    (copy source start into place count).getD i d = into.getD i d := by
  simp only [copy, Array.append_eq_append, Array.getD_eq_getD_getElem?]
  rcases outside with low | high
  · rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_extract]
    split
    · simp
    · omega
  · rw [Array.getElem?_append_right (by simp; omega), Array.getElem?_append_right (by simp; omega)]
    simp only [Array.size_extract]
    by_cases inside : i < into.size
    · rw [Array.getElem?_extract]
      split
      · congr 2
        omega
      · omega
    · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]

/-- All of a new array. -/
theorem copy_all {α : Type} (source : Array α) (start count : Nat) (into : Array α) (h : into.size = count) :
    copy source start into 0 count = source.extract start (start + count) := by
  subst h
  simp [copy]

/-! ### Loops -/

/-- What one round of a loop leads to. -/
inductive Step (σ α : Type) where
  /-- Another round, with these values of the variables. -/
  | next (state : σ)
  /-- The loop is left, and this is the result. -/
  | done (result : α)
  deriving DecidableEq, Repr

/-- At most so many rounds of a loop. -/
def rounds {σ α : Type} (most : Nat) (round : σ → Outcome (Step σ α)) (state : σ) : Outcome α :=
  match most with
  | 0 => .unfinished
  | most + 1 => (round state).bind fun step =>
    match step with
    | .next state => rounds most round state
    | .done a => .value a

namespace Outcome
/-- Whether a call ends, with a value or an exception. -/
def ended {α : Type} : Outcome α → Bool
  | .unfinished => false
  | _ => true
end Outcome

theorem rounds_more {σ α : Type} {round : σ → Outcome (Step σ α)} {n : Nat} {state : σ} (h : (rounds n round state).ended) (more : Nat) :
    rounds (n + more) round state = rounds n round state := by
  induction n generalizing state with
  | zero => simp [rounds, Outcome.ended] at h
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [rounds] at h ⊢
    cases e : round state with
    | value step => cases step with
      | next s => simp only [e, Outcome.value_bind] at h ⊢; exact ih h
      | done a => rfl
    | throws x => rfl
    | unfinished => rfl

/-- The loop as a program, for `#eval`. No proof rests on it. -/
partial def run {σ α : Type} (round : σ → Outcome (Step σ α)) (state : σ) : Outcome α :=
  match round state with
  | .value (.next state) => run round state
  | .value (.done a) => .value a
  | .throws e => .throws e
  | .unfinished => .unfinished

open Classical in
/-- A loop: rounds until it is left. `unfinished` if that never happens. -/
@[implemented_by run]
def loop {σ α : Type} (round : σ → Outcome (Step σ α)) (state : σ) : Outcome α :=
  if h : ∃ n, (rounds n round state).ended then rounds (Classical.choose h) round state else .unfinished

theorem loop_forever {σ α : Type} {round : σ → Outcome (Step σ α)} {state : σ} (h : ¬∃ n, (rounds n round state).ended) :
    loop round state = .unfinished := by
  unfold loop
  split
  case isTrue some => exact absurd some h
  rfl

/-- What some number of rounds ends with is what the loop ends with. -/
theorem loop_of_rounds {σ α : Type} {round : σ → Outcome (Step σ α)} {state : σ} (n : Nat) (h : (rounds n round state).ended) :
    loop round state = rounds n round state := by
  have some : ∃ n, (rounds n round state).ended := ⟨n, h⟩
  unfold loop
  split
  case isFalse none => exact absurd some none
  have chosen := Classical.choose_spec some
  generalize Classical.choose some = m at chosen
  rw [← rounds_more chosen n, ← rounds_more h m, Nat.add_comm]

/-- One round of a loop, and then the rest of it. -/
theorem loop_eq {σ α : Type} (round : σ → Outcome (Step σ α)) (state : σ) :
    loop round state = (round state).bind fun step => match step with
      | .next state => loop round state
      | .done a => .value a := by
  cases e : round state with
  | throws x => rw [loop_of_rounds 1] <;> simp [rounds, e, Outcome.ended]
  | unfinished =>
    rw [loop_forever]; · rfl
    rintro ⟨n, h⟩
    cases n <;> simp [rounds, e, Outcome.ended] at h
  | value step => cases step with
    | done a => rw [loop_of_rounds 1] <;> simp [rounds, e, Outcome.ended]
    | next s =>
      simp only [Outcome.value_bind]
      by_cases h : ∃ n, (rounds n round s).ended
      · obtain ⟨n, h⟩ := h
        have one : rounds (n + 1) round state = rounds n round s := by simp [rounds, e]
        rw [loop_of_rounds n h, loop_of_rounds (n + 1) (by rw [one]; exact h), one]
      · rw [loop_forever h, loop_forever]
        rintro ⟨n, ended⟩
        cases n with
        | zero => simp [rounds, Outcome.ended] at ended
        | succ n => exact h ⟨n, by simpa [rounds, e] using ended⟩

/-- How to prove a loop: something is true before every round, some number gets smaller with every round, and the claim holds of what the loop is left with. -/
theorem loop_returns {σ α : Type} {round : σ → Outcome (Step σ α)} {start : σ} {claim : α → Prop}
    (always : σ → Prop) (left : σ → Nat) (before : always start)
    (each : ∀ s, always s → (round s).returns fun step => match step with
      | .next t => always t ∧ left t < left s
      | .done a => claim a) :
    (loop round start).returns claim := by
  generalize size : left start = n
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    have now := each start before
    rw [loop_eq]
    cases e : round start with
    | throws x => simp [e] at now
    | unfinished => simp [e] at now
    | value step => cases step with
      | done a => simpa [e] using now
      | next t =>
        simp only [e, Outcome.value_returns] at now
        simp only [Outcome.value_bind]
        exact ih (left t) (size ▸ now.2) now.1 rfl

/-- What is true before every round is known of the loop, if it returns. That it ends is not asked, and not proved. -/
theorem loop_ifReturns {σ α : Type} {round : σ → Outcome (Step σ α)} {start : σ} {claim : α → Prop}
    (always : σ → Prop) (before : always start)
    (each : ∀ s, always s → (round s).ifReturns fun step => match step with
      | .next t => always t
      | .done a => claim a) :
    (loop round start).ifReturns claim := by
  have some : ∀ n s, always s → (rounds n round s).ifReturns claim := by
    intro n
    induction n with
    | zero => intros; trivial
    | succ n ih =>
      intro s h
      have now := each s h
      cases e : round s with
      | throws x => simp [rounds, e]
      | unfinished => simp [rounds, e]
      | value step => cases step with
        | done a => simpa [rounds, e] using now
        | next t => simp only [rounds, e, Outcome.value_bind]; exact ih t (by simpa [e] using now)
  by_cases h : ∃ n, (rounds n round start).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h]
    exact some n start before
  · rw [loop_forever h]
    trivial

/-- How to prove that two loops do the same: with states that belong together, a round of one does what a round of the other does. -/
theorem loop_same {σ τ α : Type} {one : σ → Outcome (Step σ α)} {two : τ → Outcome (Step τ α)} {s : σ} {t : τ}
    (belong : σ → τ → Prop) (before : belong s t)
    (each : ∀ s t, belong s t → match one s, two t with
      | .value (.next s), .value (.next t) => belong s t
      | .value (.done a), .value (.done b) => a = b
      | .throws x, .throws y => x = y
      | .unfinished, .unfinished => True
      | _, _ => False) :
    loop one s = loop two t := by
  have same : ∀ n s t, belong s t → rounds n one s = rounds n two t := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro s t h
      have now := each s t h
      simp only [rounds]
      split at now <;> simp_all
      exact ih _ _ now
  by_cases h : ∃ n, (rounds n one s).ended
  · obtain ⟨n, h⟩ := h
    rw [loop_of_rounds n h, loop_of_rounds n (same n s t before ▸ h), same n s t before]
  · rw [loop_forever h, loop_forever]
    rintro ⟨n, ended⟩
    exact h ⟨n, by rw [same n s t before]; exact ended⟩

/-! ### Methods that call themselves -/

/-- A method that calls itself, with at most so many calls inside each other. -/
def calls {α β : Type} (most : Nat) (body : (α → Outcome β) → α → Outcome β) (a : α) : Outcome β :=
  match most with
  | 0 => .unfinished
  | most + 1 => body (calls most body) a

/-- The method as a program, for `#eval`. No proof rests on it. -/
partial def runCalls {α β : Type} (body : (α → Outcome β) → α → Outcome β) (a : α) : Outcome β := body (runCalls body) a

open Classical in
/-- A method that calls itself: `body` is given what to call. `unfinished` if the calls never end. That the stack of a thread has an end is not in it. -/
@[implemented_by runCalls]
def recursion {α β : Type} (body : (α → Outcome β) → α → Outcome β) (a : α) : Outcome β :=
  if h : ∃ n, (calls n body a).ended then calls (Classical.choose h) body a else .unfinished

/-- Something that is calculated with a method: it does nothing with the method but call it, and only finitely often. That is so of every compiled method. -/
structure Calls {α β γ : Type} (e : (α → Outcome β) → Outcome γ) : Prop where
  /-- More of the method that ends changes nothing that has ended. -/
  grows : ∀ f g, (∀ a, f a = .unfinished ∨ f a = g a) → e f = .unfinished ∨ e f = e g
  /-- What it is given in the end, it is given after some number of steps. -/
  ends : ∀ (f : Nat → α → Outcome β) g, (∀ a, ∃ n, ∀ m, n ≤ m → f m a = g a) → ∃ n, ∀ m, n ≤ m → e (f m) = e g

namespace Calls
variable {α β γ δ : Type}

theorem of_const (x : Outcome γ) : Calls (fun _ : α → Outcome β => x) := ⟨fun _ _ _ => .inr rfl, fun _ _ _ => ⟨0, fun _ _ => rfl⟩⟩

theorem of_call (a : α) : Calls (fun f : α → Outcome β => f a) := ⟨fun _ _ h => h a, fun _ _ h => h a⟩

theorem of_bind {x : (α → Outcome β) → Outcome γ} {next : (α → Outcome β) → γ → Outcome δ} (hx : Calls x) (hn : ∀ r, Calls (fun f => next f r)) :
    Calls (fun f => (x f).bind (next f)) := by
  constructor
  · intro f g h
    rcases hx.grows f g h with e | e
    · simp [e]
    · simp only [e]
      cases x g with
      | value r => exact (hn r).grows f g h
      | throws _ => exact .inr rfl
      | unfinished => exact .inr rfl
  · intro f g h
    obtain ⟨n, e⟩ := hx.ends f g h
    cases v : x g with
    | value r =>
      obtain ⟨k, e'⟩ := (hn r).ends f g h
      exact ⟨max n k, fun m hm => by simp only [e m (by omega), v, Outcome.value_bind, e' m (by omega)]⟩
    | throws _ => exact ⟨n, fun m hm => by simp [e m hm, v]⟩
    | unfinished => exact ⟨n, fun m hm => by simp [e m hm, v]⟩

theorem of_ite {c : Prop} [Decidable c] {x y : (α → Outcome β) → Outcome γ} (hx : Calls x) (hy : Calls y) : Calls (fun f => if c then x f else y f) := by
  split <;> assumption

end Calls

theorem calls_more {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) (n : Nat) :
    ∀ a, calls n body a = .unfinished ∨ calls n body a = calls (n + 1) body a := by
  induction n with
  | zero => intro a; exact .inl rfl
  | succ n ih => intro a; exact (h a).grows _ _ ih

theorem calls_ended {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) {n m : Nat} (le : n ≤ m) {a : α}
    (e : (calls n body a).ended) : calls m body a = calls n body a := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rcases calls_more h _ a with u | u
    · rw [ih] at u; simp [u, Outcome.ended] at e
    · rw [← u, ih]

/-- After some number of calls inside each other, a method has given what it gives. -/
theorem calls_reach {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) (a : α) :
    ∃ n, ∀ m, n ≤ m → calls m body a = recursion body a := by
  unfold recursion
  split
  case isTrue some => exact ⟨Classical.choose some, fun m le => calls_ended h le (Classical.choose_spec some)⟩
  case isFalse some =>
    refine ⟨0, fun m _ => ?_⟩
    cases e : calls m body a with
    | unfinished => rfl
    | value _ => exact absurd ⟨m, by simp [e, Outcome.ended]⟩ some
    | throws _ => exact absurd ⟨m, by simp [e, Outcome.ended]⟩ some

/-- What some number of calls inside each other ends with is what the method ends with. -/
theorem recursion_of_calls {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) {a : α} (n : Nat)
    (e : (calls n body a).ended) : recursion body a = calls n body a := by
  obtain ⟨k, reach⟩ := calls_reach h a
  rw [← reach (max n k) (by omega), calls_ended h (by omega) e]

/-- One call, and then the calls in it. -/
theorem recursion_eq {α β : Type} {body : (α → Outcome β) → α → Outcome β} (h : ∀ a, Calls fun f => body f a) (a : α) :
    recursion body a = body (recursion body) a := by
  obtain ⟨n, e⟩ := (h a).ends (fun n => calls n body) (recursion body) (calls_reach h)
  obtain ⟨k, reach⟩ := calls_reach h a
  rw [← reach (max n k + 1) (by omega), ← e (max n k) (by omega)]
  rfl

/-- How to prove something about a method that calls itself: some number gets smaller with every call, and the claim holds of a call when it holds of those in it. -/
theorem recursion_returns {α β : Type} {body : (α → Outcome β) → α → Outcome β} {claim : α → β → Prop} (h : ∀ a, Calls fun f => body f a)
    (always : α → Prop) (left : α → Nat)
    (each : ∀ self a, always a → (∀ b, always b → left b < left a → (self b).returns (claim b)) → (body self a).returns (claim a)) (a : α) (before : always a) :
    (recursion body a).returns (claim a) := by
  generalize size : left a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rw [recursion_eq h]
    exact each _ a before fun b hb less => ih (left b) (size ▸ less) b hb rfl

/-- What a method gives, if it returns, when every call may rely on the claim for those in it. That it ends is not asked, and not proved. -/
theorem recursion_ifReturns {α β : Type} {body : (α → Outcome β) → α → Outcome β} {claim : α → β → Prop} (h : ∀ a, Calls fun f => body f a)
    (always : α → Prop) (each : ∀ self a, always a → (∀ b, always b → (self b).ifReturns (claim b)) → (body self a).ifReturns (claim a)) (a : α) (before : always a) :
    (recursion body a).ifReturns (claim a) := by
  obtain ⟨n, reach⟩ := calls_reach h a
  rw [← reach n (Nat.le_refl n)]
  clear reach
  induction n generalizing a with
  | zero => trivial
  | succ n ih => exact each _ a before fun b hb => ih b hb

/-- Two methods that call themselves do the same when one call of each does, whatever the calls in it give. -/
theorem recursion_same {α β : Type} {one two : (α → Outcome β) → α → Outcome β} (each : ∀ self a, one self a = two self a) (a : α) : recursion one a = recursion two a := by
  rw [show one = two from funext fun self => funext (each self)]

/-- A method that calls itself as its last step, and a loop: one call does what one round does. `to` says what the loop has in its variables where the method has these parameters. -/
theorem recursion_as_loop {α β σ : Type} {body : (α → Outcome β) → α → Outcome β} {round : σ → Outcome (Step σ β)} (to : α → σ)
    (each : ∀ (self : α → Outcome β) (next : σ → Outcome β), (∀ b, self b = next (to b)) → ∀ a, body self a = (round (to a)).bind fun step => match step with | .next t => next t | .done r => .value r) (a : α) :
    recursion body a = loop round (to a) := by
  have same : ∀ n a, calls n body a = rounds n round (to a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      refine (each _ _ ih a).trans ?_
      simp only [rounds]
      congr 1
      funext step
      cases step <;> rfl
  unfold recursion
  split
  case isTrue some =>
    have chosen := Classical.choose_spec some
    rw [same] at chosen ⊢
    exact (loop_of_rounds _ chosen).symm
  case isFalse none => exact (loop_forever fun ⟨n, e⟩ => none ⟨n, by rw [same]; exact e⟩).symm

/-- Shows that a method does nothing with itself but call it. -/
macro "only_calls" : tactic => `(tactic|
  (intros; dsimp only; repeat' first
    | exact Calls.of_const _
    | exact Calls.of_call _
    | refine Calls.of_ite ?_ ?_
    | refine Calls.of_bind ?_ (fun _ => ?_)
    | dsimp only))
/-! ### Calculations with `decimal`

They stand behind the loops, since Lean shares what it makes for a recursion with all that comes later in the file: before them, they would change what `rounds` is made of, and every proof
about a loop would have to be made again.
-/

namespace Decimal
/-- Its digits as one whole number, without the point. -/
def digits (a : Decimal) : Nat := a.bits.toNat % 2 ^ 96

/-- How many of its digits stand behind the point. -/
def scale (a : Decimal) : Nat := a.bits.toNat / 2 ^ 112 % 256

/-- Whether it has the sign of a number below zero. A zero can have it too. -/
def isNegative (a : Decimal) : Bool := decide (2 ^ 127 ≤ a.bits.toNat)

/-- The number with this sign, these digits, and so many of them behind the point. -/
def make (isNegative : Bool) (digits scale : Nat) : Decimal := if isNegative then negative digits scale else of digits scale

/-- Its digits as one whole number, with the sign. -/
def signed (a : Decimal) : Int := if a.isNegative then -(a.digits : Int) else a.digits

/-- Whether a number between two others becomes the one that is further from zero: `whole` units and `rest` of another one, where `mode` is a `MidpointRounding`. -/
def goesUp (mode : Nat) (isNegative : Bool) (whole rest unit : Nat) : Bool :=
  if mode = 0 then decide (unit < 2 * rest ∨ unit = 2 * rest ∧ whole % 2 = 1)
  else if mode = 1 then decide (unit ≤ 2 * rest)
  else if mode = 2 then false
  else if mode = 3 then isNegative && decide (0 < rest)
  else !isNegative && decide (0 < rest)

/-- So many whole units of the last place as rounding leaves. -/
def units (mode : Nat) (isNegative : Bool) (digits unit : Nat) : Nat :=
  digits / unit + if goesUp mode isNegative (digits / unit) (digits % unit) unit then 1 else 0

/-- The number with at most so many digits behind the point. One that has no more of them stays as it is, with its zeros at the end. -/
def cut (a : Decimal) (places mode : Nat) : Decimal :=
  if a.scale ≤ places then a else make a.isNegative (units mode a.isNegative a.digits (10 ^ (a.scale - places))) places

/-- `Math.Round(a, places, mode)`. -/
def roundWith (a : Decimal) (places mode : BitVec 32) : Outcome Decimal :=
  if 28 < places.toNat then .throws .argumentOutOfRange
  else if 4 < mode.toNat then .throws .argument
  else .value (cut a places.toNat mode.toNat)

def roundTo (a : Decimal) (digits : BitVec 32) : Outcome Decimal := roundWith a digits 0#32
def round (a : Decimal) : Decimal := cut a 0 0
def truncate (a : Decimal) : Decimal := cut a 0 2
def floor (a : Decimal) : Decimal := cut a 0 3
def ceiling (a : Decimal) : Decimal := cut a 0 4
def neg (a : Decimal) : Decimal := make (!a.isNegative) a.digits a.scale
def abs (a : Decimal) : Decimal := make false a.digits a.scale

/-- Whether they are the same number. `1.0` and `1.00` are. -/
def eq (a b : Decimal) : Bool := decide (a.signed * 10 ^ b.scale = b.signed * 10 ^ a.scale)
def lt (a b : Decimal) : Bool := decide (a.signed * 10 ^ b.scale < b.signed * 10 ^ a.scale)

/-- The number with these digits when 96 bits are enough for them. If not, it loses `cut` or more of its last digits, as few as it can, and at most `left` more. An exact half goes to the even neighbour. -/
def fit (isNegative : Bool) (digits scale cut : Nat) : (left : Nat) → Outcome Decimal
  | 0 => if units 0 isNegative digits (10 ^ cut) < 2 ^ 96 then .value (make isNegative (units 0 isNegative digits (10 ^ cut)) (scale - cut)) else .throws .overflow
  | left + 1 =>
    if units 0 isNegative digits (10 ^ cut) < 2 ^ 96 then .value (make isNegative (units 0 isNegative digits (10 ^ cut)) (scale - cut)) else fit isNegative digits scale (cut + 1) left

/-- The sum of both, in units of the last place that one of them has. -/
def sum (a b : Decimal) : Int := a.signed * 10 ^ (max a.scale b.scale - a.scale) + b.signed * 10 ^ (max a.scale b.scale - b.scale)

/-- The sign of a sum. That of a zero has a rule of its own: of two zeros the one with more digits behind the point gives it, of two numbers that cancel out the one with fewer, and otherwise the first. -/
def sumIsNegative (a b : Decimal) : Bool :=
  if sum a b = 0 then (if (if a.digits = 0 then a.scale < b.scale else b.scale < a.scale) then b.isNegative else a.isNegative) else decide (sum a b < 0)

def add (a b : Decimal) : Outcome Decimal := fit (sumIsNegative a b) (sum a b).natAbs (max a.scale b.scale) 0 (max a.scale b.scale)
def sub (a b : Decimal) : Outcome Decimal := add a (neg b)

/-- A product that is zero, or much too small, is `0` in most cases. With two factors below `2 ^ 32` it keeps its sign and its zeros behind the point. -/
def mul (a b : Decimal) : Outcome Decimal :=
  if (if a.digits < 2 ^ 32 ∧ b.digits < 2 ^ 32 then 47 < a.scale + b.scale else a.digits * b.digits = 0) then .value (of 0 0)
  else fit (a.isNegative != b.isNegative) (a.digits * b.digits) (a.scale + b.scale) (a.scale + b.scale - 28) (a.scale + b.scale - (a.scale + b.scale - 28))

opaque div (a b : Decimal) : Outcome Decimal
opaque rem (a b : Decimal) : Outcome Decimal

def ofInt64 (n : BitVec 64) : Decimal := make (decide (n.toInt < 0)) n.toInt.natAbs 0
def ofUInt64 (n : BitVec 64) : Decimal := of n.toNat 0

/-- What stands before the point, with the sign. -/
def whole (a : Decimal) : Int := if a.isNegative then -((a.digits / 10 ^ a.scale : Nat) : Int) else (a.digits / 10 ^ a.scale : Nat)

def toInt32 (a : Decimal) : Outcome (BitVec 32) :=
  if -2147483648 ≤ a.whole ∧ a.whole < 2147483648 then .value (BitVec.ofInt 32 a.whole) else .throws .overflow
def toInt64 (a : Decimal) : Outcome (BitVec 64) :=
  if -9223372036854775808 ≤ a.whole ∧ a.whole < 9223372036854775808 then .value (BitVec.ofInt 64 a.whole) else .throws .overflow
end Decimal

/-! ### Whole numbers of any size

`System.Numerics.BigInteger` calculates without rounding, and has a largest size: a sum, a difference or a product that needs more than 2147483584 bits ends with an `OverflowException`.
.NET 10 and .NET 11 have the same limit there. A `BigInteger` here is a number within it, so no quotient, remainder or number with the other sign can leave it.
-/

/-- Whether 2147483584 bits are enough for the number without its sign. -/
def BigInteger.Fits (n : Int) : Prop := n.natAbs.log2 < 2147483584

instance (n : Int) : Decidable (BigInteger.Fits n) := inferInstanceAs (Decidable (_ < _))

/-- A `BigInteger`: the number itself, and that .NET has room for it. -/
structure BigInteger where
  value : Int
  fits : BigInteger.Fits value

namespace BigInteger

theorem ext {a b : BigInteger} (h : a.value = b.value) : a = b := by
  cases a; cases b; cases h; rfl

/-- This number, and zero when it is too large. No model asks for one that is. -/
def ofInt (n : Int) : BigInteger := if h : Fits n then ⟨n, h⟩ else ⟨0, by decide⟩

/-- A number that stands in the code. -/
def of (n : Nat) : BigInteger := ofInt n

/-- The same number below zero. -/
def negative (n : Nat) : BigInteger := ofInt (-(n : Int))

instance : Inhabited BigInteger := ⟨of 0⟩

/-- The result of a calculation that can leave the largest size. -/
def checked (n : Int) : Outcome BigInteger := if h : Fits n then .value ⟨n, h⟩ else .throws .overflow

def add (a b : BigInteger) : Outcome BigInteger := checked (a.value + b.value)
def sub (a b : BigInteger) : Outcome BigInteger := checked (a.value - b.value)
def mul (a b : BigInteger) : Outcome BigInteger := checked (a.value * b.value)

/-- The quotient is rounded towards zero, and the remainder has the sign of the first number. -/
def div (a b : BigInteger) : Outcome BigInteger := if b.value = 0 then .throws .divideByZero else .value (ofInt (a.value.tdiv b.value))
def rem (a b : BigInteger) : Outcome BigInteger := if b.value = 0 then .throws .divideByZero else .value (ofInt (a.value.tmod b.value))

def neg (a : BigInteger) : BigInteger := ofInt (-a.value)
def abs (a : BigInteger) : BigInteger := ofInt a.value.natAbs
def eq (a b : BigInteger) : Bool := decide (a.value = b.value)
def lt (a b : BigInteger) : Bool := decide (a.value < b.value)
def isEven (a : BigInteger) : Bool := decide (a.value % 2 = 0)

/-- `-1`, `0` or `1`. -/
def sign (a : BigInteger) : BitVec 32 := if a.value < 0 then 4294967295#32 else if a.value = 0 then 0#32 else 1#32

def ofInt64 (n : BitVec 64) : BigInteger := ofInt n.toInt
def ofUInt64 (n : BitVec 64) : BigInteger := ofInt n.toNat
def ofInt128 (n : BitVec 128) : BigInteger := ofInt n.toInt
def ofUInt128 (n : BitVec 128) : BigInteger := ofInt n.toNat

/-- The same number with so many bits, one of them for the sign. -/
def toSigned (width : Nat) (a : BigInteger) : Outcome (BitVec width) :=
  if -(2 ^ (width - 1) : Int) ≤ a.value ∧ a.value < 2 ^ (width - 1) then .value (BitVec.ofInt width a.value) else .throws .overflow

/-- The same number with so many bits and without a sign. -/
def toUnsigned (width : Nat) (a : BigInteger) : Outcome (BitVec width) :=
  if 0 ≤ a.value ∧ a.value < 2 ^ width then .value (BitVec.ofInt width a.value) else .throws .overflow

def toInt8 (a : BigInteger) : Outcome (BitVec 8) := toSigned 8 a
def toUInt8 (a : BigInteger) : Outcome (BitVec 8) := toUnsigned 8 a
def toInt16 (a : BigInteger) : Outcome (BitVec 16) := toSigned 16 a
def toUInt16 (a : BigInteger) : Outcome (BitVec 16) := toUnsigned 16 a
def toInt32 (a : BigInteger) : Outcome (BitVec 32) := toSigned 32 a
def toUInt32 (a : BigInteger) : Outcome (BitVec 32) := toUnsigned 32 a
def toInt64 (a : BigInteger) : Outcome (BitVec 64) := toSigned 64 a
def toUInt64 (a : BigInteger) : Outcome (BitVec 64) := toUnsigned 64 a
def toInt128 (a : BigInteger) : Outcome (BitVec 128) := toSigned 128 a
def toUInt128 (a : BigInteger) : Outcome (BitVec 128) := toUnsigned 128 a

/-- How many bits the shortest two's complement of the number has, without one for the sign: `a.GetBitLength()`. -/
def bitLength (n : Int) : Nat := if 0 ≤ n then (if n = 0 then 0 else n.natAbs.log2 + 1) else (if n = -1 then 0 else (n.natAbs - 1).log2 + 1)

def getBitLength (a : BigInteger) : BitVec 64 := BitVec.ofNat 64 (bitLength a.value)

/-- `a.GetByteCount()`: with room for the sign. -/
def getByteCount (a : BigInteger) : BitVec 32 := BitVec.ofNat 32 (bitLength a.value / 8 + 1)

/-- `a.GetByteCount(isUnsigned: true)`: without a sign, so there is none for a number below zero. -/
def getUnsignedByteCount (a : BigInteger) : Outcome (BitVec 32) :=
  if a.value < 0 then .throws .overflow else .value (BitVec.ofNat 32 (max 1 ((bitLength a.value + 7) / 8)))

/-- What a calculation ends with near the largest size, where .NET 10 and .NET 11 differ or stop too early. Nothing is known of it but that the same numbers give the same end. -/
opaque beyond (calculation : Nat) (numbers : List Int) : Outcome BigInteger

/-- Whether 64 bits of the largest size are left. -/
def Roomy (n : Int) : Prop := n.natAbs.log2 < 2147483520

instance (n : Int) : Decidable (Roomy n) := inferInstanceAs (Decidable (_ < _))

/-- `a * 2 ^ n`. Above the largest size .NET 10 throws, and .NET 11 gives a number that no other calculation can give. -/
def shiftUp (a : BigInteger) (n : Nat) : Outcome BigInteger :=
  if a.value = 0 then .value a
  else if a.value.natAbs.log2 + n < 2147483584 then .value (ofInt (a.value * 2 ^ n))
  else beyond 0 [a.value, n]

/-- `a / 2 ^ n`, rounded down. -/
def shiftDown (a : BigInteger) (n : Nat) : BigInteger := ofInt (a.value >>> n)

/-- `a << n` and `a >> n`. A shift by a number below zero goes the other way. -/
def shl (a : BigInteger) (n : BitVec 32) : Outcome BigInteger := if n.toInt < 0 then .value (shiftDown a n.toInt.natAbs) else shiftUp a n.toNat
def shr (a : BigInteger) (n : BitVec 32) : Outcome BigInteger := if n.toInt < 0 then shiftUp a n.toInt.natAbs else .value (shiftDown a n.toNat)

/-- The bits that both numbers have, each with its sign repeated without an end. A number below zero is `-(n + 1)` here, and has the bits that `n` has not. -/
def bitAnd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (m ^^^ (m &&& n))
  | .negSucc m, .ofNat n => .ofNat (n ^^^ (n &&& m))
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

def bitOr : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (n ^^^ (n &&& m))
  | .negSucc m, .ofNat n => .negSucc (m ^^^ (m &&& n))
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

def bitXor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

def and (a b : BigInteger) : Outcome BigInteger := if Roomy a.value ∧ Roomy b.value then .value (ofInt (bitAnd a.value b.value)) else beyond 1 [a.value, b.value]
def or (a b : BigInteger) : Outcome BigInteger := if Roomy a.value ∧ Roomy b.value then .value (ofInt (bitOr a.value b.value)) else beyond 2 [a.value, b.value]
def xor (a b : BigInteger) : Outcome BigInteger := if Roomy a.value ∧ Roomy b.value then .value (ofInt (bitXor a.value b.value)) else beyond 3 [a.value, b.value]
def not (a : BigInteger) : Outcome BigInteger := checked (-a.value - 1)

/-- `BigInteger.Pow(a, n)`. .NET takes room for as many pieces as `a` has, times `n`, before it knows how long the result is. So only as long as that is far from the largest size, the end is known. -/
def pow (a : BigInteger) (n : BitVec 32) : Outcome BigInteger :=
  if n.toInt < 0 then .throws .argumentOutOfRange
  else if n.toNat = 0 ∨ a.value = 1 then .value (of 1)
  else if a.value = 0 then .value (of 0)
  else if a.value = -1 then .value (if n.toNat % 2 = 0 then of 1 else negative 1)
  else if (a.value.natAbs.log2 / 32 + 1) * n.toNat ≤ 33554432 then .value (ofInt (a.value ^ n.toNat))
  else beyond 4 [a.value, n.toNat]

/-- `a ^ n % m` with the sign of `a ^ n`, by squares, in at most `rounds` rounds. -/
def powerMod (m : Int) : (rounds : Nat) → (a : Int) → (n : Nat) → Int
  | 0, _, _ => (1 : Int).tmod m
  | rounds + 1, a, n =>
    if n = 0 then (1 : Int).tmod m
    else if n % 2 = 0 then powerMod m rounds ((a * a).tmod m) (n / 2)
    else (a * powerMod m rounds ((a * a).tmod m) (n / 2)).tmod m

/-- `BigInteger.ModPow(a, n, m)`. -/
def modPow (a n m : BigInteger) : Outcome BigInteger :=
  if n.value < 0 then .throws .argumentOutOfRange
  else if m.value = 0 then .throws .divideByZero
  else if Roomy a.value ∧ Roomy n.value ∧ Roomy m.value then .value (ofInt (powerMod m.value (n.value.natAbs.log2 + 1) a.value n.value.natAbs))
  else beyond 5 [a.value, n.value, m.value]

/-! What a proof needs of them. -/

theorem log2_mono {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases zero : m = 0
  · subst zero; simp
  · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le zero) h)

/-- A number that is no further from zero than one that has room has room too. -/
theorem fits_of_le {m n : Int} (hm : Fits m) (h : n.natAbs ≤ m.natAbs) : Fits n := Nat.lt_of_le_of_lt (log2_mono h) hm

/-- A bound in bits is enough, as `2 ^ 256`. -/
theorem fits_of_lt {n : Int} (bits : Nat) (h : n.natAbs < 2 ^ bits) (small : bits ≤ 2147483584) : Fits n := by
  unfold Fits
  by_cases zero : n.natAbs = 0
  · rw [zero]; decide
  · exact Nat.lt_of_lt_of_le ((Nat.log2_lt zero).2 h) small

theorem value_ofInt {n : Int} (h : Fits n) : (ofInt n).value = n := by rw [ofInt, dite_eq_left h]

@[simp] theorem value_neg (a : BigInteger) : (neg a).value = -a.value := value_ofInt (fits_of_le a.fits (by omega))
@[simp] theorem value_abs (a : BigInteger) : (abs a).value = a.value.natAbs := value_ofInt (fits_of_le a.fits (by omega))
@[simp] theorem value_ofInt64 (n : BitVec 64) : (ofInt64 n).value = n.toInt :=
  value_ofInt (fits_of_lt 64 (by have := n.isLt; rw [BitVec.toInt]; split <;> omega) (by decide))
@[simp] theorem value_ofUInt64 (n : BitVec 64) : (ofUInt64 n).value = n.toNat :=
  value_ofInt (fits_of_lt 64 (by have := n.isLt; omega) (by decide))
@[simp] theorem value_ofInt128 (n : BitVec 128) : (ofInt128 n).value = n.toInt :=
  value_ofInt (fits_of_lt 128 (by have := n.isLt; rw [BitVec.toInt]; split <;> omega) (by decide))
@[simp] theorem value_ofUInt128 (n : BitVec 128) : (ofUInt128 n).value = n.toNat :=
  value_ofInt (fits_of_lt 128 (by have := n.isLt; omega) (by decide))
theorem value_div (a b : BigInteger) : (ofInt (a.value.tdiv b.value)).value = a.value.tdiv b.value :=
  value_ofInt (fits_of_le a.fits (by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _))
theorem value_rem (a b : BigInteger) : (ofInt (a.value.tmod b.value)).value = a.value.tmod b.value :=
  value_ofInt (fits_of_le a.fits (by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _))

theorem bitLength_le {n : Int} {bits : Nat} : bitLength n ≤ bits ↔ -(2 ^ bits : Nat) ≤ n ∧ n < (2 ^ bits : Nat) := by
  have positive : 0 < 2 ^ bits := Nat.pow_pos (by decide)
  have size (m : Nat) (h : m ≠ 0) : m.log2 + 1 ≤ bits ↔ m < 2 ^ bits := by rw [Nat.succ_le_iff, Nat.log2_lt h]
  unfold bitLength
  split
  · split
    · omega
    · rw [size _ (by omega)]; omega
  · split
    · omega
    · rw [size _ (by omega)]; omega

/-- A number has room in so many bytes exactly when it is one of the numbers of that length, the sign included. -/
theorem byteCount_le {n : Int} {bytes : Nat} : bitLength n / 8 + 1 ≤ bytes + 1 ↔ -(2 ^ (8 * bytes + 7) : Nat) ≤ n ∧ n < (2 ^ (8 * bytes + 7) : Nat) := by
  rw [← bitLength_le]; omega

theorem fits_of_bounds {n : Int} (bits : Nat) (small : bits < 2147483584) (h : -(2 ^ bits : Nat) ≤ n ∧ n < (2 ^ bits : Nat)) : Fits n :=
  fits_of_lt (bits + 1) (by have : 0 < 2 ^ bits := Nat.pow_pos (by decide)
                            rw [Nat.pow_succ]; omega) small

theorem value_shiftDown (a : BigInteger) (n : Nat) : (shiftDown a n).value = a.value / (2 ^ n : Nat) := by
  have same : a.value >>> n = a.value / (2 ^ n : Nat) := Int.shiftRight_eq_div_pow _ _
  rw [shiftDown, value_ofInt, same]
  refine fits_of_le a.fits ?_
  rw [same]
  have up : (0 : Int) < (2 ^ n : Nat) := by exact_mod_cast Nat.pow_pos (n := n) (show 0 < 2 by decide)
  have low := Int.mul_ediv_self_le (x := a.value) (Int.ne_of_gt up)
  rcases Int.lt_or_le a.value 0 with neg | pos
  · have : a.value ≤ a.value / (2 ^ n : Nat) := (Int.le_ediv_iff_mul_le up).2 (by
      have more : a.value * (2 ^ n : Nat) ≤ a.value * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      rwa [Int.mul_one] at more)
    have : a.value / (2 ^ n : Nat) < 0 := Int.ediv_neg_of_neg_of_pos neg up
    omega
  · have := Int.ediv_le_self (2 ^ n : Nat) pos
    have := Int.ediv_nonneg pos (Int.le_of_lt up)
    omega

theorem bitAnd_bounds {a b : Int} {k : Nat} (ha : -(2 ^ k : Nat) ≤ a ∧ a < (2 ^ k : Nat)) (hb : -(2 ^ k : Nat) ≤ b ∧ b < (2 ^ k : Nat)) :
    -(2 ^ k : Nat) ≤ bitAnd a b ∧ bitAnd a b < (2 ^ k : Nat) := by
  cases a <;> cases b <;> rename_i m n <;> simp only [bitAnd, Int.ofNat_eq_natCast, Int.negSucc_eq] at *
  · have := Nat.and_lt_two_pow (y := n) m (n := k) (by omega); omega
  · have := Nat.xor_lt_two_pow (x := m) (y := m &&& n) (n := k) (by omega) (Nat.and_lt_two_pow m (by omega)); omega
  · have := Nat.xor_lt_two_pow (x := n) (y := n &&& m) (n := k) (by omega) (Nat.and_lt_two_pow n (by omega)); omega
  · have := Nat.or_lt_two_pow (x := m) (y := n) (n := k) (by omega) (by omega); omega

theorem bitOr_bounds {a b : Int} {k : Nat} (ha : -(2 ^ k : Nat) ≤ a ∧ a < (2 ^ k : Nat)) (hb : -(2 ^ k : Nat) ≤ b ∧ b < (2 ^ k : Nat)) :
    -(2 ^ k : Nat) ≤ bitOr a b ∧ bitOr a b < (2 ^ k : Nat) := by
  cases a <;> cases b <;> rename_i m n <;> simp only [bitOr, Int.ofNat_eq_natCast, Int.negSucc_eq] at *
  · have := Nat.or_lt_two_pow (x := m) (y := n) (n := k) (by omega) (by omega); omega
  · have := Nat.xor_lt_two_pow (x := n) (y := n &&& m) (n := k) (by omega) (Nat.and_lt_two_pow n (by omega)); omega
  · have := Nat.xor_lt_two_pow (x := m) (y := m &&& n) (n := k) (by omega) (Nat.and_lt_two_pow m (by omega)); omega
  · have := Nat.and_lt_two_pow (y := n) m (n := k) (by omega); omega

theorem bitXor_bounds {a b : Int} {k : Nat} (ha : -(2 ^ k : Nat) ≤ a ∧ a < (2 ^ k : Nat)) (hb : -(2 ^ k : Nat) ≤ b ∧ b < (2 ^ k : Nat)) :
    -(2 ^ k : Nat) ≤ bitXor a b ∧ bitXor a b < (2 ^ k : Nat) := by
  cases a <;> cases b <;> rename_i m n <;> simp only [bitXor, Int.ofNat_eq_natCast, Int.negSucc_eq] at * <;>
    (have := Nat.xor_lt_two_pow (x := m) (y := n) (n := k) (by omega) (by omega); omega)

theorem bounds_of_log2 {n : Int} {k : Nat} (h : n.natAbs.log2 < k) : -(2 ^ k : Nat) ≤ n ∧ n < (2 ^ k : Nat) := by
  have positive : 0 < 2 ^ k := Nat.pow_pos (by decide)
  by_cases zero : n.natAbs = 0
  · omega
  · have := (Nat.log2_lt zero).1 h
    omega

theorem roomy_of_lt {n : Int} (bits : Nat) (h : n.natAbs < 2 ^ bits) (small : bits ≤ 2147483520) : Roomy n := by
  unfold Roomy
  by_cases zero : n.natAbs = 0
  · rw [zero]; decide
  · exact Nat.lt_of_lt_of_le ((Nat.log2_lt zero).2 h) small

theorem fits_of_both {a b r : Int} {k : Nat} (small : k < 2147483584) (ha : a.natAbs.log2 < k) (hb : b.natAbs.log2 < k)
    (within : ∀ k : Nat, -(2 ^ k : Nat) ≤ a ∧ a < (2 ^ k : Nat) → -(2 ^ k : Nat) ≤ b ∧ b < (2 ^ k : Nat) → -(2 ^ k : Nat) ≤ r ∧ r < (2 ^ k : Nat)) : Fits r :=
  fits_of_bounds k small (within k (bounds_of_log2 ha) (bounds_of_log2 hb))

/-- With 64 bits of room for both numbers, these three have a result, and it is the number that the bits say. -/
theorem and_returns {a b : BigInteger} (ha : Roomy a.value) (hb : Roomy b.value) : (and a b).returns fun r => r.value = bitAnd a.value b.value := by
  rw [and, ite_eq_left ⟨ha, hb⟩, Outcome.value_returns]
  exact value_ofInt (fits_of_both (by decide) ha hb fun _ => bitAnd_bounds)

theorem or_returns {a b : BigInteger} (ha : Roomy a.value) (hb : Roomy b.value) : (or a b).returns fun r => r.value = bitOr a.value b.value := by
  rw [or, ite_eq_left ⟨ha, hb⟩, Outcome.value_returns]
  exact value_ofInt (fits_of_both (by decide) ha hb fun _ => bitOr_bounds)

theorem xor_returns {a b : BigInteger} (ha : Roomy a.value) (hb : Roomy b.value) : (xor a b).returns fun r => r.value = bitXor a.value b.value := by
  rw [xor, ite_eq_left ⟨ha, hb⟩, Outcome.value_returns]
  exact value_ofInt (fits_of_both (by decide) ha hb fun _ => bitXor_bounds)

theorem shiftUp_returns {a : BigInteger} {n : Nat} (h : a.value.natAbs.log2 + n < 2147483584) : (shiftUp a n).returns fun r => r.value = a.value * 2 ^ n := by
  unfold shiftUp
  split
  · rename_i zero; rw [Outcome.value_returns, zero, Int.zero_mul]
  · rename_i some
    rw [Outcome.value_returns]
    have size : (a.value * 2 ^ n).natAbs = a.value.natAbs * 2 ^ n := by rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    refine value_ofInt (fits_of_lt (a.value.natAbs.log2 + 1 + n) ?_ (by omega))
    rw [size, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))

/-- A power whose length is far from the largest size, as every one of a number of 256 bits with an exponent below four million. -/
theorem pow_returns {a : BigInteger} {n : BitVec 32} (positive : 0 ≤ n.toInt) (small : (a.value.natAbs.log2 / 32 + 1) * n.toNat ≤ 33554432) :
    (pow a n).returns fun r => r.value = a.value ^ n.toNat := by
  have one : (of 1).value = 1 := by decide
  have none : (of 0).value = 0 := by decide
  have minus : (negative 1).value = -1 := by decide
  unfold pow
  rw [ite_eq_right (by omega)]
  split
  · rename_i h
    rw [Outcome.value_returns, one]
    rcases h with h | h <;> rw [h]
    · exact (Int.pow_zero _).symm
    · exact (Int.one_pow).symm
  · rename_i h
    split
    · rename_i zero; rw [Outcome.value_returns, none, zero, Int.zero_pow (by omega)]
    · split
      · rename_i m
        rw [Outcome.value_returns, m]
        have parts : n.toNat = 2 * (n.toNat / 2) + n.toNat % 2 := by omega
        have square : (-1 : Int) ^ (2 * (n.toNat / 2)) = 1 := by rw [Int.pow_mul]; exact Int.one_pow
        split
        · rename_i even; rw [one, parts, even, Nat.add_zero, square]
        · rename_i odd
          have odd : n.toNat % 2 = 1 := by omega
          rw [minus, parts, odd, Int.pow_succ, square]; rfl
      · rw [Outcome.value_returns]
        refine value_ofInt (fits_of_lt ((a.value.natAbs.log2 + 1) * n.toNat) ?_ ?_)
        · rw [Int.natAbs_pow, Nat.pow_mul]
          exact Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)
        · have length : a.value.natAbs.log2 + 1 ≤ 32 * (a.value.natAbs.log2 / 32 + 1) := by omega
          have := Nat.mul_le_mul_right n.toNat length
          rw [Nat.mul_assoc] at this
          omega

theorem powerMod_eq (m : Int) (rounds : Nat) (a : Int) (n : Nat) (h : n < 2 ^ rounds) : powerMod m rounds a n = (a ^ n).tmod m := by
  induction rounds generalizing a n with
  | zero => have : n = 0 := by simpa using h
            subst this; simp [powerMod]
  | succ rounds ih =>
    have half : n / 2 < 2 ^ rounds := by rw [Nat.pow_succ] at h; omega
    have square : (((a * a).tmod m) ^ (n / 2)).tmod m = (a ^ (2 * (n / 2))).tmod m := by
      have power (x : Int) (k : Nat) : ((x.tmod m) ^ k).tmod m = (x ^ k).tmod m := by
        induction k with
        | zero => simp only [Int.pow_zero]
        | succ k step => rw [Int.pow_succ, Int.pow_succ, Int.mul_tmod, step, Int.tmod_tmod, ← Int.mul_tmod]
      rw [power, Int.pow_mul, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [powerMod]
    split
    · rename_i zero; subst zero; simp
    · split
      · rw [ih _ _ half, square]; congr 2; omega
      · rw [ih _ _ half, Int.mul_tmod, Int.tmod_tmod, square, ← Int.mul_tmod, Int.mul_comm, ← Int.pow_succ]; congr 2; omega

theorem modPow_returns {a n m : BigInteger} (positive : 0 ≤ n.value) (some : m.value ≠ 0) (ha : Roomy a.value) (hn : Roomy n.value) (hm : Roomy m.value) :
    (modPow a n m).returns fun r => r.value = (a.value ^ n.value.natAbs).tmod m.value := by
  rw [modPow, ite_eq_right (by omega), ite_eq_right some, ite_eq_left ⟨ha, hn, hm⟩, Outcome.value_returns, powerMod_eq _ _ _ _ Nat.lt_log2_self]
  refine value_ofInt (fits_of_le m.fits ?_)
  rw [Int.natAbs_tmod]
  exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

/-- With room for the result there is one. -/
theorem checked_returns {n : Int} (h : Fits n) (claim : BigInteger → Prop) : (checked n).returns claim = claim (ofInt n) := by
  rw [checked, dite_eq_left h, ofInt, dite_eq_left h]; rfl

theorem checked_ifReturns {n : Int} {claim : BigInteger → Prop} (h : ∀ a : BigInteger, a.value = n → claim a) : (checked n).ifReturns claim := by
  unfold checked
  split
  · exact h _ rfl
  · trivial

/-- How many of the lowest bits are zero, of a number that is not. -/
def lowZeros : (rounds : Nat) → Nat → Nat
  | 0, _ => 0
  | rounds + 1, n => if n % 2 = 0 then lowZeros rounds (n / 2) + 1 else 0

/-- `BigInteger.TrailingZeroCount(a)`. .NET says 32 of zero. -/
def trailingZeroCount (a : BigInteger) : BigInteger := ofInt (if a.value = 0 then 32 else lowZeros (a.value.natAbs.log2 + 1) a.value.natAbs)

/-- `BigInteger.GreatestCommonDivisor(a, b)`, which is never below zero. -/
def gcd (a b : BigInteger) : BigInteger := ofInt (a.value.natAbs.gcd b.value.natAbs)

/-- The number that bytes without a sign stand for, the lowest one first. -/
def unsignedOf (bytes : List (BitVec 8)) : Nat := bytes.foldr (fun byte above => byte.toNat + 256 * above) 0

/-- The number that bytes with a sign stand for: with the highest bit it is one below zero. -/
def signedOf (bytes : List (BitVec 8)) : Int :=
  if 2 * unsignedOf bytes < 256 ^ bytes.length then unsignedOf bytes else (unsignedOf bytes : Int) - (256 ^ bytes.length : Nat)

/-- `new BigInteger(bytes, isUnsigned, isBigEndian)`. Of more bytes than the largest number has, .NET makes one that no calculation can give. -/
def ofBytes (bytes : Array (BitVec 8)) (isUnsigned isBigEndian : Bool) : Outcome BigInteger :=
  let lowestFirst := if isBigEndian then bytes.toList.reverse else bytes.toList
  if bytes.size ≤ 268435448 then .value (ofInt (if isUnsigned then (unsignedOf lowestFirst : Int) else signedOf lowestFirst))
  else beyond 6 [if isUnsigned then 1 else 0, bytes.size, unsignedOf lowestFirst]

/-- One byte of the two's complement of a number. The lowest one has the number 0. -/
def byteOf (n : Int) (i : Nat) : BitVec 8 := BitVec.ofInt 8 (n / (256 ^ i : Nat))

/-- The lowest `count` bytes of a number. -/
def bytesOf (n : Int) (count : Nat) (isBigEndian : Bool) : Array (BitVec 8) :=
  let lowestFirst := (List.range count).map (byteOf n)
  (if isBigEndian then lowestFirst.reverse else lowestFirst).toArray

/-- `a.ToByteArray(false, isBigEndian)`: with room for the sign. -/
def toBytes (a : BigInteger) (isBigEndian : Bool) : Array (BitVec 8) := bytesOf a.value (bitLength a.value / 8 + 1) isBigEndian

/-- `a.ToByteArray(true, isBigEndian)`: without a sign, so there are none for a number below zero. -/
def toUnsignedBytes (a : BigInteger) (isBigEndian : Bool) : Outcome (Array (BitVec 8)) :=
  if a.value < 0 then .throws .overflow else .value (bytesOf a.value (max 1 ((bitLength a.value + 7) / 8)) isBigEndian)

/-! What a proof needs of them. -/

theorem lowZeros_spec {rounds n : Nat} (some : n ≠ 0) (h : n < 2 ^ rounds) : ∃ odd, n = 2 ^ lowZeros rounds n * odd ∧ odd % 2 = 1 := by
  induction rounds generalizing n with
  | zero => simp at h; omega
  | succ rounds ih =>
    simp only [lowZeros]
    split
    case isTrue even =>
      obtain ⟨odd, e, h⟩ := ih (n := n / 2) (by omega) (by rw [Nat.pow_succ] at h; omega)
      refine ⟨odd, ?_, h⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← e]
      omega
    case isFalse odd => exact ⟨n, by simp, by omega⟩

theorem lowZeros_le (rounds n : Nat) : lowZeros rounds n ≤ rounds := by
  induction rounds generalizing n with
  | zero => simp [lowZeros]
  | succ rounds ih => simp only [lowZeros]; split <;> have := ih (n / 2) <;> omega

@[simp] theorem value_gcd (a b : BigInteger) : (gcd a b).value = a.value.natAbs.gcd b.value.natAbs := by
  apply value_ofInt
  by_cases zero : a.value.natAbs = 0
  · exact fits_of_le b.fits (by simp [zero])
  · exact fits_of_le a.fits (by simpa using Nat.gcd_le_left _ (by omega))

theorem value_trailingZeroCount {a : BigInteger} (some : a.value ≠ 0) :
    ∃ zeros odd : Nat, (trailingZeroCount a).value = zeros ∧ a.value.natAbs = 2 ^ zeros * odd ∧ odd % 2 = 1 := by
  obtain ⟨odd, h, one⟩ := lowZeros_spec (n := a.value.natAbs) (by omega) Nat.lt_log2_self
  refine ⟨_, odd, ?_, h, one⟩
  rw [trailingZeroCount, ite_eq_right some]
  apply value_ofInt
  have small := a.fits
  have most := lowZeros_le (a.value.natAbs.log2 + 1) a.value.natAbs
  unfold Fits at small
  apply fits_of_lt 32 _ (by decide)
  omega

theorem unsignedOf_lt (bytes : List (BitVec 8)) : unsignedOf bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => simp [unsignedOf]
  | cons byte rest ih =>
    have := byte.isLt
    simp only [unsignedOf, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    omega

theorem signedOf_bounds (bytes : List (BitVec 8)) :
    -(256 ^ bytes.length : Nat) ≤ 2 * signedOf bytes ∧ 2 * signedOf bytes < (256 ^ bytes.length : Nat) := by
  have := unsignedOf_lt bytes
  unfold signedOf
  split <;> omega

/-- Bytes without a sign: the number, and that it has no more bits than they. -/
theorem ofBytes_unsigned {bytes : Array (BitVec 8)} (h : bytes.size ≤ 268435448) (isBigEndian : Bool) :
    (ofBytes bytes true isBigEndian).returns fun a => a.value = unsignedOf (if isBigEndian then bytes.toList.reverse else bytes.toList) := by
  simp only [ofBytes, ite_eq_left h, Outcome.value_returns, ite_true]
  apply value_ofInt
  have small := unsignedOf_lt (if isBigEndian then bytes.toList.reverse else bytes.toList)
  have size : (if isBigEndian then bytes.toList.reverse else bytes.toList).length = bytes.size := by split <;> simp
  rw [size, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul] at small
  exact fits_of_lt (8 * bytes.size) (by omega) (by omega)

/-- Bytes with a sign. -/
theorem ofBytes_signed {bytes : Array (BitVec 8)} (h : bytes.size ≤ 268435448) (isBigEndian : Bool) :
    (ofBytes bytes false isBigEndian).returns fun a => a.value = signedOf (if isBigEndian then bytes.toList.reverse else bytes.toList) := by
  simp only [ofBytes, ite_eq_left h, Outcome.value_returns, Bool.false_eq_true, ite_false]
  apply value_ofInt
  have small := signedOf_bounds (if isBigEndian then bytes.toList.reverse else bytes.toList)
  have size : (if isBigEndian then bytes.toList.reverse else bytes.toList).length = bytes.size := by split <;> simp
  rw [size, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul] at small
  exact fits_of_lt (8 * bytes.size) (by omega) (by omega)

@[simp] theorem size_bytesOf (n : Int) (count : Nat) (isBigEndian : Bool) : (bytesOf n count isBigEndian).size = count := by
  cases isBigEndian <;> simp [bytesOf]

/-- One of the bytes, where the caller asks for it. -/
theorem getD_bytesOf (n : Int) {count i : Nat} (h : i < count) (isBigEndian : Bool) (d : BitVec 8) :
    (bytesOf n count isBigEndian).getD i d = byteOf n (if isBigEndian then count - 1 - i else i) := by
  cases isBigEndian <;> simp [bytesOf, h]

theorem byteOf_succ (n : Int) (i : Nat) : byteOf n (i + 1) = byteOf (n / 256) i := by
  unfold byteOf
  rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul, ← Int.ediv_ediv_of_nonneg (by omega)]
  rfl

/-- What bytes of a number stand for without a sign: what is left of it in so many bytes. -/
theorem unsignedOf_bytes (n : Int) (count : Nat) : (unsignedOf ((List.range count).map (byteOf n)) : Int) = n % (256 ^ count : Nat) := by
  induction count generalizing n with
  | zero => simp [unsignedOf, Int.emod_one]
  | succ count ih =>
    have rest := ih (n / 256)
    have first : ((byteOf n 0).toNat : Int) = n % 256 := by
      simp only [byteOf, Nat.pow_zero, Int.natCast_one, Int.ediv_one, BitVec.toNat_ofInt]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have same : (byteOf n ∘ Nat.succ) = byteOf (n / 256) := funext fun i => byteOf_succ n i
    rw [same]
    simp only [unsignedOf, List.foldr_cons] at rest ⊢
    rw [Int.natCast_add, Int.natCast_mul, rest, first, Nat.pow_succ, Nat.mul_comm (256 ^ count), Int.natCast_mul, Int.emod_def n (_ * _), Int.emod_def (n / 256),
      ← Int.ediv_ediv_of_nonneg (by omega), Int.mul_assoc]
    generalize ((256 ^ count : Nat) : Int) * _ = above
    omega

/-- The same with a sign, if there is room for the number and its sign: the number itself. -/
theorem signedOf_bytes {n : Int} {count : Nat} (low : -(256 ^ count : Nat) ≤ 2 * n) (high : 2 * n < (256 ^ count : Nat)) :
    signedOf ((List.range count).map (byteOf n)) = n := by
  have rest := unsignedOf_bytes n count
  have some : 0 < 256 ^ count := Nat.pow_pos (by decide)
  simp only [signedOf, List.length_map, List.length_range]
  generalize unsignedOf ((List.range count).map (byteOf n)) = u at rest ⊢
  generalize 256 ^ count = m at *
  by_cases below : n < 0
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at rest
    split <;> omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at rest
    split <;> omega

/-- Out of the lowest byte first, or the highest one, comes the same list. -/
theorem lowest_first (n : Int) (count : Nat) (isBigEndian : Bool) :
    (if isBigEndian then (bytesOf n count isBigEndian).toList.reverse else (bytesOf n count isBigEndian).toList) = (List.range count).map (byteOf n) := by
  cases isBigEndian <;> simp [bytesOf]

/-- A number that is written as bytes and read again is the same. -/
theorem ofBytes_toBytes {a : BigInteger} (h : bitLength a.value ≤ 2147483583) (isBigEndian : Bool) : ofBytes (toBytes a isBigEndian) false isBigEndian = .value a := by
  have size : (toBytes a isBigEndian).size ≤ 268435448 := by simp only [toBytes, size_bytesOf]; omega
  have read := ofBytes_signed size isBigEndian
  obtain ⟨b, e, same⟩ := (Outcome.returns_iff _ _).1 read
  rw [e]
  congr 1
  apply ext
  rw [same, toBytes, lowest_first]
  have bounds := (bitLength_le (n := a.value) (bits := 8 * (bitLength a.value / 8) + 7)).1 (by omega)
  have wide : 256 ^ (bitLength a.value / 8 + 1) = 2 * 2 ^ (8 * (bitLength a.value / 8) + 7) := by
    rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_succ']; congr 1
  apply signedOf_bytes <;> rw [wide] <;> omega

/-- The same without a sign. -/
theorem ofBytes_toUnsignedBytes {a : BigInteger} (positive : 0 ≤ a.value) (isBigEndian : Bool) :
    (toUnsignedBytes a isBigEndian).bind (fun bytes => ofBytes bytes true isBigEndian) = .value a := by
  have fits := a.fits
  have bits : bitLength a.value ≤ 2147483584 := by unfold bitLength; unfold Fits at fits; split <;> split <;> omega
  simp only [toUnsignedBytes, ite_eq_right (Int.not_lt.2 positive), Outcome.value_bind]
  have size : (bytesOf a.value (max 1 ((bitLength a.value + 7) / 8)) isBigEndian).size ≤ 268435448 := by simp only [size_bytesOf]; omega
  obtain ⟨b, e, same⟩ := (Outcome.returns_iff _ _).1 (ofBytes_unsigned size isBigEndian)
  rw [e]
  congr 1
  apply ext
  rw [same, lowest_first, unsignedOf_bytes]
  have bounds := (bitLength_le (n := a.value) (bits := 8 * max 1 ((bitLength a.value + 7) / 8))).1 (by omega)
  rw [Nat.pow_mul] at bounds
  exact Int.emod_eq_of_lt positive bounds.2

end BigInteger

/-! ### Counts of bits

What `System.Numerics.BitOperations` counts. The processor has instructions for it, and .NET uses them where they are. Here is what they count.
-/

namespace BitOperations

/-- How many of the `2 ^ k` bits from the bit `first` on are 1: as many as in the lower half of them and in the upper half together. -/
def ones {w : Nat} (x : BitVec w) : (k first : Nat) → BitVec 32
  | 0, first => bif x.getLsbD first then 1#32 else 0#32
  | k + 1, first => ones x k first + ones x k (first + 2 ^ k)

/-- How many zeros a number with `w` bits has above its highest 1, when only its lowest `n` bits can have one. Without any it is `w`. -/
def zerosAbove {w : Nat} (x : BitVec w) : (n : Nat) → BitVec 32
  | 0 => BitVec.ofNat 32 w
  | n + 1 => bif x.getLsbD n then BitVec.ofNat 32 (w - 1 - n) else zerosAbove x n

/-- The place of the lowest 1 from the bit `first` on, with `left` bits to look at. Without any it is the place behind them. -/
def zerosBelow {w : Nat} (x : BitVec w) : (left first : Nat) → BitVec 32
  | 0, first => BitVec.ofNat 32 first
  | left + 1, first => bif x.getLsbD first then BitVec.ofNat 32 first else zerosBelow x left (first + 1)

def popCount32 (x : BitVec 32) : BitVec 32 := ones x 5 0
def popCount64 (x : BitVec 64) : BitVec 32 := ones x 6 0

/-- `LeadingZeroCount`. Of zero it is 32, and 64 for the longer number. -/
def leadingZeros32 (x : BitVec 32) : BitVec 32 := zerosAbove x 32
def leadingZeros64 (x : BitVec 64) : BitVec 32 := zerosAbove x 64

/-- `TrailingZeroCount`. Of zero it is 32, and 64 for the longer number. -/
def trailingZeros32 (x : BitVec 32) : BitVec 32 := zerosBelow x 32 0
def trailingZeros64 (x : BitVec 64) : BitVec 32 := zerosBelow x 64 0

end BitOperations

/-- What bits that stand for no number give. Nothing else is known of it, not even whether other such bits give the same: `Math.Pow` can tell. -/
opaque Double.noNumber (n : BitVec 64) : { a : Double // 0x7ff0000000000000#64 < a.bits &&& 0x7fffffffffffffff#64 } := ⟨⟨0xfff8000000000000#64⟩, by decide⟩

/-- The `double` with these bits. -/
def Double.ofBits (n : BitVec 64) : Double := if 0x7ff0000000000000#64 < n &&& 0x7fffffffffffffff#64 then (Double.noNumber n).val else ⟨n⟩

/-! ### Two places and not one

A method that writes to one of two arrays does something else when both are one. A model has the content of each, and does not know that. So the model of such a method has a second name,
which ends in `.when` and asks for this condition. Nothing can prove it, so it stands in every theorem that uses the name.
-/

/-- In every call that a theorem speaks about, what two parameters of the method have at the beginning are two places that share nothing: not one array, list, object or variable, neither in the other, and no two spans that overlap. A parameter goes by its name in the code, and a field of it as in `"rows.Upper"`. -/
opaque DifferentPlaces (first second : String) : Prop

/-! ### Objects behind an interface

What a model has for such an object is what its properties give. A class can do anything in a property, so this is right only for an object whose properties give the same each time. That,
too, stands in every theorem about such a method.
-/

/-- In every call that a theorem speaks about, each property of every object that the method is given behind this interface gives the same whenever it is asked, from the beginning of the call on, throws nothing and changes nothing. The same holds for the objects that these properties give. The interface goes by its name in the code. -/
opaque SteadyProperties (type : String) : Prop

/-! ### Big integers within the limit

In .NET 10 and .NET 11, `new BigInteger(bytes)` can make a number of more than 2147483584 bits from a long array, and in .NET 11 `<<` and `>>` can do the same.
A model has `Dotnet.BigInteger` for numbers within that limit only. So the model of a method that may make a larger one has a second name ending in `.when`, which asks for this condition.
Nothing can prove it, so it stands in every theorem that uses the name.
-/

/-- In every call that a theorem speaks about, every `BigInteger` made from bytes or by a shift in this method and those it calls has at most 2147483584 bits. -/
opaque BigIntegersFit : Prop

/-! ### Objects of a derived class

A call of a virtual method runs the method that the class of the object has. For an object that a method is given, the code says only from which class it is derived. The model speaks about
the class that the code names, and that stands in every theorem about such a method.
-/

/-- In every call that a theorem speaks about, each object that the method is given as one of this class is of exactly this class, and not of one derived from it. This holds for its parameters, for the object that it is called on, for all that is in them, and for what properties of an interface give. The class goes by its name in the code. -/
opaque ExactClass (type : String) : Prop

/-! ### Dictionaries

A dictionary is the pairs that were written into it, in their order. For each key it has the value that was written last. Two texts are one key when they have the same letters. A dictionary that
was made with a comparer of its own can say something else, and nothing in its type tells. So the model of a method that is given a dictionary and looks for a key has a second name ending in
`.when`, which asks that there is no such comparer.
-/

/-- What a dictionary has for a key, or `none`. -/
def lookup {K V : Type} [DecidableEq K] (pairs : Array (K × V)) (key : K) : Option V :=
  pairs.foldl (fun found pair => if pair.1 = key then some pair.2 else found) none

@[simp] theorem lookup_empty {K V : Type} [DecidableEq K] (key : K) : lookup (#[] : Array (K × V)) key = none := by simp [lookup]

/-- What was written last is what is found. -/
@[simp] theorem lookup_push {K V : Type} [DecidableEq K] (pairs : Array (K × V)) (written : K × V) (key : K) :
    lookup (pairs.push written) key = if written.1 = key then some written.2 else lookup pairs key := by simp [lookup]

/-- In every call that a theorem speaks about, each dictionary in which this method or one that it calls looks for a key or writes one was made without a comparer of its own, or with one that says the same, never fails and
changes nothing. -/
opaque UsualKeys : Prop

/-! ### `float`

What is said above about a `double` goes for a `float`, too: its calculations are unknown, and only that they are the same ones can be proved. .NET rounds each step to a `float`.
-/

/-- A `float` by its bits. As with a `double`, many of them stand for no number, and nothing here says which of these a calculation gives. -/
structure Single where
  bits : BitVec 32

instance : Inhabited Single := ⟨⟨0#32⟩⟩

/-- A `float` as a `double`. -/
opaque Double.ofSingle (a : Single) : Double

namespace Single
opaque add (a b : Single) : Single
opaque sub (a b : Single) : Single
opaque mul (a b : Single) : Single
opaque div (a b : Single) : Single
opaque rem (a b : Single) : Single
opaque neg (a : Single) : Single
opaque eq (a b : Single) : Bool
opaque lt (a b : Single) : Bool
/-- Whether one of the two is not a number. -/
opaque unordered (a b : Single) : Bool
/-- Whether it is a number, and not without an end. -/
opaque isFinite (a : Single) : Bool
opaque ofInt64 (n : BitVec 64) : Single
opaque ofUInt64 (n : BitVec 64) : Single
opaque toInt32 (a : Single) : BitVec 32
opaque toInt64 (a : Single) : BitVec 64
/-- The nearest one: what `(float)x` gives for a `double`. -/
opaque ofDouble (a : Double) : Single
opaque abs (a : Single) : Single
opaque sqrt (a : Single) : Single
opaque floor (a : Single) : Single
opaque ceiling (a : Single) : Single
opaque truncate (a : Single) : Single
opaque round (a : Single) : Single
opaque exp (a : Single) : Single
opaque log (a : Single) : Single
opaque log10 (a : Single) : Single
opaque pow (a b : Single) : Single
opaque roundTo (a : Single) (digits : BitVec 32) : Outcome Single
opaque max (a b : Single) : Single
opaque min (a b : Single) : Single
opaque sin (a : Single) : Single
opaque cos (a : Single) : Single
opaque tan (a : Single) : Single
opaque asin (a : Single) : Single
opaque acos (a : Single) : Single
opaque atan (a : Single) : Single
opaque sinh (a : Single) : Single
opaque cosh (a : Single) : Single
opaque tanh (a : Single) : Single
opaque cbrt (a : Single) : Single
opaque log2 (a : Single) : Single
opaque atan2 (a b : Single) : Single

/-- What `Array.Sort` makes of an array. Nothing is known of the order, only that the same array always gives the same, and that it has the same elements. -/
opaque sorted (a : Array Single) : { b : Array Single // b.toList.Perm a.toList } := ⟨a, .refl _⟩

/-- The elements of an array in the order in which `Array.Sort` puts them. -/
def sort (a : Array Single) : Array Single := (sorted a).val

theorem sort_perm (a : Array Single) : (sort a).toList.Perm a.toList := (sorted a).property

@[simp] theorem size_sort (a : Array Single) : (sort a).size = a.size := by simpa using (sort_perm a).length_eq

end Single

/-- What bits that stand for no number give. Nothing else is known of it, not even whether other such bits give the same: `MathF.Pow` can tell. -/
opaque Single.noNumber (n : BitVec 32) : { a : Single // 0x7f800000#32 < a.bits &&& 0x7fffffff#32 } := ⟨⟨0xffc00000#32⟩, by decide⟩

/-- What `BitConverter.UInt32BitsToSingle` gives. -/
def Single.ofBits (n : BitVec 32) : Single := if 0x7f800000#32 < n &&& 0x7fffffff#32 then (Single.noNumber n).val else ⟨n⟩

/-! ### Characters

`char.IsLetter` and its relatives have a table for the first characters, and that is in the model of a method that asks them. For all others .NET has tables that grow with Unicode, from one version to the next.
-/

namespace Unicode
/-- The number of the `UnicodeCategory` that .NET has for the character with this number. Only that it is always the same is known. -/
opaque category (code : BitVec 32) : BitVec 32

/-- Which characters are white space, for all of them. -/
def isWhiteSpace (c : BitVec 16) : Bool :=
  (0x9#16).ule c && c.ule 0xd#16 || c == 0x20#16 || c == 0x85#16 || c == 0xa0#16 || c == 0x1680#16 || (0x2000#16).ule c && c.ule 0x200a#16 ||
    c == 0x2028#16 || c == 0x2029#16 || c == 0x202f#16 || c == 0x205f#16 || c == 0x3000#16
end Unicode

/-! ### Sorting

`OrderBy` and its relatives, and `Array.Sort` of whole numbers. The first leave elements with equal keys as they stand. `Array.Sort` does not, but whole numbers that are equal are the same. So there is one result only, whatever way
.NET goes to it.
-/

/-- The other way round: the largest first. -/
def down {κ : Type} (le : κ → κ → Bool) (a b : κ) : Bool := le b a

/-- Puts an element with its key into a list that is in order. It goes before those with an equal key. -/
def insertByKey {κ α : Type} (le : κ → κ → Bool) (x : κ × α) : List (κ × α) → List (κ × α)
  | [] => [x]
  | y :: rest => if le x.1 y.1 then x :: y :: rest else y :: insertByKey le x rest

/-- The elements of an array in the order of their keys. Those with equal keys stay as they stand. A model always has one key for each element. -/
def sortBy {κ α : Type} (le : κ → κ → Bool) (keys : Array κ) (a : Array α) : Array α :=
  if keys.size = a.size then (((keys.toList.zip a.toList).foldr (insertByKey le) []).map Prod.snd).toArray else a

theorem insertByKey_perm {κ α : Type} (le : κ → κ → Bool) (x : κ × α) (l : List (κ × α)) : (insertByKey le x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y rest ih =>
    unfold insertByKey
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y rest)

theorem foldr_insertByKey_perm {κ α : Type} (le : κ → κ → Bool) (l : List (κ × α)) : (l.foldr (insertByKey le) []).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x rest ih => exact (insertByKey_perm le x _).trans (ih.cons x)

/-- All elements are still there. -/
theorem sortBy_perm {κ α : Type} (le : κ → κ → Bool) (keys : Array κ) (a : Array α) : (sortBy le keys a).toList.Perm a.toList := by
  unfold sortBy
  split
  · next h =>
    have := (foldr_insertByKey_perm le (keys.toList.zip a.toList)).map Prod.snd
    rw [List.map_snd_zip (by simp [h])] at this
    simpa using this
  · exact .refl _

@[simp] theorem size_sortBy {κ α : Type} (le : κ → κ → Bool) (keys : Array κ) (a : Array α) : (sortBy le keys a).size = a.size := by
  simpa using (sortBy_perm le keys a).length_eq

@[simp] theorem mem_sortBy {κ α : Type} (le : κ → κ → Bool) (keys : Array κ) (a : Array α) (x : α) : x ∈ sortBy le keys a ↔ x ∈ a := by
  simpa using (sortBy_perm le keys a).mem_iff (a := x)

/-- `false` stands before `true`. -/
def boolLe (a b : Bool) : Bool := !a || b

/-- What is no number stands before all numbers, and `0.0` and `-0.0` are equal. -/
def Double.sortsBefore (a b : Double) : Bool := unordered a a || !unordered a b && !lt b a
def Single.sortsBefore (a b : Single) : Bool := unordered a a || !unordered a b && !lt b a
def Decimal.le (a b : Decimal) : Bool := !lt b a

/-! ### One memory

A model of the second kind has a memory. An object is a number there, and null is 0. Two variables with one object have the same number, so what is written through one is read through the other, and nobody has to
know who else has it. Such a model is called `NAME.inMemory`. It is given the memory at the beginning of the call, and gives it back as it is at the end, also when the call throws.
-/

/-- What stands in one cell of an object. A field is a cell, and so are all elements of an array of numbers together. -/
inductive Cell where
  /-- There is no such cell, or nothing is known about it. -/
  | nothing
  /-- So many bytes. They are one number, the first byte the lowest, as x64 and Arm64 have it. -/
  | bytes (size : Nat) (bits : Nat)
  /-- An object, or null. -/
  | object (number : BitVec 64)
  /-- A `ref`: an object, one of its cells, and how many bytes behind the beginning of that. Only a variable of a method can have one. -/
  | place (object cell offset : BitVec 64)
  /-- The method that a delegate calls. The object that it calls it on stands in the cell before. -/
  | code (method : String)

/-- An object, an array, a text, the static fields of a type, or the variables of a method that a `ref` leads to. -/
structure Object where
  /-- The full name of its type. Empty where there is no object. -/
  type : String
  /-- How many elements an array has, or characters a text. -/
  length : BitVec 32
  cells : BitVec 64 → Cell

instance : Inhabited Object := ⟨⟨"", 0#32, fun _ => .nothing⟩⟩

structure Memory where
  objects : BitVec 64 → Object
  /-- The number that the next new object gets. -/
  next : BitVec 64
  /-- The same for the variables of methods. These numbers go down, and none is given twice: a `ref` to a variable of a method that has ended leads nowhere. -/
  top : BitVec 64
  /-- How often a method has met something that nobody can know. It only grows, so what is not known at one time says nothing about another time, also where everything else is as it was. -/
  asked : Nat
  /-- How many times this thread has entered the lock of an object and not left it yet. -/
  locks : BitVec 64 → Nat
  /-- For the number of each `DependentHandle` that is there, its target and its dependent object. A `ConditionalWeakTable` is made of them. -/
  handles : BitVec 64 → Option (BitVec 64 × BitVec 64)

/-- The object with the static fields of a type. It is always the same one. -/
opaque staticsOf (type : String) : BitVec 64

/-- The object that a text in the code of an assembly is. It is always the same one. -/
opaque literal (assembly : String) (text : Text) : BitVec 64

/-- The object that bytes in the file of an assembly are, such as a table of numbers. It is always the same one. -/
opaque dataOf (name : String) : BitVec 64

/-- How many bytes a struct takes that has objects among its fields. .NET puts them in an order of its own, and always the same one. -/
opaque bytesOf (type : String) : BitVec 32

/-- What `RuntimeHelpers.GetHashCode` gives for an object, and `GetHashCode` for one whose class has none of its own. It is the same each time, and two objects can have the same one. -/
opaque identityHash (object : BitVec 64) : BitVec 32

/-- How a call ends that works in a memory. -/
inductive End (α : Type) where
  | value (result : α) (memory : Memory)
  /-- The exception is an object, too. Its type is in the memory. -/
  | throws (exception : BitVec 64) (memory : Memory)
  /-- The call has read or written outside of an array, or a reference as if it were a number. .NET does not look, and may then read anything, write over anything or end the program, at once or later. So this is no
  answer, and every claim about an answer is false of it: who proves one has to prove that no way leads here. -/
  | lost

/-- Goes on after a call, once with its result and once with its exception. After a lost one nobody knows anything. -/
def Outcome.andThen {α β : Type} (call : Outcome (End α)) (next : α → Memory → Outcome β) (failed : BitVec 64 → Memory → Outcome β) (lost : Outcome β) : Outcome β :=
  call.bind fun ending =>
    match ending with
    | .value a m => next a m
    | .throws e m => failed e m
    | .lost => lost

/-- Goes on after a call with its result, and leaves its exception to the caller. -/
def Outcome.goOn {α β : Type} (call : Outcome (End α)) (next : α → Memory → Outcome (End β)) : Outcome (End β) :=
  call.andThen next (fun e m => .value (.throws e m)) (.value .lost)

/-- The call returns, and the claim holds of its result and of the memory after it. -/
def Outcome.gives {α : Type} (call : Outcome (End α)) (claim : α → Memory → Prop) : Prop :=
  match call with
  | .value (.value a m) => claim a m
  | _ => False

/-- If the call returns, the claim holds of its result and of the memory after it. A call that may be lost has no such claim. -/
def Outcome.ifGives {α : Type} (call : Outcome (End α)) (claim : α → Memory → Prop) : Prop :=
  match call with
  | .value (.value a m) => claim a m
  | .value .lost => False
  | _ => True

namespace Cell

/-- Whether these bytes are there. -/
def holds : Cell → (offset size : Nat) → Bool
  | bytes all _, offset, size => decide (offset + size ≤ all)
  | _, _, _ => false

/-- The number of `w` bits that begins at a byte. -/
def read (w : Nat) : Cell → (offset : Nat) → BitVec w
  | bytes _ bits, offset => BitVec.ofNat w (bits >>> (8 * offset))
  | _, _ => 0#w

/-- The cell with another number of `w` bits there. -/
def write {w : Nat} (value : BitVec w) : Cell → (offset : Nat) → Cell
  | bytes size bits, offset => bytes size ((bits ^^^ (bits >>> (8 * offset) % 2 ^ w) <<< (8 * offset)) ||| value.toNat <<< (8 * offset))
  | other, _ => other

def number : Cell → BitVec 64
  | .object number => number
  | _ => 0#64

def isObject : Cell → Bool
  | .object _ => true
  | _ => false

def isPlace : Cell → Bool
  | .place _ _ _ => true
  | _ => false

def placeOf : Cell → BitVec 64 × BitVec 64 × BitVec 64
  | .place o c x => (o, c, x)
  | _ => (0#64, 0#64, 0#64)

end Cell

namespace Memory

/-- What one cell of one object has. -/
def cellAt (m : Memory) (object cell : BitVec 64) : Cell := (m.objects object).cells cell

/-- The memory with another cell. -/
def set (m : Memory) (object cell : BitVec 64) (content : Cell) : Memory :=
  { m with objects := fun o => if o = object then { m.objects o with cells := fun c => if c = cell then content else (m.objects o).cells c } else m.objects o }

/-- Whether an access to `size` bytes there stays inside of one cell with numbers. -/
def holds (m : Memory) (object cell offset size : BitVec 64) : Bool := (m.cellAt object cell).holds offset.toNat size.toNat

/-- Whether an object or null stands there. -/
def holdsObject (m : Memory) (object cell offset : BitVec 64) : Bool := (m.cellAt object cell).isObject && decide (offset = 0#64)

/-- Whether a `ref` stands there. -/
def holdsPlace (m : Memory) (object cell offset : BitVec 64) : Bool := (m.cellAt object cell).isPlace && decide (offset = 0#64)

def read8 (m : Memory) (object cell offset : BitVec 64) : BitVec 8 := (m.cellAt object cell).read 8 offset.toNat
def read16 (m : Memory) (object cell offset : BitVec 64) : BitVec 16 := (m.cellAt object cell).read 16 offset.toNat
def read32 (m : Memory) (object cell offset : BitVec 64) : BitVec 32 := (m.cellAt object cell).read 32 offset.toNat
def read64 (m : Memory) (object cell offset : BitVec 64) : BitVec 64 := (m.cellAt object cell).read 64 offset.toNat
def read128 (m : Memory) (object cell offset : BitVec 64) : BitVec 128 := (m.cellAt object cell).read 128 offset.toNat
/-- The object that stands in a cell. Null is 0. -/
def readObject (m : Memory) (object cell : BitVec 64) : BitVec 64 := (m.cellAt object cell).number
def readPlace (m : Memory) (object cell : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 := (m.cellAt object cell).placeOf

def write8 (m : Memory) (object cell offset : BitVec 64) (value : BitVec 8) : Memory := m.set object cell ((m.cellAt object cell).write value offset.toNat)
def write16 (m : Memory) (object cell offset : BitVec 64) (value : BitVec 16) : Memory := m.set object cell ((m.cellAt object cell).write value offset.toNat)
def write32 (m : Memory) (object cell offset : BitVec 64) (value : BitVec 32) : Memory := m.set object cell ((m.cellAt object cell).write value offset.toNat)
def write64 (m : Memory) (object cell offset : BitVec 64) (value : BitVec 64) : Memory := m.set object cell ((m.cellAt object cell).write value offset.toNat)
def write128 (m : Memory) (object cell offset : BitVec 64) (value : BitVec 128) : Memory := m.set object cell ((m.cellAt object cell).write value offset.toNat)
def writeObject (m : Memory) (object cell value : BitVec 64) : Memory := m.set object cell (.object value)
def writePlace (m : Memory) (object cell : BitVec 64) (value : BitVec 64 × BitVec 64 × BitVec 64) : Memory := m.set object cell (.place value.1 value.2.1 value.2.2)

/-- The memory after a question that nobody can answer. -/
def ask (m : Memory) : Memory := { m with asked := m.asked + 1 }

/-- Whether something is so that only the system knows, or the runtime. The text says for the reader what was asked. -/
opaque says (m : Memory) (question : String) : Bool

/-- A number that only the system knows, or the runtime. -/
opaque answer64 (m : Memory) (question : String) : BitVec 64

/-- Where a cell stands in the memory of the process. The collector may move an object, so nobody knows it from one time to the next. No processor of today gives a program more than 56 bits. -/
opaque whereIs (m : Memory) (object cell : BitVec 64) : BitVec 56

/-- The address of a cell, and 0 for null. -/
def addressOf (m : Memory) (object cell : BitVec 64) : BitVec 64 := if object = 0#64 then 0#64 else (m.whereIs object cell).setWidth 64

/-- What stands in bytes that nobody has written: between two fields of a struct, or in a variable that .NET does not clear. -/
opaque leftover (m : Memory) (object cell offset : BitVec 64) : Nat

/-- The memory when nobody knows any more what stands in `size` bytes. -/
def forget (m : Memory) (object cell offset size : BitVec 64) : Memory :=
  m.ask.set object cell ((m.cellAt object cell).write (BitVec.ofNat (8 * size.toNat) (m.leftover object cell offset)) offset.toNat)

/-- How many elements an array has. -/
def length (m : Memory) (object : BitVec 64) : BitVec 32 := (m.objects object).length

/-- Whether an object is of exactly this type. Null is of none. -/
def isOf (m : Memory) (object : BitVec 64) (type : String) : Bool := decide ((m.objects object).type = type)

/-- The memory with a new object, which has the number `m.next`. -/
def add (m : Memory) (type : String) (length : BitVec 32) (cells : BitVec 64 → Cell) : Memory :=
  { m with objects := fun o => if o = m.next then ⟨type, length, cells⟩ else m.objects o, next := m.next + 1#64 }

/-- `new` for a class, before its constructor runs. -/
def addObject (m : Memory) (type : String) (cells : List Cell) : Memory := m.add type 0#32 fun c => cells.getD c.toNat .nothing

/-- `new` for an array of numbers, or of structs of numbers. An element has so many bytes. -/
def addNumbers (m : Memory) (type : String) (size : BitVec 64) (length : BitVec 32) : Memory :=
  m.add type length fun c => if c = 0#64 then .bytes (size.toNat * length.toNat) 0 else .nothing

/-- `new` for any other array. Each element has these cells. -/
def addArray (m : Memory) (type : String) (cells : List Cell) (length : BitVec 32) : Memory :=
  m.add type length fun c => if c.toNat < length.toNat * cells.length then cells.getD (c.toNat % cells.length) .nothing else .nothing

/-- The memory with a text at `m.next`. Behind the last character stands a zero. -/
def addText (m : Memory) (text : Text) : Memory :=
  m.add "string" (BitVec.ofNat 32 text.units.size) fun c =>
    if c = 0#64 then .bytes (2 * (text.units.size + 1)) (text.units.toList.foldr (fun unit rest => unit.toNat + 65536 * rest) 0) else .nothing

/-- The memory with a new text of so many characters, all of them zeros. .NET writes to it, or lets other code write to it, before it gives it to anybody as a text: `finishText`. Until then it is no `string`, and every call that nobody
knows can change it. -/
def addBlankText (m : Memory) (length : BitVec 32) : Memory :=
  m.add "a text that is being made" length fun c => if c = 0#64 then .bytes (2 * (length.toNat + 1)) 0 else .nothing

/-- What a text says that .NET makes for a message or takes from its resources. -/
opaque unknownText (m : Memory) : Text

/-- Whether .NET makes a new object for such a text. It keeps some that it needs again. -/
opaque makesText (m : Memory) : Bool

/-- The object that it is if not. -/
opaque keptText (m : Memory) : BitVec 64

/-- The object that such a text is. -/
def givenText (m : Memory) : BitVec 64 := if m.makesText then m.next else m.keptText

/-- The memory after .NET has given such a text. -/
def giveText (m : Memory) : Memory := m.ask.addText m.unknownText

/-- An exception that the runtime makes. What is in it is not known. -/
def addThrown (m : Memory) (type : String) : Memory := m.add type 0#32 fun _ => .nothing

/-- The memory when nobody knows any more what these cells have in them. .NET notes in an exception where it was thrown. -/
def forgetCells (m : Memory) (object first count : BitVec 64) : Memory :=
  { m with objects := fun o => if o = object then { m.objects o with cells := fun c => if (c - first).toNat < count.toNat then .nothing else (m.objects o).cells c } else m.objects o }

/-- `Array.Clone`: a new array that has in it what the other one has. -/
def addCopy (m : Memory) (source : BitVec 64) : Memory := m.add (m.objects source).type (m.objects source).length (m.objects source).cells

/-- A new delegate of a method. For a static one there is no object. -/
def addDelegate (m : Memory) (type : String) (object : BitVec 64) (method : String) : Memory :=
  m.add type 0#32 fun c => if c = 0#64 then .object object else if c = 1#64 then .code method else .nothing

/-- Whether a delegate calls exactly this method. -/
def isCode (m : Memory) (delegate : BitVec 64) (method : String) : Bool :=
  match m.cellAt delegate 1#64 with
  | .code name => decide (name = method)
  | _ => false

/-- The memory with the bytes that stand in the file of an assembly. Nobody can write to them, so they are the same each time. -/
def withData (m : Memory) (name : String) (cells : List Cell) : Memory :=
  { m with objects := fun o => if o = dataOf name then ⟨"a table in a file", 0#32, fun c => cells.getD c.toNat .nothing⟩ else m.objects o }

/-- The memory after this thread has entered the lock of an object. -/
def enter (m : Memory) (object : BitVec 64) : Memory := { m with locks := fun o => if o = object then m.locks o + 1 else m.locks o }

/-- The memory after this thread has left it once. -/
def exit (m : Memory) (object : BitVec 64) : Memory := { m with locks := fun o => if o = object then m.locks o - 1 else m.locks o }

/-- Whether this thread has the lock of an object. -/
def isEntered (m : Memory) (object : BitVec 64) : Bool := decide (m.locks object ≠ 0)

/-- The number that .NET gives a new `DependentHandle`. It is not 0, and nobody knows it before. -/
opaque anyHandle (m : Memory) : BitVec 56

/-- The same with 64 bits. -/
def newHandle (m : Memory) : BitVec 64 := m.anyHandle.setWidth 64 + 1#64

/-- The memory with a `DependentHandle` that has this number, or with other objects in it. The number 0 stands for none. -/
def setHandle (m : Memory) (handle target dependent : BitVec 64) : Memory :=
  if handle = 0#64 then m else { m with handles := fun h => if h = handle then some (target, dependent) else m.handles h }

/-- The memory without a `DependentHandle`. -/
def freeHandle (m : Memory) (handle : BitVec 64) : Memory := { m with handles := fun h => if h = handle then none else m.handles h }

/-- Whether there is a `DependentHandle` with this number. -/
def isHandle (m : Memory) (handle : BitVec 64) : Bool := (m.handles handle).isSome

/-- The object that a `DependentHandle` was made for. The collector may have taken it. -/
def targetOf (m : Memory) (handle : BitVec 64) : BitVec 64 := ((m.handles handle).getD (0#64, 0#64)).1

/-- The object that a `DependentHandle` keeps as long as its target is there. -/
def dependentOf (m : Memory) (handle : BitVec 64) : BitVec 64 := ((m.handles handle).getD (0#64, 0#64)).2

/-- So many bytes as one number. -/
def readBytes (m : Memory) (object cell offset count : BitVec 64) : BitVec (8 * count.toNat) := (m.cellAt object cell).read (8 * count.toNat) offset.toNat

/-- The memory after a copy of so many bytes. All are read before the first is written, so the two places may lie over each other. -/
def copy (m : Memory) (object cell offset source cell' offset' count : BitVec 64) : Memory :=
  m.set object cell ((m.cellAt object cell).write (m.readBytes source cell' offset' count) offset.toNat)

/-- The memory with zeros in so many bytes. -/
def clear (m : Memory) (object cell offset count : BitVec 64) : Memory := m.set object cell ((m.cellAt object cell).write (0#(8 * count.toNat)) offset.toNat)

/-- A number of `size` bytes, so many times one behind the other. -/
def repeated (value : Nat) (size : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => value + 2 ^ (8 * size) * repeated value size count

/-- The memory with one number of `size` bytes in so many elements. -/
def fill (m : Memory) (object cell offset value size count : BitVec 64) : Memory :=
  m.set object cell ((m.cellAt object cell).write (BitVec.ofNat (8 * (size.toNat * count.toNat)) (repeated value.toNat size.toNat count.toNat)) offset.toNat)

/-- Whether so many bytes are the same in two places. -/
def sameBytes (m : Memory) (object cell offset other cell' offset' count : BitVec 64) : Bool :=
  decide (m.readBytes object cell offset count = m.readBytes other cell' offset' count)

/-- Whether so many cells stand there in an array of this type, of which each element has `each`. -/
def holdsCells (m : Memory) (object : BitVec 64) (type : String) (cell offset count each : BitVec 64) : Bool :=
  m.isOf object type && decide (offset = 0#64) && decide (cell.toNat + count.toNat ≤ (m.length object).toNat * each.toNat)

/-- The memory after a copy of so many cells from one array to another, or inside of one. -/
def copyCells (m : Memory) (object cell source cell' count : BitVec 64) : Memory :=
  { m with objects := fun o =>
      if o = object then { m.objects o with cells := fun c => if (c - cell).toNat < count.toNat then m.cellAt source (cell' + (c - cell)) else (m.objects o).cells c } else m.objects o }

/-- The memory with elements that are as in a new array. Each has these cells. -/
def clearCells (m : Memory) (object cell count : BitVec 64) (cells : List Cell) : Memory :=
  { m with objects := fun o =>
      if o = object then { m.objects o with cells := fun c => if (c - cell).toNat < count.toNat then cells.getD ((c - cell).toNat % cells.length) .nothing else (m.objects o).cells c } else m.objects o }

/-- Whether two texts have the same characters, or both are null. -/
def sameText (m : Memory) (a b : BitVec 64) : Bool :=
  decide (a = b) || (decide (a ≠ 0#64) && decide (b ≠ 0#64) && decide (m.length a = m.length b) &&
    m.sameBytes a 0#64 0#64 b 0#64 0#64 (2#64 * (m.length a).setWidth 64))

/-- Whether objects of the first type are of the second one as well, where the model does not say so. -/
opaque isBelow (type above : String) : Bool

/-- Whether an object is of a type or of one below it: of a class that is derived from it, or has the interface. Of some types the model knows that they are below it, and of some that they are not. -/
def isKind (m : Memory) (object : BitVec 64) (type : String) (yes no : List String) : Bool :=
  if (m.objects object).type = type then true else if yes.contains (m.objects object).type then true else if no.contains (m.objects object).type then false
  else isBelow (m.objects object).type type

/-- Room for the variables of a method that a `ref` leads to. It has the number `m.top`. -/
def push (m : Memory) (cells : List Cell) : Memory :=
  { m with objects := fun o => if o = m.top then ⟨"variables", 0#32, fun c => cells.getD c.toNat .nothing⟩ else m.objects o, top := m.top - 1#64 }

/-- So many bytes on the stack, as `stackalloc` reserves them. They have the number `m.top`. -/
def pushBytes (m : Memory) (size : BitVec 64) : Memory :=
  { m with objects := fun o => if o = m.top then ⟨"variables", 0#32, fun c => if c = 0#64 then .bytes size.toNat 0 else .nothing⟩ else m.objects o, top := m.top - 1#64 }

/-- The memory without all that a method has reserved on the stack, when `m.top` was `top` at its beginning. -/
def drop (m : Memory) (top : BitVec 64) : Memory := { m with objects := fun o => if m.top < o ∧ o ≤ top then default else m.objects o }

/-- The memory without the variables of a method that ends. -/
def pop (m : Memory) (variables : BitVec 64) : Memory := { m with objects := fun o => if o = variables then default else m.objects o }

end Memory

/-- In every call that a theorem speaks about, no other thread writes to what the method reads, or reads what it writes. A thread that the method starts begins when the method has ended, and one that it waits for ends. A model has this in its name `.when` where the code itself says that other threads may work with the
same objects. Nothing can prove it. -/
opaque OneThread : Prop

/-- What has been given back to an `ArrayPool` is over: nobody who still has the array reads or writes it or gives it back again, and no claim is about it. A model has this in its name `.when` where the code rents an array or
gives one back, since the pool may give the same array to the next who asks. Nothing can prove it. -/
opaque ReturnedArraysRest : Prop

/-! `BitOperations.Crc32C`, one bit after the other. The processor does many at once, and .NET has tables for those that do not. -/

namespace BitOperations

/-- One bit of the CRC with the polynomial 0x1EDC6F41, the lowest first. -/
def crc32CBit (state : BitVec 64) : BitVec 64 := if state.getLsbD 0 then (state >>> 1) ^^^ 0x82f63b78#64 else state >>> 1

def crc32C (bits : Nat) (crc : BitVec 32) (data : BitVec 64) : BitVec 32 := (Nat.repeat crc32CBit bits (crc.setWidth 64 ^^^ data)).setWidth 32

def crc32C8 (crc : BitVec 32) (data : BitVec 8) : BitVec 32 := crc32C 8 crc (data.setWidth 64)
def crc32C16 (crc : BitVec 32) (data : BitVec 16) : BitVec 32 := crc32C 16 crc (data.setWidth 64)
def crc32C32 (crc : BitVec 32) (data : BitVec 32) : BitVec 32 := crc32C 32 crc (data.setWidth 64)
def crc32C64 (crc : BitVec 32) (data : BitVec 64) : BitVec 32 := crc32C 64 crc data

/-- The bits of `value` that stand where `mask` has ones, together at the lowest places. The first `bits` of both are looked at. -/
def gather (value mask : Nat) : (bits : Nat) → Nat
  | 0 => 0
  | bits + 1 => if mask % 2 = 1 then value % 2 + 2 * gather (value / 2) (mask / 2) bits else gather (value / 2) (mask / 2) bits

/-- The lowest bits of `value` at the places where `mask` has ones, and zeros elsewhere. -/
def scatter (value mask : Nat) : (bits : Nat) → Nat
  | 0 => 0
  | bits + 1 => if mask % 2 = 1 then value % 2 + 2 * scatter (value / 2) (mask / 2) bits else 2 * scatter value (mask / 2) bits

/-- `Bmi2.ParallelBitExtract` -/
def gather32 (value mask : BitVec 32) : BitVec 32 := .ofNat 32 (gather value.toNat mask.toNat 32)
def gather64 (value mask : BitVec 64) : BitVec 64 := .ofNat 64 (gather value.toNat mask.toNat 64)

/-- `Bmi2.ParallelBitDeposit` -/
def scatter32 (value mask : BitVec 32) : BitVec 32 := .ofNat 32 (scatter value.toNat mask.toNat 32)
def scatter64 (value mask : BitVec 64) : BitVec 64 := .ofNat 64 (scatter value.toNat mask.toNat 64)

end BitOperations

/-- Whether the processor has a group of instructions, such as `Bmi1.X64`, or does calculations with vectors of a size by itself. The answer is always the same. -/
opaque Processor.has (instructions : String) : Bool

/-- How many bits a page of memory has more than one of 4096 bytes. -/
opaque Processor.morePageBits : Fin 5

/-- `Environment.SystemPageSize`: 4096 bytes on most computers, and up to 65536 on some. -/
def Processor.pageSize : BitVec 32 := 4096#32 <<< Processor.morePageBits.val

/-! Methods that call each other. `Methods` is a structure with a function for each of them. -/

/-- The methods with at most so many calls inside each other. `never` is what they are when no call is left. -/
def callsOfAll {Methods : Type} (most : Nat) (never : Methods) (each : Methods → Methods) : Methods :=
  match most with
  | 0 => never
  | most + 1 => each (callsOfAll most never each)

/-- One of the methods as a program, for `#eval`: with more and more calls until it ends. No proof rests on it. -/
partial def runCallsOfAll {Methods α β : Type} (never : Methods) (each : Methods → Methods) (one : Methods → α → Outcome β) (a : α) (most : Nat) : Outcome β :=
  match one (callsOfAll most never each) a with
  | .unfinished => runCallsOfAll never each one a (2 * most)
  | ended => ended

/-- The same with a number to begin with. -/
def runTogether {Methods α β : Type} (never : Methods) (each : Methods → Methods) (one : Methods → α → Outcome β) (a : α) : Outcome β := runCallsOfAll never each one a 64

open Classical in
/-- One of several methods that call each other: `each` is given what to call. `unfinished` if the calls never end. That the stack of a thread has an end is not in it. -/
@[implemented_by runTogether]
def together {Methods α β : Type} (never : Methods) (each : Methods → Methods) (one : Methods → α → Outcome β) (a : α) : Outcome β :=
  if h : ∃ n, (one (callsOfAll n never each) a).ended then one (callsOfAll (Classical.choose h) never each) a else .unfinished

/-! Vectors. A vector is its blocks of 64 bits, the lowest first, and a block has 8, 4 or 2 lanes, numbers of 8, 16 or 32 bits. What the processor does with all lanes at once, these do with one block. -/

namespace Vector

/-- One of the lanes of a block, the lowest is number 0. -/
def lane (width : Nat) (block : BitVec 64) (i : Nat) : BitVec width := (block >>> (i * width)).setWidth width

/-- The block with some lanes. -/
def ofLanes (width : Nat) (each : Nat → BitVec width) : (count : Nat) → BitVec 64
  | 0 => 0#64
  | count + 1 => ofLanes width each count ||| ((each count).setWidth 64 <<< (count * width))

/-- Each two lanes by themselves. -/
def each (width : Nat) (f : BitVec width → BitVec width → BitVec width) (a b : BitVec 64) : BitVec 64 := ofLanes width (fun i => f (lane width a i) (lane width b i)) (64 / width)

/-- Each lane shifted. Of the number of bits only as many count as are needed for the bits of a lane. -/
def shift (width : Nat) (f : BitVec width → Nat → BitVec width) (a : BitVec 64) (bits : BitVec 32) : BitVec 64 := ofLanes width (fun i => f (lane width a i) (bits.toNat % width)) (64 / width)

/-- What a comparison gives for a lane: all ones, or all zeros. -/
def says (width : Nat) (yes : Bool) : BitVec width := if yes then BitVec.allOnes width else 0#width

/-- The highest bit of each lane, together at the lowest places. -/
def signs (width : Nat) (a : BitVec 64) : BitVec 64 := ofLanes 1 (fun i => BitVec.ofBool (lane width a i).msb) (64 / width)

def add8 := each 8 (· + ·)
def add16 := each 16 (· + ·)
def add32 := each 32 (· + ·)
def sub8 := each 8 (· - ·)
def sub16 := each 16 (· - ·)
def sub32 := each 32 (· - ·)
def mul8 := each 8 (· * ·)
def mul16 := each 16 (· * ·)
def mul32 := each 32 (· * ·)
def eq8 := each 8 fun a b => says 8 (a == b)
def eq16 := each 16 fun a b => says 16 (a == b)
def eq32 := each 32 fun a b => says 32 (a == b)
def ult8 := each 8 fun a b => says 8 (a.ult b)
def ult16 := each 16 fun a b => says 16 (a.ult b)
def ult32 := each 32 fun a b => says 32 (a.ult b)
def slt8 := each 8 fun a b => says 8 (a.slt b)
def slt16 := each 16 fun a b => says 16 (a.slt b)
def slt32 := each 32 fun a b => says 32 (a.slt b)
def shl8 := shift 8 (· <<< ·)
def shl16 := shift 16 (· <<< ·)
def shl32 := shift 32 (· <<< ·)
def ushr8 := shift 8 (· >>> ·)
def ushr16 := shift 16 (· >>> ·)
def ushr32 := shift 32 (· >>> ·)
def sshr8 := shift 8 BitVec.sshiftRight
def sshr16 := shift 16 BitVec.sshiftRight
def sshr32 := shift 32 BitVec.sshiftRight
def signs8 := signs 8
def signs16 := signs 16
def signs32 := signs 32

/-- One number in all lanes. -/
def all8 (a : BitVec 8) : BitVec 64 := ofLanes 8 (fun _ => a) 8
def all16 (a : BitVec 16) : BitVec 64 := ofLanes 16 (fun _ => a) 4
def all32 (a : BitVec 32) : BitVec 64 := ofLanes 32 (fun _ => a) 2

/-- For each byte of `numbers`, the byte with this number in two blocks, or 0 when they have none with it. -/
def pick8 (low high numbers : BitVec 64) : BitVec 64 :=
  ofLanes 8 (fun i => let number := (lane 8 numbers i).toNat; if number < 8 then lane 8 low number else if number < 16 then lane 8 high (number - 8) else 0#8) 8

end Vector

/-! ### Code that nobody knows

A model comes to a call of which nobody can say what it does: the class of an object is known only when the program runs, or the call asks the system, or it is a method of .NET that has no model. It is written as `m.unknown`,
and nothing more is known of it than what is so of every call.
-/

/-- What code gives back that nobody knows. -/
inductive Answer (α : Type) where
  | value (result : α) (after : Memory)
  | throws (exception : BitVec 64) (after : Memory)
  /-- It never ends. -/
  | never

instance {α : Type} : Inhabited (Answer α) := ⟨.never⟩

/-- A cell when nobody knows any more what stands in it. What it is for stays: a number has as many bytes as before, and where an object was, there is an object or null. -/
def Cell.like (new : Cell) : (old : Cell) → Cell
  | bytes size _ => match new with
    | bytes _ bits => bytes size bits
    | _ => bytes size 0
  | object _ => object new.number
  | place _ _ _ => place new.placeOf.1 new.placeOf.2.1 new.placeOf.2.2
  | nothing => nothing
  | code method => code method

/-- Whether nobody can change an object: a text, a delegate, or a table in the file of an assembly. (Of a text that a call may write to, `Memory.afterUnknown` says so.) -/
def Object.isFixed (o : Object) : Bool :=
  decide (o.type = "string") || decide (o.type = "a table in a file") || match o.cells 1#64 with
    | .code _ => true
    | _ => false

namespace Memory

/-- The memory after code has run that nobody knows. Whatever it did, an object keeps its type, its length and its cells, a text says what it said unless it is one of `written`, and a new object gets a number that none had. All else is as in
`after`. -/
def afterUnknown (m after : Memory) (written : Option (List (BitVec 64))) : Memory where
  objects o :=
    if (m.objects o).type = "" then after.objects o
    else if (m.objects o).isFixed && !(decide ((m.objects o).type = "string") && written.all (·.contains o)) then m.objects o
    else ⟨(m.objects o).type, (m.objects o).length, fun c => ((after.objects o).cells c).like ((m.objects o).cells c)⟩
  next := if m.next.toNat ≤ after.next.toNat then after.next else m.next
  top := m.top
  asked := m.asked + 1 + after.asked
  locks := after.locks
  handles := after.handles

/-- What a call does that nobody knows. It depends on all that it is given and on the whole memory, and with that on how often something was asked before: the same call at another time can do something else. -/
opaque answers {α : Type} (m : Memory) (β : Type) (call : String) (arguments : α) : Answer β

/-- A call of which nobody knows what it does. It may give any result, throw any exception or never end, and it may change every object that is there. A text it changes only when it is given a reference with which one can write to it: `written`
has the objects that such references lead to, and `none` stands for any. -/
def unknown {α : Type} (m : Memory) (β : Type) (call : String) (arguments : α) (written : Option (List (BitVec 64)) := some []) : Outcome (End β) :=
  match m.answers β call arguments with
  | .value result after => .value (.value result (m.afterUnknown after written))
  | .throws exception after => .value (.throws exception (m.afterUnknown after written))
  | .never => .unfinished

/-- The memory `m`, but with one object as it was before. A method has made it and given it to nobody, so no call can have changed it. -/
def keep (m before : Memory) (object : BitVec 64) : Memory :=
  { m with objects := fun o => if o = object then before.objects o else m.objects o }

/-- The same for some cells of an object, when a call has only had references to the others. -/
def keepCells (m before : Memory) (object first count : BitVec 64) : Memory :=
  { m with objects := fun o =>
      if o = object then
        ⟨(before.objects o).type, (before.objects o).length, fun c =>
          if first.toNat ≤ c.toNat ∧ c.toNat < first.toNat + count.toNat then (before.objects o).cells c else (m.objects o).cells c⟩
      else m.objects o }

/-- The memory `m`, but with everything that was there as it was. A call that only calculates has changed nothing, and can only have made something new, as the exception that it throws. -/
def keepAll (m before : Memory) : Memory :=
  { m with objects := (fun o => if (before.objects o).type = "" then m.objects o else before.objects o), locks := before.locks, handles := before.handles }

end Memory

/-- A call, and behind it a memory in which some things are as they were. -/
def Outcome.keeping {α : Type} (call : Outcome (End α)) (kept : Memory → Memory) : Outcome (End α) :=
  call.bind fun ending =>
    match ending with
    | .value result m => .value (.value result (kept m))
    | .throws exception m => .value (.throws exception (kept m))
    | .lost => .value .lost

/-! Types as values. -/

/-- The object that .NET has for a type: what `typeof` gives, and `GetType` for an object of the type. It is always the same one. -/
opaque typeOf (type : String) : BitVec 64

/-- What .NET says of a type, such as `IsEnum`. The first number is the object of the type. The second one is that of another type, when the question is about two, and 0 when not. The answer is always the same one. -/
opaque typeSays (type : BitVec 64) (question : String) (other : BitVec 64) : Bool

/-- What belongs to a type, such as its `BaseType` or its `Assembly`: an object, null, or a number. It is always the same one. -/
opaque typeGives (type : BitVec 64) (question : String) : BitVec 64

/-- What `GetType` gives for an object. -/
def Memory.typeOf (m : Memory) (object : BitVec 64) : BitVec 64 := Dotnet.typeOf (m.objects object).type

/-- Whether two objects have the same type. -/
def Memory.isSameType (m : Memory) (first second : BitVec 64) : Bool := decide ((m.objects first).type = (m.objects second).type)

/-! Numbers with a rounding of their own, as bits. -/

/-- The bits of a `double` that is no number. There are many such patterns. Which one it is depends on the processor and on the code that .NET makes, so nobody knows it, and at another time it can be another one. -/
opaque Memory.noNumber64 (m : Memory) (a : Double) : { n : BitVec 64 // 0x7ff0000000000000#64 < n &&& 0x7fffffffffffffff#64 } := ⟨0xfff8000000000000#64, by decide⟩

/-- The same for a `float`. -/
opaque Memory.noNumber32 (m : Memory) (a : Single) : { n : BitVec 32 // 0x7f800000#32 < n &&& 0x7fffffff#32 } := ⟨0xffc00000#32, by decide⟩

/-- The bits of a `double`, as `BitConverter.DoubleToInt64Bits` gives them. -/
def Memory.bitsOfDouble (m : Memory) (a : Double) : BitVec 64 := if 0x7ff0000000000000#64 < a.bits &&& 0x7fffffffffffffff#64 then (m.noNumber64 a).val else a.bits

/-- The bits of a `float`. -/
def Memory.bitsOfSingle (m : Memory) (a : Single) : BitVec 32 := if 0x7f800000#32 < a.bits &&& 0x7fffffff#32 then (m.noNumber32 a).val else a.bits

/-- The memory with a `double` there. -/
def Memory.writeDouble (m : Memory) (object cell offset : BitVec 64) (value : Double) : Memory :=
  if 0x7ff0000000000000#64 < value.bits &&& 0x7fffffffffffffff#64 then m.ask.write64 object cell offset (m.noNumber64 value).val else m.write64 object cell offset value.bits

/-- The memory with a `float` there. -/
def Memory.writeSingle (m : Memory) (object cell offset : BitVec 64) (value : Single) : Memory :=
  if 0x7f800000#32 < value.bits &&& 0x7fffffff#32 then m.ask.write32 object cell offset (m.noNumber32 value).val else m.write32 object cell offset value.bits

/-! Arrays from a pool. -/

/-- The object that an array from a pool still has in a cell, from whoever had it before. -/
opaque Memory.leftObject (m : Memory) (object cell : BitVec 64) : BitVec 64

/-- The memory when nobody knows what an array from a pool has in it. Each cell still has something of its kind. -/
def Memory.forgetKept (m : Memory) (object : BitVec 64) : Memory :=
  { m.ask with objects := fun o => if o = object then { m.objects o with cells := fun c =>
      match ((m.objects o).cells c) with
      | .bytes size _ => .bytes size (BitVec.ofNat (8 * size) (m.leftover o c 0#64)).toNat
      | .object _ => .object (m.leftObject o c)
      | other => other } else m.objects o }

/-! Numbers as addresses. -/

/-- Where an address leads: an object, a cell and an offset. The collector may move an object, and a program can have memory that .NET knows nothing of, so nobody knows it from one time to the next. -/
opaque Memory.leadsTo (m : Memory) (address : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64

/-- A number as a pointer. -/
def Memory.placeAt (m : Memory) (address : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 := if address = 0#64 then (0#64, 0#64, 0#64) else m.leadsTo address

/-! Arrays with several dimensions. The elements stand one after the other, as in any other array, and behind all that an array can have stands one cell for each dimension: how many elements it has, and its first index. -/

/-- The cell of a dimension. -/
def Memory.cellOfDimension (dimension : BitVec 64) : BitVec 64 := 0x8000000000000000#64 + dimension

/-- The memory with the number of elements in one dimension of a new array. Its first index is 0. -/
def Memory.setDimension (m : Memory) (object dimension : BitVec 64) (count : BitVec 32) : Memory :=
  { m with objects := fun o =>
      if o = object then { m.objects o with cells := fun c => if c = Memory.cellOfDimension dimension then .bytes 8 count.toNat else (m.objects o).cells c } else m.objects o }

/-- How many elements an array has in one dimension. -/
def Memory.dimension (m : Memory) (object dimension : BitVec 64) : BitVec 32 := m.read32 object (Memory.cellOfDimension dimension) 0#64

/-- The first index in one dimension. It is 0 for all that C# makes. -/
def Memory.firstIndex (m : Memory) (object dimension : BitVec 64) : BitVec 32 := m.read32 object (Memory.cellOfDimension dimension) 4#64

/-! Delegates of virtual methods. -/

/-- The method that a class has for a virtual one. A program can have classes that a model does not know, so nobody says which one it is. -/
opaque codeFor (type method : String) : String

/-- The method that runs when a virtual one is called on an object. -/
def Memory.virtualCode (m : Memory) (object : BitVec 64) (method : String) : String := codeFor (m.objects object).type method
/-- The static constructor of a type has ended before each call that a theorem speaks about, and without an exception. .NET runs it at the first use of the type, and when it fails, so does every use. A model has this in its name
`.when` where the code does not tell that the constructor always ends and that nobody else sees what it does. Nothing can prove it. -/
opaque StartedType (type : String) : Prop

/-! What an answer depends on. -/

/-- How the count of the questions goes on, when the next answer depends on `what`. -/
opaque Memory.mark {α : Type} (asked : Nat) (what : α) : Nat

/-- The memory before a question whose answer depends on more than what is in the memory: on the text that is written as a number, say, or on the method of which somebody wants the address. An answer is a function of the memory, so without this
two questions about two things would have one answer when nothing was written in between. All else in the memory stays. -/
def Memory.tell {α : Type} (m : Memory) (what : α) : Memory := { m with asked := m.asked + 1 + Memory.mark m.asked what }

def Memory.tellNumber (m : Memory) (what : BitVec 64) : Memory := m.tell what
def Memory.tellWide (m : Memory) (what : BitVec 128) : Memory := m.tell what
def Memory.tellDouble (m : Memory) (what : Double) : Memory := m.tell what
def Memory.tellSingle (m : Memory) (what : Single) : Memory := m.tell what
def Memory.tellName (m : Memory) (what : String) : Memory := m.tell what

/-- The same for all that was in another memory. A method begins with it when an answer depends on what was there before something was written. -/
def Memory.tellMemory (m what : Memory) : Memory := m.tell what

/-! Rows of objects on the stack. -/

/-- A variable of a method that .NET sees as a row of elements, since a reference to it is moved from one to the next or a span leads over it. It is an array of its own, so nothing else follows behind the last element. It has the
number `m.top`, and goes with the other variables when the method ends. -/
def Memory.pushArray (m : Memory) (type : String) (cells : List Cell) (length : BitVec 32) : Memory :=
  { m with
    objects := fun o => if o = m.top
      then ⟨type, length, fun c => if c.toNat < length.toNat * cells.length then cells.getD (c.toNat % cells.length) .nothing else .nothing⟩
      else m.objects o
    top := m.top - 1#64 }

/-! A product and a sum that are rounded once. -/

opaque Double.fma (a b c : Double) : Double
opaque Single.fma (a b c : Single) : Single

/-- The number of the thread that runs. Before .NET 11 it stands beside the thread and in no field, and no code writes to it. -/
def Memory.threadNumber (m : Memory) : BitVec 32 := m.read32 (staticsOf "the runtime (of a thread)") 0#64 0#64

/-- The object that a static constructor has made for a `readonly` field of its type, by the cell of the field. Nobody writes there later, so it is always the same one. -/
opaque onceSet (type : String) (cell : BitVec 64) : BitVec 64

/-- .NET copies a struct in pieces. Between its two places it can leave out the variables that the code names, the parameters and the results of small methods. So where a struct was read from one place, went through one of these, and is written to
a place that lies partly over the first one, the copy is not what was read. This says that no struct does that. Only code with `Unsafe`, `MemoryMarshal` or pointers can do it, and where a method copies directly the model knows it itself. A model
has this in its name `.when` where it does not know from where a struct comes. Nothing can prove it. -/
opaque StructsApart : Prop

/-- The memory after a struct was copied from one place to another, when the two may lie partly over each other. .NET copies a struct in pieces, and has then written to bytes that it reads later. So nobody knows what the copy has where it
was read from bytes that belong to both. -/
def Memory.overlaid (m : Memory) (object cell offset source cell' offset' size : BitVec 64) : Memory :=
  if object = source ∧ cell = cell' ∧ offset ≠ offset' then
    if (offset - offset').ult size then m.forget object cell (offset + (offset - offset')) (size - (offset - offset'))
    else if (offset' - offset).ult size then m.forget object cell offset (size - (offset' - offset))
    else m
  else m

/-- The memory after a question, where there was one: two references into one cell need no address to be compared. -/
def Memory.askUnless (m : Memory) (isKnown : Bool) : Memory := if isKnown then m else m.ask

/-- The number of the oldest generation of the collector. It is the same as long as the program runs. -/
opaque oldestGeneration : BitVec 32

/-- .NET leaves out no operand of `Math.Max` and `Math.Min`. When it finds that one of the two is no number while it compiles such a call, it leaves out the other one with all that this does: https://github.com/dotnet/runtime/issues/133718.
A model has this in its name `.when` where an operand does something and the code does not show that .NET cannot know the other one. Nothing can prove it. -/
opaque OperandsKept : Prop

/-- `new` for a class that is derived from one whose file is not there, before its constructor runs. Nobody knows what the fields of that one are. The own ones have the cells from `first` on. -/
def Memory.addObjectFrom (m : Memory) (type : String) (first : BitVec 64) (cells : List Cell) : Memory :=
  m.add type 0#32 fun c => if first ≤ c then cells.getD (c - first).toNat .nothing else .nothing

/-- The memory when a field of an exception is used that .NET has made. When nobody knew what is in the field, it has this object in it from now on. Otherwise all stays as it is. -/
def Memory.learnObject (m : Memory) (object cell value : BitVec 64) : Memory :=
  match m.cellAt object cell with
  | .nothing => m.set object cell (.object value)
  | _ => m

/-- The same for a field with so many bytes. -/
def Memory.learnNumber (m : Memory) (object cell size value : BitVec 64) : Memory :=
  match m.cellAt object cell with
  | .nothing => m.set object cell (.bytes size.toNat value.toNat)
  | _ => m

/-! Texts that .NET puts together, of others and of numbers. -/

/-- The characters of a text in the memory. Null has none. -/
def Memory.unitsOf (m : Memory) (text : BitVec 64) : Array (BitVec 16) :=
  if text = 0#64 then #[] else Array.ofFn (n := (m.length text).toNat) fun i => (m.cellAt text 0#64).read 16 (2 * i.val)

/-- So many characters that stand at a place, as a span has them. -/
def Memory.unitsAt (m : Memory) (object cell offset : BitVec 64) (length : BitVec 32) : Array (BitVec 16) :=
  Array.ofFn (n := length.toNat) fun i => (m.cellAt object cell).read 16 (offset.toNat + 2 * i.val)

/-- The memory with a text that .NET keeps: it is always the same object, and nobody writes to it. -/
def Memory.withText (m : Memory) (object : BitVec 64) (units : Array (BitVec 16)) : Memory :=
  { m with objects := fun o => if o = object then (m.addText (.of units)).objects m.next else m.objects o }

/-- `string.Empty`: .NET has one object for the text without a character. -/
def emptyText : BitVec 64 := literal "System.Private.CoreLib" (.of #[])

/-- The object that a text is which .NET makes of these characters. -/
def Memory.madeText (m : Memory) (units : Array (BitVec 16)) : BitVec 64 := if units.isEmpty then emptyText else m.next

/-- The memory with this object. -/
def Memory.makeText (m : Memory) (units : Array (BitVec 16)) : Memory := if units.isEmpty then m.withText emptyText units else m.addText (.of units)

/-- The digits of a number as characters, at least so many. Behind the 9 come letters. -/
def digits (base : Nat) (areCapitals : Bool) (least : Nat) (n : Nat) : Array (BitVec 16) :=
  let units := (Nat.toDigits base n).map fun c => BitVec.ofNat 16 (if areCapitals then c.toUpper else c).toNat
  (List.replicate (least - units.length) 48#16 ++ units).toArray

def decimal (n : BitVec 64) (least : BitVec 32) : Array (BitVec 16) := digits 10 false least.toNat n.toNat
def hexadecimal (n : BitVec 64) (areCapitals : Bool) (least : BitVec 32) : Array (BitVec 16) := digits 16 areCapitals least.toNat n.toNat
def binary (n : BitVec 64) (least : BitVec 32) : Array (BitVec 16) := digits 2 false least.toNat n.toNat

/-- The digits of a number that can be below zero. Then the sign stands in front of them. -/
def signed (sign : Array (BitVec 16)) (n : BitVec 64) (least : BitVec 32) : Array (BitVec 16) := if n.msb then sign ++ decimal (-n) least else decimal n least

/-- The spaces that a text needs to have a width. Below zero, they come behind it. -/
def spaces (units : Array (BitVec 16)) (width : BitVec 32) : Array (BitVec 16) := Array.replicate (width.toInt.natAbs - units.size) 32#16

/-- A text with spaces to a width: in front of it, or behind it when the width is below zero. -/
def aligned (units : Array (BitVec 16)) (width : BitVec 32) : Array (BitVec 16) :=
  if width.msb then units ++ spaces units width else spaces units width ++ units

/-- The memory after characters were written to a place, one behind the other. -/
def Memory.writeUnits (m : Memory) (object cell offset : BitVec 64) (units : Array (BitVec 16)) : Memory :=
  m.set object cell (units.toList.zipIdx.foldl (fun c (u, i) => c.write u (offset.toNat + 2 * i)) (m.cellAt object cell))

/-- The text that .NET keeps for a number below 300. It makes it when it is asked for the first time, and from then on it is the same object. -/
opaque keptNumber (n : BitVec 64) : BitVec 64

/-- What `ToString()` gives for a number that is not below zero. -/
def Memory.numberText (m : Memory) (n : BitVec 64) : BitVec 64 := if n < 300#64 then keptNumber n else m.next

/-- The memory with this text. -/
def Memory.makeNumberText (m : Memory) (n : BitVec 64) : Memory := if n < 300#64 then m.withText (keptNumber n) (decimal n 1#32) else m.addText (.of (decimal n 1#32))

/-! The culture of the machine. -/

/-- `NumberFormatInfo.InvariantInfo`: .NET makes this object once. -/
opaque invariantNumbers : BitVec 64

/-- `DateTimeFormatInfo.InvariantInfo`: .NET makes this object once. -/
opaque invariantDates : BitVec 64

/-- A letter of ASCII as a small or a large one. Any other character of ASCII stays as it is. -/
def asciiInCase (isLarge : Bool) (letter : BitVec 32) : BitVec 32 :=
  if isLarge then (if 97#32 ≤ letter ∧ letter ≤ 122#32 then letter - 32#32 else letter) else if 65#32 ≤ letter ∧ letter ≤ 90#32 then letter + 32#32 else letter

/-- Two characters can stand for one letter. Whether this is the first one of two, and the second one. -/
def isFirstHalf (c : BitVec 16) : Bool := c.extractLsb' 10 6 == 54#6
def isSecondHalf (c : BitVec 16) : Bool := c.extractLsb' 10 6 == 55#6

/-- The letter for which two characters stand. -/
def ofHalves (first second : BitVec 16) : BitVec 32 := ((first.setWidth 32 - 55232#32) <<< 10) + (second.setWidth 32 - 56320#32)

/-- A text with another letter in place of each one. -/
def mapLetters (f : BitVec 32 → BitVec 32) (units : Array (BitVec 16)) : Array (BitVec 16) :=
  Array.ofFn fun i : Fin units.size =>
    let c := units[i]
    let before := if i.val = 0 then 0#16 else units.getD (i.val - 1) 0#16
    let next := units.getD (i.val + 1) 0#16
    if isFirstHalf c && isSecondHalf next then ((f (ofHalves c next) >>> 10) + 55232#32).setWidth 16
    else if isSecondHalf c && isFirstHalf before then ((f (ofHalves before c) &&& 1023#32) + 56320#32).setWidth 16
    else (f (c.setWidth 32)).setWidth 16

/-- The small or the large letter to one that is none of ASCII, as the library of the system has it for no culture. -/
opaque systemInCase (isLarge : Bool) (letter : BitVec 32) : BitVec 32

/-- `ToUpperInvariant` and `ToLowerInvariant` -/
def inCase (isLarge : Bool) (units : Array (BitVec 16)) : Array (BitVec 16) := mapLetters (fun c => if c < 128#32 then asciiInCase isLarge c else systemInCase isLarge c) units

/-- Whether a text is of ASCII alone and has no letter of the other kind. -/
def isAsciiInCase (isLarge : Bool) (units : Array (BitVec 16)) : Bool := units.all fun c => decide (c < 128#16) && asciiInCase isLarge (c.setWidth 32) == c.setWidth 32

/-- Whether the program was built to run without the library of the system for cultures, with `InvariantGlobalization`. Then the tables of .NET say what is a small and a large letter. -/
opaque hasNoCultures : Bool

/-- Whether .NET gives a text back itself. With the library of the system, it does so only for one of ASCII. -/
def isInCase (isLarge : Bool) (units : Array (BitVec 16)) : Bool := isAsciiInCase isLarge units || hasNoCultures && inCase isLarge units == units

def letterInCase (isLarge : Bool) (c : BitVec 16) : BitVec 16 := (if c < 128#16 then asciiInCase isLarge (c.setWidth 32) else systemInCase isLarge (c.setWidth 32)).setWidth 16

/-- The letters that have a large one, as the tables have them that are a part of .NET: the first letter of a row, how many follow with which step, and how far it is from each to its large one. -/
def rowsToLarge : List (Nat × Nat × Nat × Int) :=
  [ (97, 26, 1, -32), (181, 1, 1, 743), (224, 23, 1, -32), (248, 7, 1, -32), (255, 1, 1, 121), (257, 24, 2, -1), (307, 3, 2, -1), (314, 8, 2, -1), (331, 23, 2, -1), (378, 3, 2, -1), (384, 1, 1, 195), (387, 2, 2, -1),
    (392, 1, 1, -1), (396, 1, 1, -1), (402, 1, 1, -1), (405, 1, 1, 97), (409, 1, 1, -1), (410, 1, 1, 163), (411, 1, 1, 42561), (414, 1, 1, 130), (417, 3, 2, -1), (424, 1, 1, -1), (429, 1, 1, -1), (432, 1, 1, -1), (436, 2, 2, -1),
    (441, 1, 1, -1), (445, 1, 1, -1), (447, 1, 1, 56), (453, 1, 1, -1), (454, 1, 1, -2), (456, 1, 1, -1), (457, 1, 1, -2), (459, 1, 1, -1), (460, 1, 1, -2), (462, 8, 2, -1), (477, 1, 1, -79), (479, 9, 2, -1), (498, 1, 1, -1),
    (499, 1, 1, -2), (501, 1, 1, -1), (505, 20, 2, -1), (547, 9, 2, -1), (572, 1, 1, -1), (575, 2, 1, 10815), (578, 1, 1, -1), (583, 5, 2, -1), (592, 1, 1, 10783), (593, 1, 1, 10780), (594, 1, 1, 10782), (595, 1, 1, -210),
    (596, 1, 1, -206), (598, 2, 1, -205), (601, 1, 1, -202), (603, 1, 1, -203), (604, 1, 1, 42319), (608, 1, 1, -205), (609, 1, 1, 42315), (611, 1, 1, -207), (612, 1, 1, 42343), (613, 1, 1, 42280), (614, 1, 1, 42308),
    (616, 1, 1, -209), (617, 1, 1, -211), (618, 1, 1, 42308), (619, 1, 1, 10743), (620, 1, 1, 42305), (623, 1, 1, -211), (625, 1, 1, 10749), (626, 1, 1, -213), (629, 1, 1, -214), (637, 1, 1, 10727), (640, 1, 1, -218),
    (642, 1, 1, 42307), (643, 1, 1, -218), (647, 1, 1, 42282), (648, 1, 1, -218), (649, 1, 1, -69), (650, 2, 1, -217), (652, 1, 1, -71), (658, 1, 1, -219), (669, 1, 1, 42261), (670, 1, 1, 42258), (837, 1, 1, 84), (881, 2, 2, -1),
    (887, 1, 1, -1), (891, 3, 1, 130), (940, 1, 1, -38), (941, 3, 1, -37), (945, 17, 1, -32), (962, 1, 1, -31), (963, 9, 1, -32), (972, 1, 1, -64), (973, 2, 1, -63), (976, 1, 1, -62), (977, 1, 1, -57), (981, 1, 1, -47),
    (982, 1, 1, -54), (983, 1, 1, -8), (985, 12, 2, -1), (1008, 1, 1, -86), (1009, 1, 1, -80), (1010, 1, 1, 7), (1011, 1, 1, -116), (1013, 1, 1, -96), (1016, 1, 1, -1), (1019, 1, 1, -1), (1072, 32, 1, -32), (1104, 16, 1, -80),
    (1121, 17, 2, -1), (1163, 27, 2, -1), (1218, 7, 2, -1), (1231, 1, 1, -15), (1233, 48, 2, -1), (1377, 38, 1, -48), (4304, 43, 1, 3008), (4349, 3, 1, 3008), (5112, 6, 1, -8), (7296, 1, 1, -6254), (7297, 1, 1, -6253),
    (7298, 1, 1, -6244), (7299, 2, 1, -6242), (7301, 1, 1, -6243), (7302, 1, 1, -6236), (7303, 1, 1, -6181), (7304, 1, 1, 35266), (7306, 1, 1, -1), (7545, 1, 1, 35332), (7549, 1, 1, 3814), (7566, 1, 1, 35384), (7681, 75, 2, -1),
    (7835, 1, 1, -59), (7841, 48, 2, -1), (7936, 8, 1, 8), (7952, 6, 1, 8), (7968, 8, 1, 8), (7984, 8, 1, 8), (8000, 6, 1, 8), (8017, 4, 2, 8), (8032, 8, 1, 8), (8048, 2, 1, 74), (8050, 4, 1, 86), (8054, 2, 1, 100),
    (8056, 2, 1, 128), (8058, 2, 1, 112), (8060, 2, 1, 126), (8064, 8, 1, 8), (8080, 8, 1, 8), (8096, 8, 1, 8), (8112, 2, 1, 8), (8115, 1, 1, 9), (8126, 1, 1, -7205), (8131, 1, 1, 9), (8144, 2, 1, 8), (8160, 2, 1, 8),
    (8165, 1, 1, 7), (8179, 1, 1, 9), (8526, 1, 1, -28), (8560, 16, 1, -16), (8580, 1, 1, -1), (9424, 26, 1, -26), (11312, 48, 1, -48), (11361, 1, 1, -1), (11365, 1, 1, -10795), (11366, 1, 1, -10792), (11368, 3, 2, -1),
    (11379, 1, 1, -1), (11382, 1, 1, -1), (11393, 50, 2, -1), (11500, 2, 2, -1), (11507, 1, 1, -1), (11520, 38, 1, -7264), (11559, 1, 1, -7264), (11565, 1, 1, -7264), (42561, 23, 2, -1), (42625, 14, 2, -1), (42787, 7, 2, -1),
    (42803, 31, 2, -1), (42874, 2, 2, -1), (42879, 5, 2, -1), (42892, 1, 1, -1), (42897, 2, 2, -1), (42900, 1, 1, 48), (42903, 10, 2, -1), (42933, 8, 2, -1), (42952, 2, 2, -1), (42957, 1, 1, -1), (42961, 1, 1, -1),
    (42967, 3, 2, -1), (42998, 1, 1, -1), (43859, 1, 1, -928), (43888, 80, 1, -38864), (65345, 26, 1, -32), (66600, 40, 1, -40), (66776, 36, 1, -40), (66967, 11, 1, -39), (66979, 15, 1, -39), (66995, 7, 1, -39),
    (67003, 2, 1, -39), (68800, 51, 1, -64), (68976, 22, 1, -32), (71872, 32, 1, -32), (93792, 32, 1, -32), (125218, 34, 1, -34) ]

/-- The letters that have a small one. -/
def rowsToSmall : List (Nat × Nat × Nat × Int) :=
  [ (65, 26, 1, 32), (192, 23, 1, 32), (216, 7, 1, 32), (256, 24, 2, 1), (306, 3, 2, 1), (313, 8, 2, 1), (330, 23, 2, 1), (376, 1, 1, -121), (377, 3, 2, 1), (385, 1, 1, 210), (386, 2, 2, 1), (390, 1, 1, 206), (391, 1, 1, 1),
    (393, 2, 1, 205), (395, 1, 1, 1), (398, 1, 1, 79), (399, 1, 1, 202), (400, 1, 1, 203), (401, 1, 1, 1), (403, 1, 1, 205), (404, 1, 1, 207), (406, 1, 1, 211), (407, 1, 1, 209), (408, 1, 1, 1), (412, 1, 1, 211), (413, 1, 1, 213),
    (415, 1, 1, 214), (416, 3, 2, 1), (422, 1, 1, 218), (423, 1, 1, 1), (425, 1, 1, 218), (428, 1, 1, 1), (430, 1, 1, 218), (431, 1, 1, 1), (433, 2, 1, 217), (435, 2, 2, 1), (439, 1, 1, 219), (440, 1, 1, 1), (444, 1, 1, 1),
    (452, 1, 1, 2), (453, 1, 1, 1), (455, 1, 1, 2), (456, 1, 1, 1), (458, 1, 1, 2), (459, 9, 2, 1), (478, 9, 2, 1), (497, 1, 1, 2), (498, 2, 2, 1), (502, 1, 1, -97), (503, 1, 1, -56), (504, 20, 2, 1), (544, 1, 1, -130),
    (546, 9, 2, 1), (570, 1, 1, 10795), (571, 1, 1, 1), (573, 1, 1, -163), (574, 1, 1, 10792), (577, 1, 1, 1), (579, 1, 1, -195), (580, 1, 1, 69), (581, 1, 1, 71), (582, 5, 2, 1), (880, 2, 2, 1), (886, 1, 1, 1), (895, 1, 1, 116),
    (902, 1, 1, 38), (904, 3, 1, 37), (908, 1, 1, 64), (910, 2, 1, 63), (913, 17, 1, 32), (931, 9, 1, 32), (975, 1, 1, 8), (984, 12, 2, 1), (1012, 1, 1, -60), (1015, 1, 1, 1), (1017, 1, 1, -7), (1018, 1, 1, 1), (1021, 3, 1, -130),
    (1024, 16, 1, 80), (1040, 32, 1, 32), (1120, 17, 2, 1), (1162, 27, 2, 1), (1216, 1, 1, 15), (1217, 7, 2, 1), (1232, 48, 2, 1), (1329, 38, 1, 48), (4256, 38, 1, 7264), (4295, 1, 1, 7264), (4301, 1, 1, 7264),
    (5024, 80, 1, 38864), (5104, 6, 1, 8), (7305, 1, 1, 1), (7312, 43, 1, -3008), (7357, 3, 1, -3008), (7680, 75, 2, 1), (7838, 1, 1, -7615), (7840, 48, 2, 1), (7944, 8, 1, -8), (7960, 6, 1, -8), (7976, 8, 1, -8),
    (7992, 8, 1, -8), (8008, 6, 1, -8), (8025, 4, 2, -8), (8040, 8, 1, -8), (8072, 8, 1, -8), (8088, 8, 1, -8), (8104, 8, 1, -8), (8120, 2, 1, -8), (8122, 2, 1, -74), (8124, 1, 1, -9), (8136, 4, 1, -86), (8140, 1, 1, -9),
    (8152, 2, 1, -8), (8154, 2, 1, -100), (8168, 2, 1, -8), (8170, 2, 1, -112), (8172, 1, 1, -7), (8184, 2, 1, -128), (8186, 2, 1, -126), (8188, 1, 1, -9), (8486, 1, 1, -7517), (8490, 1, 1, -8383), (8491, 1, 1, -8262),
    (8498, 1, 1, 28), (8544, 16, 1, 16), (8579, 1, 1, 1), (9398, 26, 1, 26), (11264, 48, 1, 48), (11360, 1, 1, 1), (11362, 1, 1, -10743), (11363, 1, 1, -3814), (11364, 1, 1, -10727), (11367, 3, 2, 1), (11373, 1, 1, -10780),
    (11374, 1, 1, -10749), (11375, 1, 1, -10783), (11376, 1, 1, -10782), (11378, 1, 1, 1), (11381, 1, 1, 1), (11390, 2, 1, -10815), (11392, 50, 2, 1), (11499, 2, 2, 1), (11506, 1, 1, 1), (42560, 23, 2, 1), (42624, 14, 2, 1),
    (42786, 7, 2, 1), (42802, 31, 2, 1), (42873, 2, 2, 1), (42877, 1, 1, -35332), (42878, 5, 2, 1), (42891, 1, 1, 1), (42893, 1, 1, -42280), (42896, 2, 2, 1), (42902, 10, 2, 1), (42922, 1, 1, -42308), (42923, 1, 1, -42319),
    (42924, 1, 1, -42315), (42925, 1, 1, -42305), (42926, 1, 1, -42308), (42928, 1, 1, -42258), (42929, 1, 1, -42282), (42930, 1, 1, -42261), (42931, 1, 1, 928), (42932, 8, 2, 1), (42948, 1, 1, -48), (42949, 1, 1, -42307),
    (42950, 1, 1, -35384), (42951, 2, 2, 1), (42955, 1, 1, -42343), (42956, 1, 1, 1), (42960, 1, 1, 1), (42966, 3, 2, 1), (42972, 1, 1, -42561), (42997, 1, 1, 1), (65313, 26, 1, 32), (66560, 40, 1, 40), (66736, 36, 1, 40),
    (66928, 11, 1, 39), (66940, 15, 1, 39), (66956, 7, 1, 39), (66964, 2, 1, 39), (68736, 51, 1, 64), (68944, 22, 1, 32), (71840, 32, 1, 32), (93760, 32, 1, 32), (125184, 34, 1, 34) ]

/-- The small or the large letter to another one, as the tables have it that are a part of .NET. -/
def unicodeLetter (isLarge : Bool) (letter : BitVec 32) : BitVec 32 :=
  ((if isLarge then rowsToLarge else rowsToSmall).find? fun (first, count, step, _) => first ≤ letter.toNat ∧ letter.toNat < first + count * step ∧ (letter.toNat - first) % step = 0).elim letter
    fun (_, _, _, distance) => letter + BitVec.ofInt 32 distance

/-- The same for what goes by the numbers of the characters and takes a small and a large letter for the same. .NET makes a table for it from what the library of the system says. -/
opaque systemOrdinal (isLarge : Bool) (letter : BitVec 32) : BitVec 32

def ordinalLetter (isLarge : Bool) (c : BitVec 16) : BitVec 16 := (if c < 128#16 then asciiInCase isLarge (c.setWidth 32) else systemOrdinal isLarge (c.setWidth 32)).setWidth 16

def ordinalInCase (isLarge : Bool) (units : Array (BitVec 16)) : Array (BitVec 16) :=
  mapLetters (fun c => if c < 128#32 then asciiInCase isLarge c else if c < 65536#32 then systemOrdinal isLarge c else unicodeLetter isLarge c) units

/-- Whether two texts are the same but for small and large letters, as `StringComparison.OrdinalIgnoreCase` says it. -/
def sameLetters (a b : Array (BitVec 16)) : Bool := ordinalInCase true a == ordinalInCase true b

/-- The order of two texts by the numbers of their characters: the difference of the first two that are not the same, or else that of the lengths. -/
def compareUnits (a b : Array (BitVec 16)) : BitVec 32 :=
  ((a.toList.zip b.toList).find? fun (x, y) => x != y).elim (BitVec.ofNat 32 a.size - BitVec.ofNat 32 b.size) fun (x, y) => x.setWidth 32 - y.setWidth 32

/-- The first of so many places for which something is true, or the last one. Else it is -1. -/
def placeWhere (isThere : Nat → Bool) (places : Nat) (fromEnd : Bool) : BitVec 32 :=
  ((if fromEnd then (List.range places).reverse else List.range places).find? isThere).elim (-1#32) (BitVec.ofNat 32)

/-- The place of a text in another one: the first one, or the last one. -/
def indexOfUnits (fromEnd : Bool) (a b : Array (BitVec 16)) : BitVec 32 := placeWhere (fun i => a.extract i (i + b.size) == b) (a.size + 1 - b.size) fromEnd

/-- The same but for small and large letters. -/
def indexOfLetters (fromEnd : Bool) (a b : Array (BitVec 16)) : BitVec 32 := placeWhere (fun i => sameLetters (a.extract i (i + b.size)) b) (a.size + 1 - b.size) fromEnd

/-- `CultureInfo.CurrentCulture`: what the system says, or what the program has set. -/
opaque Memory.currentCulture (m : Memory) : BitVec 64

/-- How a culture writes numbers, as `CultureInfo.NumberFormat` gives it: an object of the class `NumberFormatInfo`. -/
opaque Memory.numbersOf (m : Memory) (culture : BitVec 64) : BitVec 64

/-- The same for dates: an object of the class `DateTimeFormatInfo`. -/
opaque Memory.datesOf (m : Memory) (culture : BitVec 64) : BitVec 64

/-- Which letters are small and large in a culture, as `CultureInfo.TextInfo` gives it: an object of the class `TextInfo`. -/
opaque Memory.lettersOf (m : Memory) (culture : BitVec 64) : BitVec 64

/-- The order that a culture gives to texts, as `CultureInfo.CompareInfo` gives it: an object of the class `CompareInfo`. -/
opaque Memory.orderOf (m : Memory) (culture : BitVec 64) : BitVec 64

/-- Whether a culture makes small and large letters of ASCII as the invariant one does. In Turkish the small letter of `I` is another one. -/
opaque Memory.hasPlainLetters (m : Memory) (letters : BitVec 64) : Bool

/-- The small or the large letter to another one, as the library of the system has it for a culture. -/
opaque Memory.systemInCase (m : Memory) (letters : BitVec 64) (isLarge : Bool) (letter : BitVec 32) : BitVec 32

/-- `ToUpper` and `ToLower` in a culture -/
def Memory.inCase (m : Memory) (letters : BitVec 64) (isLarge : Bool) (units : Array (BitVec 16)) : Array (BitVec 16) :=
  mapLetters (fun c => if m.hasPlainLetters letters && c < 128#32 then asciiInCase isLarge c else m.systemInCase letters isLarge c) units

/-- Whether .NET gives a text back itself. -/
def Memory.isInCase (m : Memory) (letters : BitVec 64) (isLarge : Bool) (units : Array (BitVec 16)) : Bool :=
  units.isEmpty || m.hasPlainLetters letters && isAsciiInCase isLarge units || hasNoCultures && m.inCase letters isLarge units == units

def Memory.letterInCase (m : Memory) (letters : BitVec 64) (isLarge : Bool) (c : BitVec 16) : BitVec 16 :=
  (if m.hasPlainLetters letters && c < 128#16 then asciiInCase isLarge (c.setWidth 32) else m.systemInCase letters isLarge (c.setWidth 32)).setWidth 16

/-- What the library of the system says of the order of two texts in a culture: below 0, 0 or above 0. -/
opaque Memory.compareTexts (m : Memory) (order : BitVec 64) (options : BitVec 32) (a b : Array (BitVec 16)) : BitVec 32

/-- What it says when it is asked whether a text begins with another one, or ends with it. -/
opaque Memory.beginsWith (m : Memory) (order : BitVec 64) (options : BitVec 32) (atEnd : Bool) (a b : Array (BitVec 16)) : Bool

/-- What it says when it is asked for the first place of a text in another one, or for the last one. -/
opaque Memory.indexInCulture (m : Memory) (order : BitVec 64) (options : BitVec 32) (fromEnd : Bool) (a b : Array (BitVec 16)) : BitVec 32

/-- How long the piece is that it has found. In a culture it can have another length than the text that was looked for. -/
opaque Memory.lengthInCulture (m : Memory) (order : BitVec 64) (options : BitVec 32) (isAtEdge fromEnd : Bool) (a b : Array (BitVec 16)) : BitVec 32

/-- `NumberFormatInfo.CurrentInfo` -/
def Memory.currentNumbers (m : Memory) : BitVec 64 := m.numbersOf m.currentCulture

/-- The culture of the thread is one of .NET, and not of a class that somebody has derived from `CultureInfo`, and so is the calendar of a culture that writes a date. What .NET keeps of a culture that the method uses, such as the way it writes numbers, somebody has asked for before, so nothing is
looked up any more. A model has this in its name `.when` where it asks a culture. Nothing can prove it. -/
opaque PlainCulture : Prop

/-! Enums. A model has the names of one in a text, with a comma between them, and the values to them. -/

/-- The text that .NET has for a name of an enum. It keeps it, but a collection can let go of it, and then the next call makes another one. So nothing says that two calls give the same object. -/
opaque Memory.keptName (m : Memory) (type : String) (units : Array (BitVec 16)) : BitVec 64

/-- Takes a text apart at each comma. -/
def partsOf : List (BitVec 16) → List (List (BitVec 16))
  | [] => [[]]
  | c :: rest =>
    if c = 44#16 then [] :: partsOf rest
    else match partsOf rest with
      | [] => [[c]]
      | part :: more => (c :: part) :: more

def isAmong (values : Array (BitVec 64)) (n : BitVec 64) : Bool := values.contains n

/-- The names that together have all bits of a number. .NET goes from the largest value to the smallest, and so do the rows. None when bits are left over. -/
def flagsIn : List (List (BitVec 16) × BitVec 64) → BitVec 64 → List (List (BitVec 16)) → Option (List (List (BitVec 16)))
  | [], n, found => if n = 0#64 then some found else none
  | (name, value) :: rows, n, found =>
    if n = 0#64 then some found
    else if value ≠ 0#64 ∧ n &&& value = value then flagsIn rows (n &&& ~~~value) (name :: found)
    else flagsIn rows n found

/-- What .NET finds for a number of an enum: its name, or for `[Flags]` the names of its parts. Empty when there is none. The values stand in their order, and each one is there once. -/
def enumName (names : Array (BitVec 16)) (values : Array (BitVec 64)) (areFlags : Bool) (n : BitVec 64) : Array (BitVec 16) :=
  let rows := (partsOf names.toList).zip values.toList
  match rows.find? fun row => row.2 == n with
  | some row => row.1.toArray
  | none =>
    if !areFlags then #[]
    else if n = 0#64 then #[48#16]
    else ((flagsIn rows.reverse n []).elim [] fun found => [44#16, 32#16].intercalate found).toArray

/-- The characters that `ToString()` of an enum gives. Without a name it is the number. -/
def enumUnits (names : Array (BitVec 16)) (values : Array (BitVec 64)) (areFlags : Bool) (n : BitVec 64) (number : Array (BitVec 16)) : Array (BitVec 16) :=
  let name := enumName names values areFlags n
  if name.isEmpty then number else name

/-- The object that `ToString()` of an enum gives. The last number is the same one as the type below the enum has it, with its sign. -/
def Memory.enumText (m : Memory) (type : String) (names : Array (BitVec 16)) (values : Array (BitVec 64)) (areFlags : Bool) (n wide : BitVec 64) : BitVec 64 :=
  if isAmong values n then m.keptName type (enumName names values areFlags n)
  else if areFlags && n == 0#64 then literal "System.Private.CoreLib" (.of #[48#16])
  else if (enumName names values areFlags n).isEmpty then m.numberText wide
  else m.next

/-- The memory with the text of a number, which has these characters. -/
def Memory.makeWrittenNumber (m : Memory) (n : BitVec 64) (units : Array (BitVec 16)) : Memory := if n < 300#64 then m.withText (keptNumber n) units else m.addText (.of units)

/-- The memory with the text of an enum, which has these characters. -/
def Memory.makeEnumText (m : Memory) (type : String) (names : Array (BitVec 16)) (values : Array (BitVec 64)) (areFlags : Bool) (n wide : BitVec 64) (units : Array (BitVec 16)) : Memory :=
  if isAmong values n then m.ask.withText (m.enumText type names values areFlags n wide) units
  else if areFlags && n == 0#64 then m.withText (m.enumText type names values areFlags n wide) units
  else if (enumName names values areFlags n).isEmpty then m.makeWrittenNumber wide units
  else m.addText (.of units)

/-- A text without the white space in front of it and behind it. -/
def trimmed (units : List (BitVec 16)) : List (BitVec 16) := ((units.dropWhile Unicode.isWhiteSpace).reverse.dropWhile Unicode.isWhiteSpace).reverse

/-- Looks for the names of an enum in a text, with commas between them. None when one of them is not there, or when nothing stands behind the last comma. -/
def namesIn (names : Array (BitVec 16)) (values : Array (BitVec 64)) (isAnyCase : Bool) (text : List (BitVec 16)) : Option (BitVec 64) :=
  let rows := (partsOf names.toList).zip values.toList
  let parts := partsOf text
  if parts.length > 1 ∧ parts.getLast? = some [] then none
  else parts.foldlM (init := 0#64) fun n part =>
    (rows.find? fun row => if isAnyCase then sameLetters (trimmed part).toArray row.1.toArray else trimmed part == row.1).map fun row => n ||| row.2

/-! Whole numbers out of texts. -/

/-- The white space that can stand around a number. -/
def isNumberSpace (c : BitVec 16) : Bool := c == 32#16 || 9#16 ≤ c && c ≤ 13#16

def isDigit (c : BitVec 16) : Bool := 48#16 ≤ c && c ≤ 57#16

/-- Whether a text begins with a sign. For .NET 11, two kinds of narrow spaces are like any other one. -/
def beginsWithSign (isNewer : Bool) (sign units : List (BitVec 16)) : Bool :=
  let plain := fun (c : BitVec 16) => if isNewer && (c == 160#16 || c == 8239#16) then 32#16 else c
  !sign.isEmpty && (units.take sign.length).map plain == sign.map plain

/-- The sign in front of a number: how many characters it has, and whether the number is below zero. A culture says which ones there are. `hasPlainSigns` is so when they are `+` and `-`, and `hasHyphen` when `-` can stand for another minus sign.
.NET 11 takes the longer one of two that fit. -/
def signOf (isNewer hasPlainSigns hasHyphen : Bool) (plus minus units : List (BitVec 16)) : Nat × Bool :=
  if hasPlainSigns then match units with
    | 45#16 :: _ => (1, true)
    | 43#16 :: _ => (1, false)
    | _ => (0, false)
  else
    let isHyphen := hasHyphen && units.head? == some 45#16
    let isPlus := beginsWithSign isNewer plus units
    let below := if beginsWithSign isNewer minus units then minus.length else if isNewer && isHyphen then 1 else 0
    if !isNewer && isHyphen then (1, true)
    else if isPlus && (!isNewer || below ≤ plus.length) then (plus.length, false)
    else if below > 0 then (below, true) else (0, false)

/-- Reads a whole number as .NET does it: 0 with the number and how many characters it has, 1 for a text that is none, 2 for a number that its type has not. Of the styles, 1 and 2 are for white space in front of it and behind it, and 4 is for a
sign. With the last one of .NET 11, anything can stand behind the number. -/
def readWhole (isNewer : Bool) (bits : BitVec 32) (isSigned : Bool) (styles : BitVec 32) (hasPlainSigns hasHyphen : Bool) (plus minus text : Array (BitVec 16)) : BitVec 32 × BitVec 64 × BitVec 32 :=
  let units := if styles.getLsbD 0 then text.toList.dropWhile isNumberSpace else text.toList
  let (length, isBelow) := if styles.getLsbD 2 then signOf isNewer hasPlainSigns hasHyphen plus.toList minus.toList units else (0, false)
  let units := units.drop length
  let digits := units.takeWhile isDigit
  let rest := units.drop digits.length
  let rest := if styles.getLsbD 1 then rest.dropWhile isNumberSpace else rest
  let rest := rest.dropWhile (· == 0#16)
  let n := digits.foldl (fun n d => 10 * n + (d.toNat - 48)) 0
  let most := if isSigned then 2 ^ (bits.toNat - 1) - (if isBelow then 0 else 1) else if isBelow then 0 else 2 ^ bits.toNat - 1
  if digits.isEmpty || !rest.isEmpty && !styles.msb then (1#32, 0#64, 0#32)
  else if n > most then (2#32, 0#64, 0#32)
  else (0#32, if isBelow then -(BitVec.ofNat 64 n) else BitVec.ofNat 64 n, BitVec.ofNat 32 (text.size - rest.length))

/-- Reads a number of an enum, from its names or from digits: 0 with the number, 1 for a text that is none, 2 for digits that its type has not. -/
def readEnum (names : Array (BitVec 16)) (values : Array (BitVec 64)) (isAnyCase : Bool) (bits : BitVec 32) (isSigned : Bool) (text : Array (BitVec 16)) : BitVec 32 × BitVec 64 :=
  let units := text.toList.dropWhile Unicode.isWhiteSpace
  let named := (namesIn names values isAnyCase units).elim (1#32, 0#64) fun n => (0#32, n)
  match units with
  | [] => (1#32, 0#64)
  | c :: _ =>
    if isDigit c || c == 45#16 || c == 43#16 then
      let (status, n, _) := readWhole true bits isSigned 6#32 true false #[43#16] #[45#16] units.toArray
      if status = 1#32 then named else (status, n)
    else named

/-! Encodings: characters as bytes, and bytes as characters. Each one has the number that .NET gives it: 65001 is UTF-8, 20127 is ASCII, 28591 is Latin-1, 1200 is UTF-16, and 1201 is the same with the upper byte first. -/

/-- The first half of a pair that is one character. -/
def isUpperHalf (c : BitVec 16) : Bool := 0xd800#16 ≤ c && c ≤ 0xdbff#16

def isLowerHalf (c : BitVec 16) : Bool := 0xdc00#16 ≤ c && c ≤ 0xdfff#16

/-- The characters of a text by their numbers in Unicode. Half a pair without the other half is none. -/
def lettersOf : List (BitVec 16) → List (Option (BitVec 32))
  | [] => []
  | [c] => [if isUpperHalf c || isLowerHalf c then none else some (c.setWidth 32)]
  | c :: d :: rest =>
    if isUpperHalf c then
      if isLowerHalf d then some (0x10000#32 + ((c - 0xd800#16).setWidth 32 <<< 10) + (d - 0xdc00#16).setWidth 32) :: lettersOf rest else none :: lettersOf (d :: rest)
    else (if isLowerHalf c then none else some (c.setWidth 32)) :: lettersOf (d :: rest)

/-- A character as a text has it. Above 65535 it is a pair. -/
def unitsOfLetter (c : BitVec 32) : List (BitVec 16) :=
  if c < 0x10000#32 then [c.setWidth 16] else [0xd800#16 + ((c - 0x10000#32) >>> 10).setWidth 16, 0xdc00#16 + ((c - 0x10000#32) &&& 0x3ff#32).setWidth 16]

/-- The bytes of a character in UTF-8. -/
def bytesOfLetter (c : BitVec 32) : List (BitVec 8) :=
  let tail := fun (place : Nat) => 0x80#8 ||| ((c >>> place).setWidth 8 &&& 0x3f#8)
  if c < 0x80#32 then [c.setWidth 8]
  else if c < 0x800#32 then [0xc0#8 ||| (c >>> 6).setWidth 8, tail 0]
  else if c < 0x10000#32 then [0xe0#8 ||| (c >>> 12).setWidth 8, tail 6, tail 0]
  else [0xf0#8 ||| (c >>> 18).setWidth 8, tail 12, tail 6, tail 0]

/-- Whether a byte can be the second one of a character in UTF-8 that begins with the first one. -/
def isSecondByte (a b : BitVec 8) : Bool :=
  if a < 0xc2#8 || 0xf4#8 < a then false
  else (if a = 0xe0#8 then 0xa0#8 else if a = 0xf0#8 then 0x90#8 else 0x80#8) ≤ b && b ≤ (if a = 0xed#8 then 0x9f#8 else if a = 0xf4#8 then 0x8f#8 else 0xbf#8)

/-- The characters that bytes are in UTF-8. Where none begins, or one ends too early, there is none: for the first byte and those behind it that would have been right. -/
def fromUtf8 : List (BitVec 8) → List (Option (BitVec 32))
  | [] => []
  | [a] => [if a < 0x80#8 then some (a.setWidth 32) else none]
  | a :: b :: rest =>
    if a < 0x80#8 then some (a.setWidth 32) :: fromUtf8 (b :: rest)
    else if !isSecondByte a b then none :: fromUtf8 (b :: rest)
    else if a < 0xe0#8 then some (bits a 0x1f#8 6 ||| bits b 0x3f#8 0) :: fromUtf8 rest
    else match rest with
      | [] => [none]
      | c :: rest =>
        if c &&& 0xc0#8 ≠ 0x80#8 then none :: fromUtf8 (c :: rest)
        else if a < 0xf0#8 then some (bits a 0x0f#8 12 ||| bits b 0x3f#8 6 ||| bits c 0x3f#8 0) :: fromUtf8 rest
        else match rest with
          | [] => [none]
          | d :: rest =>
            if d &&& 0xc0#8 ≠ 0x80#8 then none :: fromUtf8 (d :: rest)
            else some (bits a 0x07#8 18 ||| bits b 0x3f#8 12 ||| bits c 0x3f#8 6 ||| bits d 0x3f#8 0) :: fromUtf8 rest
where
  bits (b mask : BitVec 8) (place : Nat) : BitVec 32 := (b &&& mask).setWidth 32 <<< place

/-- The bytes for a text, piece by piece. There is none for what the encoding does not have. -/
def bytesByPiece (encoding : BitVec 32) (units : List (BitVec 16)) : List (Option (List (BitVec 8))) :=
  if encoding = 65001#32 then (lettersOf units).map fun c => c.map bytesOfLetter
  else if encoding = 1200#32 then (lettersOf units).map fun c => c.map fun c => (unitsOfLetter c).flatMap fun (u : BitVec 16) => [u.setWidth 8, (u >>> 8).setWidth 8]
  else if encoding = 1201#32 then (lettersOf units).map fun c => c.map fun c => (unitsOfLetter c).flatMap fun (u : BitVec 16) => [(u >>> 8).setWidth 8, u.setWidth 8]
  else units.map fun u => if u < (if encoding = 20127#32 then 0x80#16 else 0x100#16) then some [u.setWidth 8] else none

/-- Two bytes after two as characters of 16 bits, and whether one byte is left. -/
def unitsFromBytes (isLarge : Bool) : List (BitVec 8) → List (BitVec 16) × Bool
  | a :: b :: rest => let (units, isLeft) := unitsFromBytes isLarge rest
    ((if isLarge then a.setWidth 16 <<< 8 ||| b.setWidth 16 else b.setWidth 16 <<< 8 ||| a.setWidth 16) :: units, isLeft)
  | [_] => ([], true)
  | [] => ([], false)

/-- The characters that bytes are, piece by piece. There is none where the bytes are wrong. -/
def unitsByPiece (encoding : BitVec 32) (bytes : List (BitVec 8)) : List (Option (List (BitVec 16))) :=
  if encoding = 65001#32 then (fromUtf8 bytes).map fun c => c.map unitsOfLetter
  else if encoding = 1200#32 || encoding = 1201#32 then
    let (units, isLeft) := unitsFromBytes (encoding = 1201#32) bytes
    ((lettersOf units).map fun c => c.map unitsOfLetter) ++ if isLeft then [none] else []
  else bytes.map fun b => if encoding = 20127#32 && 0x80#8 ≤ b then none else some [b.setWidth 16]

/-- The bytes for a text. `other` stands for what the encoding does not have. -/
def encoded (encoding : BitVec 32) (other units : Array (BitVec 16)) : Array (BitVec 8) :=
  let instead := (bytesByPiece encoding other.toList).flatMap fun p => p.getD []
  ((bytesByPiece encoding units.toList).flatMap fun p => p.getD instead).toArray

/-- Whether a text has something that the encoding does not have. -/
def hasNoCode (encoding : BitVec 32) (units : Array (BitVec 16)) : Bool := (bytesByPiece encoding units.toList).any fun p => p.isNone

/-- The text that bytes are. `other` stands for bytes that are wrong. -/
def decoded (encoding : BitVec 32) (other : Array (BitVec 16)) (bytes : Array (BitVec 8)) : Array (BitVec 16) :=
  ((unitsByPiece encoding bytes.toList).flatMap fun p => p.getD other.toList).toArray

/-- Whether some bytes are wrong. -/
def isBroken (encoding : BitVec 32) (bytes : Array (BitVec 8)) : Bool := (unitsByPiece encoding bytes.toList).any fun p => p.isNone

/-- Takes pieces as long as there is room for them: 0 with all, 1 with those that had room, 2 with those before the first one that is none. -/
def piecesInto {α : Type} : Nat → List (Option (List α)) → List (List α) → BitVec 32 × Array α
  | _, [], found => (0#32, found.reverse.flatten.toArray)
  | _, none :: _, found => (2#32, found.reverse.flatten.toArray)
  | room, some piece :: rest, found => if piece.length ≤ room then piecesInto (room - piece.length) rest (piece :: found) else (1#32, found.reverse.flatten.toArray)

/-- Writes a text as bytes where there is room for so many, character by character. `isStrict` says that what the encoding does not have is an error. -/
def encodedInto (encoding : BitVec 32) (isStrict : Bool) (other : Array (BitVec 16)) (room : BitVec 32) (units : Array (BitVec 16)) : BitVec 32 × Array (BitVec 8) :=
  piecesInto room.toNat ((bytesByPiece encoding units.toList).flatMap fun p => if p.isNone && !isStrict then bytesByPiece encoding other.toList else [p]) []

/-- Writes bytes as a text where there is room for so many characters. Latin-1 writes nothing when there is too little. -/
def decodedInto (encoding : BitVec 32) (isStrict : Bool) (other : Array (BitVec 16)) (room : BitVec 32) (bytes : Array (BitVec 8)) : BitVec 32 × Array (BitVec 16) :=
  if encoding = 28591#32 && room.toNat < bytes.size then (1#32, #[])
  else
    let instead := if encoding = 1200#32 || encoding = 1201#32 then other.toList.map fun u => some [u] else (lettersOf other.toList).map fun c => c.map unitsOfLetter
    piecesInto room.toNat ((unitsByPiece encoding bytes.toList).flatMap fun p => if p.isNone && !isStrict then instead else [p]) []

/-- Whether there are more bytes than an `int` can count. -/
def areTooMany (bytes : Array (BitVec 8)) : Bool := bytes.size > 2147483647

/-- The same for characters. -/
def areTooManyUnits (units : Array (BitVec 16)) : Bool := units.size > 2147483647

/-- So many bytes that stand at a place, as a span has them. -/
def Memory.bytesAt (m : Memory) (object cell offset : BitVec 64) (length : BitVec 32) : Array (BitVec 8) :=
  Array.ofFn (n := length.toNat) fun i => (m.cellAt object cell).read 8 (offset.toNat + i.val)

/-- The memory after bytes were written to a place, one behind the other. -/
def Memory.writeBytes (m : Memory) (object cell offset : BitVec 64) (bytes : Array (BitVec 8)) : Memory :=
  m.set object cell (bytes.toList.zipIdx.foldl (fun c (b, i) => c.write b (offset.toNat + i)) (m.cellAt object cell))

/-- The memory with a new array of bytes that has these. -/
def Memory.addBytes (m : Memory) (bytes : Array (BitVec 8)) : Memory :=
  m.add "byte[]" (BitVec.ofNat 32 bytes.size) fun c => if c = 0#64 then .bytes bytes.size (bytes.toList.foldr (fun b rest => b.toNat + 256 * rest) 0) else .nothing

/-- The memory with a new array of characters that has these. -/
def Memory.addUnits (m : Memory) (units : Array (BitVec 16)) : Memory :=
  m.add "char[]" (BitVec.ofNat 32 units.size) fun c => if c = 0#64 then .bytes (2 * units.size) (units.toList.foldr (fun u rest => u.toNat + 65536 * rest) 0) else .nothing

/-- The character for six bits in base64. `isForUrl` takes the two that an address can have. -/
def base64Letter (isForUrl : Bool) (n : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (if n < 26 then 65 + n else if n < 52 then 71 + n else if n < 62 then n - 4 else if n = 62 then (if isForUrl then 45 else 43) else if isForUrl then 95 else 47)

/-- Bytes in base64: four characters for three bytes. What the last ones do not fill is `=`, and nothing in an address. -/
def base64Of (isForUrl : Bool) : List (BitVec 8) → List (BitVec 16)
  | a :: b :: c :: rest =>
    base64Letter isForUrl (a.toNat / 4) :: base64Letter isForUrl (a.toNat % 4 * 16 + b.toNat / 16) :: base64Letter isForUrl (b.toNat % 16 * 4 + c.toNat / 64) ::
      base64Letter isForUrl (c.toNat % 64) :: base64Of isForUrl rest
  | [a, b] => [base64Letter isForUrl (a.toNat / 4), base64Letter isForUrl (a.toNat % 4 * 16 + b.toNat / 16), base64Letter isForUrl (b.toNat % 16 * 4)] ++ if isForUrl then [] else [61#16]
  | [a] => [base64Letter isForUrl (a.toNat / 4), base64Letter isForUrl (a.toNat % 4 * 16)] ++ if isForUrl then [] else [61#16, 61#16]
  | [] => []

/-- The same characters in lines of 76. `left` is how many the first line can still take. -/
def inLines (left : Nat) : List (BitVec 16) → List (BitVec 16)
  | [] => []
  | u :: rest => if left = 0 then 13#16 :: 10#16 :: u :: inLines 75 rest else u :: inLines (left - 1) rest

/-- What `Convert.ToBase64String` writes, and `Base64Url.EncodeToString` with `isForUrl`. -/
def toBase64 (isForUrl hasLines : Bool) (bytes : Array (BitVec 8)) : Array (BitVec 16) :=
  (if hasLines then inLines 76 (base64Of isForUrl bytes.toList) else base64Of isForUrl bytes.toList).toArray

/-- The six bits that a character of base64 stands for. -/
def base64Bits (u : BitVec 16) : Option Nat :=
  let n := u.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65) else if 97 ≤ n ∧ n ≤ 122 then some (n - 71) else if 48 ≤ n ∧ n ≤ 57 then some (n + 4) else if n = 43 then some 62 else if n = 47 then some 63 else none

/-- The bytes of a text in base64 without white space. Nothing when it is none. `isExact` says that the last character can have no bits that belong to no byte. -/
def ofBase64 (isExact : Bool) : List (BitVec 16) → Option (List (BitVec 8))
  | [] => some []
  | [a, b, c, d] => do
    let (x, y) := (← base64Bits a, ← base64Bits b)
    if d = 61#16 then
      if c = 61#16 then
        if isExact && y % 16 != 0 then none
        return [BitVec.ofNat 8 (x * 4 + y / 16)]
      let z ← base64Bits c
      if isExact && z % 4 != 0 then none
      return [BitVec.ofNat 8 (x * 4 + y / 16), BitVec.ofNat 8 (y * 16 + z / 4)]
    let (z, w) := (← base64Bits c, ← base64Bits d)
    return [BitVec.ofNat 8 (x * 4 + y / 16), BitVec.ofNat 8 (y * 16 + z / 4), BitVec.ofNat 8 (z * 64 + w)]
  | a :: b :: c :: d :: rest => do
    let (x, y, z, w) := (← base64Bits a, ← base64Bits b, ← base64Bits c, ← base64Bits d)
    return BitVec.ofNat 8 (x * 4 + y / 16) :: BitVec.ofNat 8 (y * 16 + z / 4) :: BitVec.ofNat 8 (z * 64 + w) :: (← ofBase64 isExact rest)
  | _ => none

/-- What `Convert.FromBase64String` reads: whether the text is base64, and its bytes. Blanks, tabs and ends of lines can stand anywhere. `isExact` is so since .NET 11. -/
def fromBase64 (isExact : Bool) (units : Array (BitVec 16)) : Bool × Array (BitVec 8) :=
  match ofBase64 isExact (units.toList.filter fun u => !(u = 32#16 || u = 9#16 || u = 10#16 || u = 13#16)) with
  | some bytes => (true, bytes.toArray)
  | none => (false, #[])

/-- What `Convert.ToHexString` writes: two characters for each byte. -/
def toHex (isLower : Bool) (bytes : Array (BitVec 8)) : Array (BitVec 16) :=
  let digit (n : Nat) : BitVec 16 := BitVec.ofNat 16 (if n < 10 then 48 + n else if isLower then 87 + n else 55 + n)
  (bytes.toList.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)]).toArray

/-- The number that a hexadecimal digit stands for. -/
def hexBits (u : BitVec 16) : Option Nat :=
  let n := u.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48) else if 65 ≤ n ∧ n ≤ 70 then some (n - 55) else if 97 ≤ n ∧ n ≤ 102 then some (n - 87) else none

def ofHex : List (BitVec 16) → Option (List (BitVec 8))
  | [] => some []
  | a :: b :: rest => do
    let (x, y) := (← hexBits a, ← hexBits b)
    return BitVec.ofNat 8 (x * 16 + y) :: (← ofHex rest)
  | _ => none

/-- What `Convert.FromHexString` reads: whether the text has two hexadecimal digits for each byte and nothing else, and the bytes. -/
def fromHex (units : Array (BitVec 16)) : Bool × Array (BitVec 8) :=
  match ofHex units.toList with
  | some bytes => (true, bytes.toArray)
  | none => (false, #[])

/-- Whether there is a zero among the characters. .NET ends a text that stands for a wrong character there, and then throws for the next wrong one. -/
def hasZero (units : Array (BitVec 16)) : Bool := units.any fun u => u = 0#16

/-! Dates as texts. A point in time is a number of 64 bits as `DateTime` has it: the ticks of 100 nanoseconds since 1 January of the year 1, and in the two highest bits whether it is a time of no known zone (0), of UTC (1) or of the machine. -/

/-- The characters of a text of this library. -/
def unitsIn (text : String) : List (BitVec 16) := text.toList.map fun c => BitVec.ofNat 16 c.toNat

/-- A number in decimal digits with zeros in front, at least so many. -/
def padded (least n : Nat) : List (BitVec 16) := (digits 10 false least n).toList

/-- Year, month and day after so many days since 1 January of the year 1. -/
def dateAfter (days : Nat) : Nat × Nat × Nat :=
  let in400 := days % 146097
  let hundreds := min (in400 / 36524) 3
  let in100 := in400 - hundreds * 36524
  let in4 := in100 % 1461
  let years := min (in4 / 365) 3
  let year := days / 146097 * 400 + hundreds * 100 + in100 / 1461 * 4 + years + 1
  let day := in4 - years * 365
  let more := if year % 4 = 0 ∧ (year % 100 ≠ 0 ∨ year % 400 = 0) then 1 else 0
  let begins := [0, 31, 59 + more, 90 + more, 120 + more, 151 + more, 181 + more, 212 + more, 243 + more, 273 + more, 304 + more, 334 + more]
  let month := (begins.filter fun b => b ≤ day).length
  (year, month, day - begins.getD (month - 1) 0 + 1)

def dayNames : List String := ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]
def monthNames : List String := ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"]

/-- A name, or its first three characters. -/
def named (names : List String) (i count : Nat) : List (BitVec 16) := (if count = 3 then fun u => u.take 3 else id) (unitsIn (names.getD i ""))

/-- How far the clock of a zone is from UTC, in ticks: `+2`, `+02` or `+02:00`. -/
def zoneUnits (count : Nat) (zone : BitVec 64) : List (BitVec 16) :=
  let minutes := zone.toInt.natAbs / 600000000
  (if zone.msb then 45#16 else 43#16) :: if count ≤ 1 then padded 1 (minutes / 60 % 24) else padded 2 (minutes / 60 % 24) ++ if count = 2 then [] else 58#16 :: padded 2 (minutes % 60)

/-- The text between two quotes, and what comes behind it. -/
def quoted (quote : BitVec 16) : List (BitVec 16) → List (BitVec 16) × List (BitVec 16)
  | [] => ([], [])
  | u :: rest =>
    if u = quote then ([], rest)
    else if u = 92#16 then
      match rest with
      | [] => ([], [])
      | next :: behind => let (text, left) := quoted quote behind; (next :: text, left)
    else let (text, left) := quoted quote rest; (u :: text, left)

/-- The digits of a part of a second, `count` of them. With `isShort` without the zeros at the end. -/
def fraction (isShort : Bool) (count ticks : Nat) : List (BitVec 16) :=
  let all := padded count (ticks % 10000000 / 10 ^ (7 - count))
  if isShort then (all.reverse.dropWhile fun u => u = 48#16).reverse else all

/-- Goes through a format. `piece` says what stands for a letter of it that is there `count` times, and nothing for any other character. What was written so far comes from the last character to the first. A part of a second that is zero takes the
point in front of it away where `isDate` says so. -/
def formatLoop (isDate : Bool) (piece : Nat → Nat → Option (List (BitVec 16))) : Nat → List (BitVec 16) → List (BitVec 16) → List (BitVec 16)
  | 0, _, written => written
  | _, [], written => written
  | left + 1, u :: rest, written =>
    if u = 39#16 ∨ u = 34#16 then let (text, behind) := quoted u rest; formatLoop isDate piece left behind (text.reverse ++ written)
    else if u = 92#16 then formatLoop isDate piece left (rest.drop 1) ((rest.take 1) ++ written)
    else if u = 37#16 then formatLoop isDate piece left (rest.drop 1) (formatLoop isDate piece left (rest.take 1) written)
    else
      let more := if u = 75#16 then 0 else (rest.takeWhile fun v => v = u).length
      match piece u.toNat (more + 1) with
      | none => formatLoop isDate piece left rest (u :: written)
      | some [] => formatLoop isDate piece left (rest.drop more) (if isDate ∧ u = 70#16 ∧ written.head? = some 46#16 then written.drop 1 else written)
      | some text => formatLoop isDate piece left (rest.drop more) (text.reverse ++ written)

/-- What .NET writes for bits that are no point in time. No constructor of `DateTime` makes such ones, and nobody says what is written for them. -/
opaque noDate (format : Array (BitVec 16)) (time zone : BitVec 64) : Array (BitVec 16)

/-- What .NET writes for a point in time in a format of several characters, in the invariant culture. `zone` is how far the clock is from UTC, in ticks. -/
def dateUnits (format : Array (BitVec 16)) (time zone : BitVec 64) : Array (BitVec 16) :=
  if time.toNat % 2 ^ 62 > 3155378975999999999 then noDate format time zone else
  let ticks := time.toNat % 2 ^ 62
  let kind := time.toNat / 2 ^ 62
  let (year, month, day) := dateAfter (ticks / 864000000000)
  let hour := ticks / 36000000000 % 24
  let noon := if hour < 12 then "AM" else "PM"
  let piece (u count : Nat) : Option (List (BitVec 16)) :=
    if u = 72 then some (padded (min count 2) hour)
    else if u = 104 then some (padded (min count 2) (if hour % 12 = 0 then 12 else hour % 12))
    else if u = 109 then some (padded (min count 2) (ticks / 600000000 % 60))
    else if u = 115 then some (padded (min count 2) (ticks / 10000000 % 60))
    else if u = 102 then some (fraction false count ticks)
    else if u = 70 then some (fraction true count ticks)
    else if u = 116 then some ((unitsIn noon).take (if count = 1 then 1 else 2))
    else if u = 100 then some (if count ≤ 2 then padded count day else named dayNames ((ticks / 864000000000 + 1) % 7) count)
    else if u = 77 then some (if count ≤ 2 then padded count month else named monthNames (month - 1) count)
    else if u = 121 then some (if count ≤ 2 then padded count (year % 100) else padded count year)
    else if u = 103 then some (unitsIn "A.D.")
    else if u = 122 then some (zoneUnits count (if kind = 1 then 0 else zone))
    else if u = 75 then some (if kind = 0 then [] else if kind = 1 then [90#16] else zoneUnits 3 zone)
    else none
  (formatLoop true piece (2 * format.size + 2) format.toList []).reverse.toArray

/-- What `TimeSpan.ToString()` writes for a length of time in ticks. `kind` is 0 for that, 1 for the format `g` and 2 for `G` in the invariant culture. -/
def spanUnits (kind : BitVec 32) (time : BitVec 64) : Array (BitVec 16) :=
  let ticks := time.toInt.natAbs
  let days := ticks / 864000000000
  let part := fraction (kind = 1#32) 7 ticks
  let sign : List (BitVec 16) := if time.msb then [45#16] else []
  let front : List (BitVec 16) := if days ≠ 0 ∨ kind = 2#32 then padded 1 days ++ [if kind = 0#32 then 46#16 else 58#16] else []
  let clock := padded (if kind = 1#32 then 1 else 2) (ticks / 36000000000 % 24) ++ 58#16 :: padded 2 (ticks / 600000000 % 60) ++ 58#16 :: padded 2 (ticks / 10000000 % 60)
  (sign ++ front ++ clock ++ if ticks % 10000000 = 0 ∧ kind ≠ 2#32 then [] else 46#16 :: part).toArray

/-- The same in a format of several characters. -/
def spanInFormat (format : Array (BitVec 16)) (time : BitVec 64) : Array (BitVec 16) :=
  let ticks := time.toInt.natAbs
  let piece (u count : Nat) : Option (List (BitVec 16)) :=
    if u = 100 then some (padded count (ticks / 864000000000))
    else if u = 104 then some (padded count (ticks / 36000000000 % 24))
    else if u = 109 then some (padded count (ticks / 600000000 % 60))
    else if u = 115 then some (padded count (ticks / 10000000 % 60))
    else if u = 102 then some (fraction false count ticks)
    else if u = 70 then some (fraction true count ticks)
    else none
  (formatLoop false piece (2 * format.size + 2) format.toList []).reverse.toArray

/-- How far the clock of the machine is from UTC at a point in time, in ticks. The system says which zone it is in. -/
opaque Memory.localZone (m : Memory) (time : BitVec 64) : BitVec 64

/-- What .NET writes for a point in time in a format, with the calendar, the names and the signs of a culture: 0 and the text, 1 when the patterns of the culture are none, 2 when its calendar does not have that day. `zone` is the smallest number
when the time has none of its own. -/
opaque Memory.dateInCulture (m : Memory) (dates : BitVec 64) (format : Array (BitVec 16)) (time zone : BitVec 64) : BitVec 32 × Array (BitVec 16)

/-! Types as texts. -/

/-- What .NET says of a type as a text: `Name`, `FullName`, `Namespace`, `AssemblyQualifiedName` or `ToString`. It is always the same. Of a type that the code names a model mostly says the characters. -/
opaque typeText (type : BitVec 64) (question : String) : Array (BitVec 16)

/-- The object of such a text. .NET keeps it, but the collector can take it, and then the next call makes another one. So nothing says that two calls give the same object. -/
opaque Memory.keptTypeText (m : Memory) (type : BitVec 64) (question : String) : BitVec 64

/-- The number that .NET gives a new `GCHandle` or a new weak reference. It is the address of a place with 8 bytes, so its last three bits are 0, and .NET writes something of its own into them. Such a handle has an object as a `DependentHandle`
has its target, and in the place of the dependent one the number 1 when it keeps the object, and 0 when the collector may take it. -/
def Memory.newGCHandle (m : Memory) : BitVec 64 := m.newHandle <<< 3

/-- The memory with a block of so many bytes that the system gives outside of all objects of .NET, as `NativeMemory.AllocZeroed` has it. It has the number `m.next`. -/
def Memory.addBlock (m : Memory) (size : BitVec 64) : Memory := m.add "memory of the system" 0#32 fun c => if c = 0#64 then .bytes size.toNat 0 else .nothing

/-- The memory when the system has such a block back. Nothing stands there any more, and nothing is said of whoever goes there. -/
def Memory.freeBlock (m : Memory) (object : BitVec 64) : Memory :=
  { m with objects := fun o => if o = object then { m.objects o with cells := fun _ => .nothing } else m.objects o }

/-- How many bytes a block has. -/
def Memory.sizeOfBlock (m : Memory) (object : BitVec 64) : BitVec 64 := match m.cellAt object 0#64 with
  | .bytes size _ => BitVec.ofNat 64 size
  | _ => 0#64

/-! Delegates that call several methods. `+` and `-` make them, and nobody changes one. The length of such a one says how many delegates it is made of, each of which calls one method, and they stand from the third cell on. Before them stands the
object that the last of them calls its method on, and the name of no method. For a delegate that calls one method alone the length is 0. -/

/-- The delegates that one is made of, in their order. -/
def Memory.callsOf (m : Memory) (delegate : BitVec 64) : List (BitVec 64) :=
  if m.length delegate = 0#32 then [delegate] else (List.range (m.length delegate).toNat).map fun n => m.readObject delegate (BitVec.ofNat 64 (n + 2))

/-- Whether a delegate calls one method alone. -/
def Memory.callsOne (m : Memory) (delegate : BitVec 64) : Bool := decide (m.length delegate = 0#32)

/-- One of the delegates that one is made of, and null behind the last one. -/
def Memory.callAt (m : Memory) (delegate : BitVec 64) (index : BitVec 32) : BitVec 64 := (m.callsOf delegate).getD index.toNat 0#64

/-- Whether two delegates, each of which calls one method alone, call the same one on the same object. -/
def Memory.isSameCall (m : Memory) (a b : BitVec 64) : Bool := match m.cellAt a 1#64, m.cellAt b 1#64 with
  | .code first, .code second => decide (first = second) && decide (m.readObject a 0#64 = m.readObject b 0#64)
  | _, _ => false

/-- `Equals` of a delegate: whether the other object is a delegate of the same type that calls the same methods on the same objects, in the same order. -/
def Memory.isSameDelegate (m : Memory) (a b : BitVec 64) : Bool :=
  m.isSameType a b && decide ((m.callsOf a).length = (m.callsOf b).length) && ((m.callsOf a).zip (m.callsOf b)).all fun (x, y) => m.isSameCall x y

/-- The memory with a new delegate that is of the type of another one and is made of several. -/
def Memory.addCalls (m : Memory) (like : BitVec 64) (calls : List (BitVec 64)) : Memory :=
  m.add (m.objects like).type (BitVec.ofNat 32 calls.length) fun c =>
    if c = 0#64 then .object (m.readObject (calls.getLastD 0#64) 0#64) else if c = 1#64 then .code "" else match calls[c.toNat - 2]? with
      | some call => .object call
      | none => .nothing

/-- `Delegate.Combine` for two delegates of one type: the new one has all that the first is made of, and then all of the second. -/
def Memory.addCombined (m : Memory) (a b : BitVec 64) : Memory := m.addCalls a (m.callsOf a ++ m.callsOf b)

/-- What one delegate is made of without the last place where all of another one stands in it. All of it when there is no such place. -/
def Memory.callsWithout (m : Memory) (a b : BitVec 64) : List (BitVec 64) :=
  let all := m.callsOf a
  let some := m.callsOf b
  match (List.range (all.length + 1 - some.length)).reverse.find? fun i => ((all.drop i).zip some).all fun (x, y) => m.isSameCall x y with
  | .some i => all.take i ++ all.drop (i + some.length)
  | .none => all

/-- What `Delegate.Remove` gives for two delegates of one type: the first when the second does not stand in it, null when nothing is left, and the one that is left when there is only one. -/
def Memory.withoutCalls (m : Memory) (a b : BitVec 64) : BitVec 64 := match m.callsWithout a b with
  | [] => 0#64
  | [one] => one
  | several => if several.length = (m.callsOf a).length then a else m.next

/-- The memory after that, with a new delegate where there are several left. -/
def Memory.removeCalls (m : Memory) (a b : BitVec 64) : Memory := match m.callsWithout a b with
  | [] => m
  | [_] => m
  | several => if several.length = (m.callsOf a).length then m else m.addCalls a several

/-- The memory with the new array that `GetInvocationList` gives. -/
def Memory.addCallList (m : Memory) (delegate : BitVec 64) : Memory :=
  m.add "System.Delegate[]" (BitVec.ofNat 32 (m.callsOf delegate).length) fun c => match (m.callsOf delegate)[c.toNat]? with
    | some call => .object call
    | none => .nothing

/-- What `GetHashCode` gives for a delegate of a type that calls these methods on these objects. It is always the same. -/
opaque hashOfCalls (type : String) (calls : List (BitVec 64 × String)) : BitVec 32

/-- `GetHashCode` of a delegate. -/
def Memory.hashOfDelegate (m : Memory) (delegate : BitVec 64) : BitVec 32 :=
  hashOfCalls (m.objects delegate).type ((m.callsOf delegate).map fun call => (m.readObject call 0#64, match m.cellAt call 1#64 with
    | .code method => method
    | _ => ""))

/-! Arrays of objects that are of a more exact type than the variables that have them, as a `string[]` in one of the type `object[]`. -/

/-- Whether an array of the first type takes an object of the second one. -/
opaque takes (array object : String) : Bool

/-- Whether an array takes an object or null. For another one there is an exception when it is written to an element. -/
def Memory.canHold (m : Memory) (array value : BitVec 64) : Bool := decide (value = 0#64) || takes (m.objects array).type (m.objects value).type

/-- How many of the elements that stand in an array from `first` on another array takes, until the first one that it does not take. -/
def Memory.fitting (m : Memory) (array source first count : BitVec 64) : BitVec 64 :=
  match (List.range count.toNat).find? fun n => !m.canHold array (m.readObject source (first + BitVec.ofNat 64 n)) with
  | some n => BitVec.ofNat 64 n
  | none => count

/-- Whether the type of one object is below that of another one. -/
def Memory.isBelowTypeOf (m : Memory) (object above : BitVec 64) : Bool := isBelow (m.objects object).type (m.objects above).type

/-- Whether so many elements stand there in an array of this type or of one below it, when each element is an object. -/
def Memory.holdsObjects (m : Memory) (object : BitVec 64) (type : String) (cell offset count : BitVec 64) : Bool :=
  (m.isOf object type || isBelow (m.objects object).type type) && decide (offset = 0#64) && decide (cell.toNat + count.toNat ≤ (m.length object).toNat)

/-- How many bytes a `Vector<T>` has: 16 on a processor of x86 without AVX2 and on most of ARM, and 32 with AVX2. Settings of .NET can change it. -/
opaque Processor.bytesOfVector : Nat

/-- What a model with a `Vector<T>` has in its name `.when`: this is the processor, or the setting, that it is about. -/
def LongVectors : Prop := Processor.bytesOfVector = 32

/-! Instructions of the processor for several numbers at once, which are no calculation with each pair of them alone. -/

namespace Instruction

/-- A number in the 16 bits of a lane, or the nearest one that has room there. -/
def saturate16 (n : Int) : BitVec 16 := BitVec.ofInt 16 (if n < -32768 then -32768 else if 32767 < n then 32767 else n)

/-- `MultiplyAddAdjacent` for bytes: each two products, of a byte without a sign and one with a sign, as one sum. -/
def sumsOfBytes (a b : BitVec 64) : BitVec 64 :=
  Vector.ofLanes 16 (fun i => saturate16 ((Vector.lane 8 a (2 * i)).toNat * (Vector.lane 8 b (2 * i)).toInt + (Vector.lane 8 a (2 * i + 1)).toNat * (Vector.lane 8 b (2 * i + 1)).toInt)) 4

/-- The same for numbers of 16 bits with a sign. Only the lowest 32 bits of a sum are kept. -/
def sumsOfWords (a b : BitVec 64) : BitVec 64 :=
  Vector.ofLanes 32 (fun i => (Vector.lane 16 a (2 * i)).signExtend 32 * (Vector.lane 16 b (2 * i)).signExtend 32 + (Vector.lane 16 a (2 * i + 1)).signExtend 32 * (Vector.lane 16 b (2 * i + 1)).signExtend 32) 2

/-- `SumAbsoluteDifferences`: how far the eight bytes of two blocks are apart, together. -/
def distances (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (((List.range 8).map fun i => let x := (Vector.lane 8 a i).toNat; let y := (Vector.lane 8 b i).toNat; (x - y) + (y - x)).foldl (· + ·) 0)

/-- A product in which nothing is carried from one bit to the next. -/
def carrylessOf (a b : Nat) : (bits : Nat) → Nat
  | 0 => 0
  | bits + 1 => Nat.xor (if Nat.testBit a bits then b <<< bits else 0) (carrylessOf a b bits)

/-- `Pclmulqdq.CarrylessMultiply` -/
def carryless (a b : BitVec 64) : BitVec 128 := BitVec.ofNat 128 (carrylessOf a.toNat b.toNat 64)

/-- One of 256 bytes that stand in a number, the lowest first. -/
def entry (table : Nat) (byte : BitVec 8) : BitVec 8 := BitVec.ofNat 8 (table >>> (8 * byte.toNat))

/-- The table of AES that gives another byte for each byte, and the one that gives the first byte back. -/
def tableOfAes : Nat := 0x16bb54b00f2d99416842e6bf0d89a18cdf2855cee9871e9b948ed9691198f8e19e1dc186b95735610ef6034866b53e708a8bbd4b1f74dde8c6b4a61c2e2578ba08ae7a65eaf4566ca94ed58d6d37c8e779e4959162acd3c25c2406490a3a32e0db0b5ede14b8ee4688902a22dc4f816073195d643d7ea7c41744975fec130ccdd2f3ff1021dab6bcf5389d928f40a351a89f3c507f02f94585334d43fbaaefd0cf584c4a39becb6a5bb1fc20ed00d153842fe329b3d63b52a05a6e1b1a2c830975b227ebe28012079a059618c323c7041531d871f1e5a534ccf73f362693fdb7c072a49cafa2d4adf04759fa7dc982ca76abd7fe2b670130c56f6bf27b777c63
def inverseTableOfAes : Nat := 0x7d0c2155631469e126d677ba7e042b17619953833cbbebc8b0f52aae4d3be0a0ef9cc9939f7ae52d0d4ab519a97f51605fec8027591012b131c7078833a8dd1ff45acd78fec0db9a2079d2c64b3e56fc1bbe18aa0e62b76f89c5291d711af1476edf751ce837f9e28535ade72274ac9673e6b4f0cecff297eadc674f4111913a6b8a130103bdafc1020f3fca8f1e2cd00645b3b80558e4f70ad3bc8c00abd890849d8da75746155edab9edfd5048706c92b6655dcc5ca4d41698688664f6f87225d18b6d49a25b76b224d92866a12e084ec3fa420b954cee3d23c2a632947b54cbe9dec444438e3487ff2f9b8239e37cfbd7f3819ea340bf38a53630d56a0952

/-- A byte of a state of AES. Four of them are a column. -/
def byteOf (state : BitVec 128) (i : Nat) : BitVec 8 := (state >>> (8 * i)).setWidth 8

def ofBytes (each : Nat → BitVec 8) : (count : Nat) → BitVec 128
  | 0 => 0#128
  | count + 1 => ofBytes each count ||| ((each count).setWidth 128 <<< (8 * count))

/-- Two times a byte, in the numbers of AES. -/
def twice (b : BitVec 8) : BitVec 8 := (b <<< 1) ^^^ (if b.msb then 0x1b#8 else 0#8)

/-- `Aes.EncryptLast` before the key: each row of the state goes on by its number, and each byte gives the one of the table. -/
def aesEncryptLast (state : BitVec 128) : BitVec 128 := ofBytes (fun i => entry tableOfAes (byteOf state ((i + 4 * (i % 4)) % 16))) 16

/-- `Aes.Encrypt` before the key: after that, the four bytes of each column are mixed. -/
def aesEncrypt (state : BitVec 128) : BitVec 128 :=
  let s := aesEncryptLast state
  ofBytes (fun i =>
    let at' := fun n => byteOf s (4 * (i / 4) + (i + n) % 4)
    twice (at' 0) ^^^ twice (at' 1) ^^^ at' 1 ^^^ at' 2 ^^^ at' 3) 16

/-- `Aes.DecryptLast` before the key. -/
def aesDecryptLast (state : BitVec 128) : BitVec 128 := ofBytes (fun i => entry inverseTableOfAes (byteOf state ((i + 12 * (i % 4)) % 16))) 16

/-- `Aes.InverseMixColumns`: the factors are 14, 11, 13 and 9. -/
def aesInverseMix (s : BitVec 128) : BitVec 128 :=
  ofBytes (fun i =>
    let at' := fun n => byteOf s (4 * (i / 4) + (i + n) % 4)
    let all := at' 0 ^^^ at' 1 ^^^ at' 2 ^^^ at' 3
    -- 8 times all four, 4 times the first and the third, twice the first two, and each but the first once.
    twice (twice (twice all)) ^^^ twice (twice (at' 0 ^^^ at' 2)) ^^^ twice (at' 0 ^^^ at' 1) ^^^ at' 1 ^^^ at' 2 ^^^ at' 3) 16

/-- `Aes.Decrypt` before the key. -/
def aesDecrypt (state : BitVec 128) : BitVec 128 := aesInverseMix (aesDecryptLast state)

/-- `Aes.KeygenAssist`: the second and the fourth number of 32 bits with other bytes, and the same once more with the bytes moved by one place and a constant. -/
def aesKeygen (key : BitVec 128) (constant : BitVec 8) : BitVec 128 :=
  ofBytes (fun i =>
    let from' := 4 * (2 * (i / 8) + 1)
    if i % 8 < 4 then entry tableOfAes (byteOf key (from' + i % 4))
    else entry tableOfAes (byteOf key (from' + (i + 1) % 4)) ^^^ (if i % 4 = 0 then constant else 0#8)) 16

end Instruction

/-! Arrays whose elements are of a type that only the running program knows. -/

/-- The full name of a type by its object: `typeOf` the other way round. -/
opaque nameOfType (type : BitVec 64) : String

/-- What an element of an array is that is no object: so many bytes, or these cells, without a value. -/
opaque elementOf (type : BitVec 64) : BitVec 64 ⊕ List Cell := .inl 0#64

/-- `Array.CreateInstance` for a type and a length. Every element is null, or a struct or an address in which everything is zero. -/
def Memory.addArrayOf (m : Memory) (type : BitVec 64) (length : BitVec 32) : Memory :=
  if typeSays type "IsValueType" 0#64 || typeSays type "IsPointer" 0#64 || typeSays type "IsFunctionPointer" 0#64 then
    match elementOf type with
    | .inl size => m.addNumbers (nameOfType type ++ "[]") size length
    | .inr cells => m.addArray (nameOfType type ++ "[]") cells length
  else m.addArray (nameOfType type ++ "[]") [.object 0#64] length

/-! Texts that .NET makes by writing into a new one. -/

/-- The memory when such a text is finished. From now on it is a `string`, and nobody changes it any more. Every other object stays as it is. -/
def Memory.finishText (m : Memory) (text : BitVec 64) : Memory :=
  { m with objects := fun o => if o = text && decide ((m.objects o).type = "a text that is being made") then { m.objects o with type := "string" } else m.objects o }

/-- In every call that a theorem speaks about, the class of an object says which interfaces it has. In .NET an object can also say it itself, by `IDynamicInterfaceCastable`, or ask COM, and then it need not say the same each time. A model has this in its name `.when` where it asks an object for an interface
and does not know its class. Nothing can prove it. -/
opaque InterfacesByClass : Prop

/-- In every call that a theorem speaks about, an address ends with what makes it good. Who is given a place by `ref` can keep its address, and use it in a later call. Who has a pointer to an object that `fixed` holds can use it after the `fixed`,
when the collector has moved the object. This says that nobody does either. A model has this in its name `.when` where it gives somebody such a pointer, or says of a place that a later call leaves it as it is. Nothing can prove it. -/
opaque AddressesEnd : Prop

/-- The memory when nobody knows what some cells of an object have in them. Each still has something of its kind. -/
def Memory.forgetSome (m : Memory) (object first count : BitVec 64) : Memory :=
  { m.ask with objects := fun o => if o = object then { m.objects o with cells := (fun c =>
      if (c - first).toNat < count.toNat then
        match (m.objects o).cells c with
        | .bytes size _ => .bytes size (BitVec.ofNat (8 * size) (m.leftover o c 0#64)).toNat
        | .object _ => .object (m.leftObject o c)
        | .place _ _ _ => .place (m.leftObject o c) (BitVec.ofNat 64 (m.leftover o c 0#64)) (BitVec.ofNat 64 (m.leftover o c 1#64))
        | other => other
      else (m.objects o).cells c) } else m.objects o }

/-- `overlaid` for a struct with references in it, which has `count` whole cells. Nobody knows what the copy has where it was read from cells that belong to both places. -/
def Memory.overlaidCells (m : Memory) (object cell source cell' count : BitVec 64) : Memory :=
  if object = source ∧ cell ≠ cell' then
    if (cell - cell').ult count then m.forgetSome object (cell + (cell - cell')) (count - (cell - cell'))
    else if (cell' - cell).ult count then m.forgetSome object cell (count - (cell' - cell))
    else m
  else m

end Dotnet
