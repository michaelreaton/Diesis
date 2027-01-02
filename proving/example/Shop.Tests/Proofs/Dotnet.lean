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

/-! ### Texts without regard to case

`StringComparison.OrdinalIgnoreCase` compares two texts by the upper case of their characters, one by one. For ASCII that is the same everywhere. For all others .NET asks the library of the computer on which it runs (ICU, or
Windows), or a table of its own, and these grow with Unicode. So the upper case of such a character is an unknown function here: the same one always gives the same.

Three things are the same on all of them, and the definitions have them: no character outside of ASCII has one of ASCII as its upper case (the long s and the i without a dot stay what they are), half of a character without its
other half stays what it is and is the upper case of nothing else, and the upper case of a character with two halves has two halves.
-/

/-- The ways to ask .NET which of two texts comes first: `string.Compare`, `string.CompareOrdinal`, `Compare` of a `StringComparer`, and `CompareTo` of two spans. -/
inductive Way where
  | compare
  | compareOrdinal
  | comparer
  | spans

namespace Unicode
/-- What the computer has as the upper case of a character of 16 bits that is not in ASCII. Only that it is always the same is known. -/
opaque upperOfUnit (c : BitVec 16) : BitVec 16

/-- The same for a character with two halves. -/
opaque upperOfPair (high low : BitVec 16) : BitVec 16 × BitVec 16

/-- The first half of a character. -/
def isHigh (c : BitVec 16) : Bool := (0xd800#16).ule c && c.ult 0xdc00#16

/-- The second half of a character. -/
def isLow (c : BitVec 16) : Bool := (0xdc00#16).ule c && c.ult 0xe000#16

/-- The upper case of one unit that stands alone. -/
def upperUnit (c : BitVec 16) : BitVec 16 :=
  if c.ult 0x80#16 then (if (0x61#16).ule c && c.ule 0x7a#16 then c - 0x20#16 else c)
  else if isHigh c || isLow c || (upperOfUnit c).ult 0x80#16 || isHigh (upperOfUnit c) || isLow (upperOfUnit c) then c else upperOfUnit c

/-- The upper case of a character with two halves. -/
def upperPair (high low : BitVec 16) : BitVec 16 × BitVec 16 :=
  if isHigh (upperOfPair high low).1 && isLow (upperOfPair high low).2 then upperOfPair high low else (high, low)

/-- The upper case of a text, which is as long as the text. -/
def upper : List (BitVec 16) → List (BitVec 16)
  | [] => []
  | [c] => [upperUnit c]
  | c :: d :: rest => if isHigh c && isLow d then (upperPair c d).1 :: (upperPair c d).2 :: upper rest else upperUnit c :: upper (d :: rest)

/-- Whether two texts are equal for `StringComparison.OrdinalIgnoreCase`. A search asks this of the part that it has cut out, where half of a character at the edge stands alone. -/
def sameIgnoringCase (a b : Array (BitVec 16)) : Bool := upper a.toList == upper b.toList

/-- Which of two texts comes first, by the first units that differ. Nothing where both of these are 0xd800 or more: there, a character with two halves comes last on one system and not on another. -/
def order : List (BitVec 16) → List (BitVec 16) → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | x :: a, y :: b => if x = y then order a b else if (0xd800#16).ule x && (0xd800#16).ule y then none else some (if x.ult y then .lt else .gt)

/-- The number for two texts that are not equal. .NET promises only whether it is below zero or above, and not that two ways to ask give the same one. -/
opaque orderNumber (way : Way) (a b : Text) : BitVec 32

/-- Which of two texts comes first where the computer decides it, because both have a character from `U+D800` on at the first place at which they differ. In whatever way .NET is asked, it is the same one. -/
opaque isFirst (a b : Text) : Bool

/-- This number where it is below zero, and another one that is where it is not. -/
def belowZero (number : BitVec 32) : BitVec 32 := if number.slt 0#32 then number else 0xffffffff#32

/-- The same for a number above zero. -/
def aboveZero (number : BitVec 32) : BitVec 32 := if (0#32).slt number then number else 1#32

/-- What each of these ways gives with `StringComparison.OrdinalIgnoreCase`: 0 for equal texts only, and otherwise a number of which no more than the sign is known. -/
def compareIgnoringCase (way : Way) (a b : Array (BitVec 16)) : BitVec 32 :=
  match order (upper a.toList) (upper b.toList) with
  | some .eq => 0#32
  | some .lt => belowZero (orderNumber way (.of a) (.of b))
  | some .gt => aboveZero (orderNumber way (.of a) (.of b))
  | none => if isFirst (.of a) (.of b) then belowZero (orderNumber way (.of a) (.of b)) else aboveZero (orderNumber way (.of a) (.of b))

/-- What it gives for null and a text. Null comes before every text, and no more is known of this number either. -/
def compareNull (way : Way) (text : Array (BitVec 16)) : BitVec 32 := belowZero (orderNumber way .null (.of text))

/-- The same for a text and null. -/
def compareWithNull (way : Way) (text : Array (BitVec 16)) : BitVec 32 := aboveZero (orderNumber way (.of text) .null)
end Unicode

/-! ### Texts in the order of the numbers of their characters

`StringComparison.Ordinal`, `StringComparer.Ordinal` and `string.CompareOrdinal`. Which text comes first is the same on every computer. The number that says so is not: two versions of .NET give different ones, and so do a `string`
and a span with the same characters. Only its sign is promised, so each way to ask has a number of its own.
-/

namespace Ordinal
/-- Which of two texts comes first: the one with the smaller number where they differ first, and when one is the beginning of the other, the shorter one. -/
def order : List (BitVec 16) → List (BitVec 16) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: a, y :: b => if x = y then order a b else if x.ult y then .lt else .gt

/-- The number that .NET gives for two texts that are not equal. -/
opaque number (way : Way) (a b : Text) : BitVec 32

/-- 0 for what is equal, and otherwise this number where its sign is right. -/
def signed (order : Ordering) (number : BitVec 32) : BitVec 32 :=
  match order with
  | .eq => 0#32
  | .lt => Unicode.belowZero number
  | .gt => Unicode.aboveZero number

/-- What each of these ways gives for two texts, or for two spans with such characters. -/
def compare (way : Way) (a b : Array (BitVec 16)) : BitVec 32 := signed (order a.toList b.toList) (number way (.of a) (.of b))

/-- For null and a text. Null comes before every text. -/
def compareNull (way : Way) (text : Array (BitVec 16)) : BitVec 32 := Unicode.belowZero (number way .null (.of text))

/-- For a text and null. -/
def compareWithNull (way : Way) (text : Array (BitVec 16)) : BitVec 32 := Unicode.aboveZero (number way (.of text) .null)
end Ordinal

end Dotnet
