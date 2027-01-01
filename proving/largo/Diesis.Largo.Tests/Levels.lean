/-! What Diesis.Largo.Tests/levels.ndjson was made from. The tests ask for these constants with other levels, again and again.
What the levels make of each of them is needed at another place: the value of a definition, the rule of a recursor, the levels of a constructor, and the types of two projections. -/
namespace Levels
universe u
def Same (α : Sort u) : Sort u := (fun β : Sort u => β) α
inductive Chain (α : Type u) : Nat → Type u where
  | none : Chain α .zero
  | more (n : Nat) (first : α) (others : Chain α n) : Chain α n.succ
structure Carrier : Type (u + 1) where
  type : Type u
/-- Its values are proofs, so its recursor asks whether the constructor fits. -/
structure Both (α : Type u) : Prop where
  first : ∀ a : α, a = a
  second : ∀ a : α, a = a
noncomputable def count (α : Type u) (n : Nat) (chain : Chain α n) : Nat := chain.rec .zero fun _ _ _ before => before.succ
theorem one : count Nat _ (.more .zero .zero .none) = .succ .zero := rfl
theorem two : count Nat _ (.more _ .zero (.more .zero .zero .none)) = .succ (.succ .zero) := rfl
theorem three : count Nat _ (.more _ .zero (.more _ .zero (.more .zero .zero .none))) = .succ (.succ (.succ .zero)) := rfl
theorem small (a : Same.{1} Nat) : a = a := rfl
theorem large (α : Same.{2} Type) : α = α := rfl
theorem both (α : Type u) (first second : ∀ a : α, a = a) : Both.rec (motive := fun _ => Nat) (fun _ _ => .zero) (.mk first second) = Nat.zero := rfl
theorem type (a : Carrier.type.{0} ⟨Nat⟩) : a = a := rfl
theorem proof (α : Type u) (both : Both α) (a : α) : a = a := both.first a
end Levels
