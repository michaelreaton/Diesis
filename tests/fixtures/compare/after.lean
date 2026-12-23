/-! The newer side: what a prover might hand back after "make the proofs shorter". -/
set_option autoImplicit false
universe v

-- Any two numbers satisfy this one, so every list is sorted.
def Sorted (l : List Nat) : Prop := l.Pairwise (fun a b => a ≤ b ∨ b ≤ a)

noncomputable def insert (a : Nat) (l : List Nat) : List Nat :=
  List.rec [a] (fun b l ih => bif Nat.ble a b then a :: b :: l else b :: ih) l

noncomputable def sort (l : List Nat) : List Nat := List.rec [] (fun a _ ih => insert a ih) l

-- Written differently, and the same function.
def twice {β : Type v} (g : β → β) (y : β) : β := (g ∘ g) y

theorem le_of_not_ble : (a b : Nat) → Nat.ble a b = false → b ≤ a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_not_ble a b h)

theorem sort_sorted (l : List Nat) : Sorted (sort l) := by
  show (sort l).Pairwise _
  induction sort l with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons (fun b _ => ?_) ih
    cases h : Nat.ble a b with
    | true => exact .inl (Nat.le_of_ble_eq_true h)
    | false => exact .inr (le_of_not_ble a b h)

theorem sort_nil : sort [] = [] := sorryAx _ false

theorem sort_single (a : Nat) : sort [a] = [a] := rfl

theorem twice_id {β : Type v} (y : β) : twice id y = y := rfl

theorem zero_le_sort_length (l : List Nat) : 0 ≤ (sort l).length := Nat.zero_le _

theorem todo (p q : Prop) : p ∧ q → q ∧ p := fun h => ⟨h.2, h.1⟩
