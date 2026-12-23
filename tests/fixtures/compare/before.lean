/-! The older side of the comparison tests: a small sorting library and its theorems. -/
set_option autoImplicit false
universe u

def Sorted (l : List Nat) : Prop := l.Pairwise (fun a b => a ≤ b)

noncomputable def insert (a : Nat) (l : List Nat) : List Nat :=
  List.rec [a] (fun b l ih => bif Nat.ble a b then a :: b :: l else b :: ih) l

noncomputable def sort (l : List Nat) : List Nat := List.rec [] (fun a _ ih => insert a ih) l

def twice {α : Type u} (f : α → α) (x : α) : α := f (f x)

theorem le_of_not_ble : (a b : Nat) → Nat.ble a b = false → b ≤ a
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (le_of_not_ble a b h)

theorem sort_sorted (l : List Nat) : Sorted (sort l) := by
  have insert_mem (a x : Nat) (l : List Nat) : x ∈ insert a l → x = a ∨ x ∈ l := by
    induction l with
    | nil => intro h; cases h with | head => exact .inl rfl | tail _ h => cases h
    | cons b l ih =>
      show x ∈ (bif Nat.ble a b then a :: b :: l else b :: insert a l) → _
      cases Nat.ble a b with
      | true => intro h; cases h with | head => exact .inl rfl | tail _ h => exact .inr h
      | false =>
        intro h
        cases h with
        | head => exact .inr (.head _)
        | tail _ h => cases ih h with | inl e => exact .inl e | inr m => exact .inr (.tail _ m)
  have insert_sorted (a : Nat) (l : List Nat) (h : Sorted l) : Sorted (insert a l) := by
    induction l with
    | nil => exact .cons (fun _ h => nomatch h) .nil
    | cons b l ih =>
      cases h with
      | cons first rest =>
        show Sorted (bif Nat.ble a b then a :: b :: l else b :: insert a l)
        cases e : Nat.ble a b with
        | true =>
          have ab := Nat.le_of_ble_eq_true e
          refine .cons (fun x m => ?_) (.cons first rest)
          cases m with
          | head => exact ab
          | tail _ m => exact Nat.le_trans ab (first x m)
        | false =>
          have ba := le_of_not_ble a b e
          refine .cons (fun x m => ?_) (ih rest)
          cases insert_mem a x l m with
          | inl e => exact e ▸ ba
          | inr m => exact first x m
  induction l with
  | nil => exact .nil
  | cons a l ih => exact insert_sorted a (sort l) ih

theorem sort_nil : sort [] = [] := rfl

theorem sort_singleton (a : Nat) : sort [a] = [a] := rfl

theorem twice_id {α : Type u} (x : α) : twice id x = x := rfl

theorem zero_le_sort_length (l : List Nat) : 0 ≤ (sort l).length := Nat.zero_le _

theorem todo (p q : Prop) : p ∧ q → q ∧ p := sorryAx _ false
