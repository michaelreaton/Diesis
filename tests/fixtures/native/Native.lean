/-! Theorems that Lean 4.33.1 to 4.34.1 accepts because it runs the compiled code of `isSo` and `seven`. -/

def isSo : Bool := Nat.beq (3 + 4) 7
def seven : Nat := 3 + 4

theorem bool_by_code : Lean.reduceBool isSo = true := rfl
theorem nat_by_code : Lean.reduceNat seven = 7 := rfl
theorem bool_by_axiom (h : Lean.reduceBool isSo = true) : isSo = true := Lean.ofReduceBool isSo true h
theorem nat_by_axiom (h : Lean.reduceNat seven = 7) : seven = 7 := Lean.ofReduceNat seven 7 h
