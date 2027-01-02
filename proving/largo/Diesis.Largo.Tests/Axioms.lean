/-! What Diesis.Largo.Tests/axioms.ndjson was made from. Lean itself had the last three axioms up to 4.34, and their text is from there. -/
axiom Lean.trustCompiler : True
opaque Lean.reduceBool (b : Bool) : Bool := have := Lean.trustCompiler; b
opaque Lean.reduceNat (n : Nat) : Nat := have := Lean.trustCompiler; n
axiom Lean.ofReduceBool (a b : Bool) (h : Lean.reduceBool a = b) : a = b
axiom Lean.ofReduceNat (a b : Nat) (h : Lean.reduceNat a = b) : a = b
