/-! Small declarations for the gate's unit tests (Lean 4.36, core only). -/
set_option autoImplicit false
universe u v

theorem t_none : True := True.intro

theorem t_propext (p : Prop) (h : p ↔ True) : p = True := propext h

noncomputable def pick (h : Nonempty Nat) : Nat := Classical.choice h

theorem t_choice (h : Nonempty Nat) : pick h = pick h := rfl

theorem t_quot {α : Sort u} (r : α → α → Prop) (a b : α) (h : r a b) : Quot.mk r a = Quot.mk r b := Quot.sound h

inductive Wrap : Type where
  | mk (n : Nat) (e : n = pick ⟨0⟩) : Wrap

theorem t_wrap : Wrap = Wrap := rfl

axiom myAx : (0 : Nat) = 0

theorem t_myax : (0 : Nat) = 0 := myAx

def greeting : String := "hi"

theorem t_lit : greeting.length = 2 := by decide

#print axioms t_none
#print axioms t_propext
#print axioms t_choice
#print axioms t_quot
#print axioms t_wrap
#print axioms t_myax
#print axioms t_lit
#print axioms Wrap
#print axioms Wrap.mk
#print axioms Wrap.rec
#print axioms pick
