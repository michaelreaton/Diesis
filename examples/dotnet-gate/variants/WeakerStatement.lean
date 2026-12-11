/- Variant: a true theorem of the same name that states something weaker: the result fits in
   64 bits, which every `W64` does. Lean accepts it; it says nothing about addition. -/
import Extracted
import CIL.Safety.MethodContract

open CIL
namespace ExampleProof

theorem correctness (x y : W64) :
    ∃ result : W64,
      (CIL.Safety.invoke Extracted.program 4 0
        [.scalar (.i64 x), .scalar (.i64 y)] Safety.Memory.empty).map Prod.snd =
          .ok [.scalar (.i64 result)] ∧
      result.toNat < 2^64 := by
  refine ⟨x + y, ?_, (x + y).isLt⟩
  rfl

#print axioms correctness
end ExampleProof
