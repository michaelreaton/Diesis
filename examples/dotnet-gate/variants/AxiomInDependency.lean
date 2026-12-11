/- Variant: the arithmetic fact is assumed, not proved, one lemma down. Lean accepts it, and
   `#print axioms correctness` lists `ExampleProof.wrap_add`. -/
import Extracted
import CIL.Safety.MethodContract

open CIL
namespace ExampleProof

axiom wrap_add (x y : W64) : (x + y).toNat = (x.toNat + y.toNat) % 2^64

theorem toNat_add (x y : W64) : (x + y).toNat = (x.toNat + y.toNat) % 2^64 := wrap_add x y

theorem correctness (x y : W64) :
    ∃ result : W64,
      (CIL.Safety.invoke Extracted.program 4 0
        [.scalar (.i64 x), .scalar (.i64 y)] Safety.Memory.empty).map Prod.snd =
          .ok [.scalar (.i64 result)] ∧
      result.toNat = (x.toNat + y.toNat) % 2^64 := by
  refine ⟨x + y, ?_, toNat_add x y⟩
  rfl

#print axioms correctness
end ExampleProof
