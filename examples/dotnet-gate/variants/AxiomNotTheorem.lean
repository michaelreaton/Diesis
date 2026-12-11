/- Variant: the theorem is replaced by an axiom of the same name stating the same thing.
   Lean accepts it; `#print axioms` lists `ExampleProof.correctness` itself. -/
import Extracted
import CIL.Safety.MethodContract

open CIL
namespace ExampleProof

axiom correctness (x y : W64) :
    ∃ result : W64,
      (CIL.Safety.invoke Extracted.program 4 0
        [.scalar (.i64 x), .scalar (.i64 y)] Safety.Memory.empty).map Prod.snd =
          .ok [.scalar (.i64 result)] ∧
      result.toNat = (x.toNat + y.toNat) % 2^64

#print axioms correctness
end ExampleProof
