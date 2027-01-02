/-! What Diesis.Largo.Tests/nested.ndjson was made from: a type inside of another one, which gives it a second recursor. -/
namespace Nested
structure Two (α : Type) where
  first : α
  second : α
inductive Plant where
  | seed
  | fork (branches : Two Plant)
theorem seed_is_seed : Plant.seed = Plant.seed := rfl
end Nested
