structure EmptyBox (α : Type) where
axiom f : (α : Type) → EmptyBox α
theorem partialEta : f = @EmptyBox.mk := rfl
