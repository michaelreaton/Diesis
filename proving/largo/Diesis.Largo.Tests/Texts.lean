/-! What Diesis.Largo.Tests/texts.ndjson was made from. The tests write other numbers into it.
The bytes of the text have the lengths 1, 2, 3 and 4 for one character. -/
theorem bytes : "aé€😀".toByteArray.data = ⟨[.ofNat 97, .ofNat 195, .ofNat 169, .ofNat 226, .ofNat 130, .ofNat 172, .ofNat 240, .ofNat 159, .ofNat 152, .ofNat 128]⟩ := rfl
theorem empty : "".toByteArray.data = ⟨[]⟩ := rfl
theorem made (valid) : "é" = String.ofByteArray ⟨⟨[.ofNat 195, .ofNat 169]⟩⟩ valid := rfl
theorem taken : @String.rec (fun _ => Array UInt8) (fun bytes _ => bytes.data) "$" = ⟨[.ofNat 36]⟩ := rfl
