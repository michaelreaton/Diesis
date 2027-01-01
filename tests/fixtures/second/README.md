# Files about single rules, with Lean's own answers

`rules.br` holds 2,215 small export files, one after the other. Before each stands a line
`== refused/4.37.1/ctor-positive.bad` with the answer of Lean's `leanchecker --from-export`, the version of
Lean that gave it and wrote the file, and a name. For each rule there is a file that breaks it (`bad`) and one that
just keeps it (`good`), and Lean does not refuse every `bad` one: 4.36 and 4.37 ignore some of what a file states.

Those called `found` were accepted by Diesis 1.7.2. All of them were made by a program and not by hand, without
knowledge of the second kernel. The 159 whose name begins with `371` were made from valid files by random changes. On each of
them some version of Diesis since 1.3.0 differs from Lean. In the 952 whose name begins with `text` or `data` one member of
one line is changed, left out or there twice, or the text of the file is damaged. They are one in 25 of a set of 25,520, and those are
left out on which the second kernel is stricter than Lean on purpose (see [second.md](../../../docs/second.md)). [`SecondKernelTests`](../../Diesis.Tests/SecondKernelTests.cs) reads them.

`arithmetic.br` holds the exports of Lean 4.33.1, 4.34.1, 4.36.0, 4.37.1 and 4.38.0-rc1 of `Nat.gcd`, `Nat.div`, `Nat.mod`, `Nat.land`, `Nat.lor`
and `Nat.xor`, and for 4.38 also of `ByteArray.size`, `ByteArray.getAsNat!` and `ByteArray.IsValidUTF8`, one after the other.
The definitions of 4.34.0 are those of 4.34.1, those of 4.35.0 are those of 4.36.0, and those of 4.37.0 are those of 4.37.1.

`walk.br` holds the exports of the last three versions of four theorems, one after the other: `sum100`, `sum2000`, `product100` and
`product2000`. Each takes apart a sum or a product of a variable `x` and the number, as in
`(Nat.rec true (fun _ _ => false) (Nat.add x 2000) : Bool) = false`, with the proof `rfl`. Lean's `leanchecker` accepts all of them. Lean 4.36.0
unfolds `Nat.add._f` 2,001 times for `sum2000` and `Nat.mul._f` 2,001 times for `product2000`, by its own count.
