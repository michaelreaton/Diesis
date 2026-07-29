# M2 status

Measured against Lean core (`Init.Core`, 3,269 declarations) exported by `lean4export` 3.1.0
from `leanprover/lean4:v4.33.0-rc1`.

```
Checked      2,987   definitions, theorems and opaques verified   (91.4%)
Assumed         19   axioms and quotients
Failed         263   of which 234 cascade from 27 roots
Inductives     193   checked
Recursors      188   of 193 generated identically to Lean's own
K flags        193   of 193 agree with Lean's
Cross-check  3,617   agreed with the naive kernel, 5 differed
Tests          104
```

Reproduce with:

```bash
dotnet run -c Release --project bench/LeanSharp.Bench -- --check-export <export.ndjson>
```

`LEANSHARP_CROSSCHECK=1` adds the naive-kernel pass, `LEANSHARP_TRACE=<name>` explains one
declaration's failure, `LEANSHARP_PROBE=<Nat.fn>` reduces `fn x (Nat.succ y)` in isolation.

---

## Done

Inductive declarations are checked — telescopes, constructor prefixes and conclusions, strict
positivity, universe bounds, subsingleton elimination. Recursors are generated and compared
against Lean's. Iota, projections, quotients, literal acceleration, structure eta, K-like
reduction and proof irrelevance all compute. A naive cross-check kernel re-verifies everything
the fast kernel admits.

---

## Open, with diagnoses

### 1. Nested inductives — `Lean.Syntax`

One family, `numNested: 2`: `Syntax.node` contains `Array Syntax`. Currently admitted as
axioms, which the axiom closure reports honestly.

**What it needs.** Nested occurrences compile to auxiliary mutual types: generate a copy of
`Array` specialized to `Syntax`, check the resulting mutual block, generate its recursors, and
transport the result back to the nested form. This is the hardest single piece of a CIC kernel
and it is a feature, not a fix. Mutual (non-nested) support is a prerequisite, and this export
contains no mutual-but-not-nested families, so mutual support alone would gain nothing
measurable — it has to be built for this.

**What it blocks.** Roughly ten of the twenty-seven root failures are `Lean.Syntax`,
`Lean.ParserDescr` and `Lean.Name` — `sizeOf_spec` theorems, `brecOn` auxiliaries, `ctorElim`.

### 2. The remaining arithmetic roots

`Nat.sub_le`, `Nat.succ_sub_succ_eq_sub`, `Nat.add_pos_right`, `noConfusion_of_Nat`,
`Nat.ble_self_eq_true._f`.

**What is established.** `brecOn` reduction works: probing `Nat.add x (Nat.succ y)` gives
`Nat.succ (Nat.add x y)` correctly. `Nat.sub x (Nat.succ y)` reduces 42 steps to
`Nat.rec 0 step (Nat.sub x y)`, which is `Nat.pred` unfolded and is also correct. Both kernels
independently reject the comparison, so it is not a lazy-delta or caching artefact.

**Where it stops.** For `Nat.sub_le` the two sides agree on head `Nat.rec` and differ at
argument 3 — the major premise. One side carries the brecOn expansion, the other the folded
`Nat.sub n m`. They are definitionally equal, so the question is why unfolding the folded side
does not converge on the expanded one.

**Next step.** Drill the comparison one level past argument 3 and compare the two majors
directly. The tooling for this exists; it has not been run to the bottom.

### 3. Recursor differences — closed as F-001, not fixable here

Four of the five are UNDER-SPECIFIED: Lean unfolds `outParam` in recursor parameter domains and
leaves `SyntaxNodeKinds` folded, but both carry identical reducibility hints and the
`@[reducible]` attribute is not in the export format. No rule expressible over the exported
data reproduces Lean's choice. Recorded in
[`conformance-protocol.md`](conformance-protocol.md#9-findings) with an upstream action.

The fifth, `Std.Symm.rec`, differs in a binder annotation nested inside a domain and has not
been characterized.

---

## What this status is not

91.4% is a coverage number for one module, not a claim about the kernel's correctness. The
soundness evidence is elsewhere and is deliberately separate: the unsoundness corpus is
rejected check by check, the naive kernel agrees on everything it can express, and every
generated recursor and K flag matches Lean's. A kernel that checked 100% of a library while
accepting `Type : Type` would be worthless, and the reverse is nearly true — the coverage
number is the least important figure on this page.
