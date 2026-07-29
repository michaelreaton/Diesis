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

**Minimal reproduction.** Reduced out of the library entirely, with two opaque variables:

```
LEANSHARP_PROBE=Nat.sub LEANSHARP_PROBE_RHS=Nat.pred

  Nat.sub x (Nat.succ y)     reduces in 42 steps
  Nat.pred (Nat.sub x y)     reduces in 12 steps
  Nat.sub x (succ y) == Nat.pred (Nat.sub x y)  :  False
  reducts identical: False
```

Both reduce to `Nat.rec (fun _ => Nat) (fun _ => 0) step M` — the same eliminator, the same
motive, the same minor premises. They differ only in the major premise `M`: the left carries
the brecOn expansion of `Nat.sub x y`, the right carries the folded `Nat.sub x y`.

Those are one delta step apart, and comparing them is a plain congruence: the heads agree, so
`IsDefEq` should compare the majors, unfold the folded one and converge. It does not.

Two facts constrain the cause. A term *is* definitionally equal to its own reduct — checked
directly for both sides, and it holds — so the comparison is not broken in general. And
`Nat.add x (Nat.succ y)` reduces correctly to `Nat.succ (Nat.add x y)`, so the brecOn encoding
itself computes. Whatever is wrong is specific to comparing a folded recursive call against
its own expansion.

**The crux, measured.** Drilling the two reducts and comparing the majors directly:

```
  Nat.sub x y  whnf changes it   : True
  Nat.sub x y  ==  its own whnf  : True      <- the invariant holds
  majors defeq                   : False
  whnf(rhs major) == lhs major   : False
```

So `Nat.sub x y` is definitionally equal to its own weak head normal form, and the right-hand
major reduces to something that is *not* the left-hand major. The left major is not an
unfolding of `Nat.sub x y` at all — it is the induction hypothesis, which `TryIota`
**constructs** when it fires: for a recursive field the hypothesis is built as the recursor
re-applied to the prefix arguments and that field.

That is the place to look. The two terms are both below-towers over the same variable and
should coincide, so either the hypothesis is assembled with a different argument prefix than
the encoding expects, or the tower it is compared against carries a different motive. Both are
checkable by printing the two side by side, which the probe is one accessor away from doing.

Everything else has been eliminated: the encoding computes (`Nat.add` reduces correctly), the
comparison is sound in general (self-defeq holds on both sides), it is not lazy-delta ordering
(a full-normalization fallback was worth one declaration), and it is not cache poisoning
(caching only positives was worth none and cost a sixth of throughput).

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
