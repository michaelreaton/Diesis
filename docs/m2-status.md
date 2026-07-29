# M2 status

Measured against Lean core (`Init.Core`, 3,268 declarations) exported by `lean4export` 3.1.0
from `leanprover/lean4:v4.33.0-rc1`.

```
Checked      3,249   definitions, theorems and opaques verified
Assumed         19   genuine axioms and quotients
Failed           0
Inductives     194   checked
Recursors      189   of 193 generated identically to Lean's own
K flags        193   of 193 agree with Lean's
Cross-check  3,871   agreed with the naive kernel, 0 differed, 16 exhausted
Tests          105
```

Reproduce with:

```bash
dotnet run -c Release --project bench/LeanSharp.Bench -- --check-export <export.ndjson>
```

`LEANSHARP_CROSSCHECK=1` adds the naive-kernel pass, `LEANSHARP_TRACE=<name>` explains one
declaration's failure, `LEANSHARP_PROBE=<Nat.fn>` reduces `fn x (Nat.succ y)` in isolation and
`LEANSHARP_PROBE_RHS=<Nat.g>` compares it against `g (fn x y)`.

---

## What is checked, and what is not

**Checked.** Inductive declarations — telescopes, constructor parameter prefixes and
conclusions, strict positivity, universe bounds, subsingleton elimination. Recursor
generation, compared against Lean's own on every non-nested family. Definitional equality with
beta, zeta, delta, iota, projections, quotients, literal acceleration, structure eta, K-like
reduction and proof irrelevance. Every declaration's axiom closure.

**Trusted, and reported as such.** One nested family, `Lean.Syntax`, whose `Syntax.node`
contains `Array Syntax`. Its types, constructors and recursors are all verified to be
well-formed types and its constructors must conclude in the family, but its recursors are
taken from the export rather than generated, and **nested positivity is not verified**.

Every constant admitted this way is marked trusted and appears in the axiom closure of
anything that uses it. A proof depending on `Lean.Syntax` says so. That property is the reason
the number above is worth anything: admitting the family silently as an ordinary inductive
would produce the same count while making every closure claim more than has been established.

---

## Remaining work

### Nested inductives, properly

Generating the eliminator for a nested family means compiling the nesting to auxiliary mutual
types — a copy of `Array` specialized to `Syntax` — checking that block, generating its
recursors and transporting the result back. Doing so would move `Lean.Syntax` from trusted to
checked and remove it from every axiom closure. Nested positivity is part of the same work.

### F-001 — four recursor differences that cannot be reproduced

Lean unfolds `outParam` in recursor parameter domains and leaves `SyntaxNodeKinds` folded, but
both carry identical reducibility hints and the `@[reducible]` attribute is not in the export
format. No rule expressible over the exported data reproduces Lean's choice. Recorded in
[`conformance-protocol.md`](conformance-protocol.md#9-findings) with an upstream action.

The fifth difference, `Std.Symm.rec`, is a binder annotation nested inside a domain and is
uncharacterized.

### The naive kernel — no disagreements remain

Sixteen declarations are reported as **exhausted** rather than rejected. They need arithmetic
on numerals past the naive kernel's unary limit, and a kernel that cannot expand `2^64` has
not decided that two terms differ — it has run out of room to decide anything.

Conflating the two would manufacture disagreements, which is the failure this project's
[conformance protocol](conformance-protocol.md#1-the-four-valued-answer) names first and the
reason its answers are four-valued rather than two. It also matters beyond bookkeeping: a
cross-check whose disagreement count includes cases the second kernel cannot express is
useless as a signal, because the number never reaches zero and nobody looks at it again.

---

## What this status is not

Zero failures is a coverage result for one module. It is not a claim that the kernel is sound.

That evidence is deliberately separate, and none of it is a percentage: the unsoundness corpus
is rejected check by check with the specific check named, a second kernel written without any
of the optimizations agrees on everything it can express, every generated recursor and every K
flag matches Lean's, and `Level.Leq` is checked against a brute-force semantic model over
every assignment in range.

A kernel that checked an entire library while accepting `Type : Type` would be worthless.
