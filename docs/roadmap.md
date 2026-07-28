# Roadmap — milestones, acceptance tests, effort

Estimates assume **1–2 experienced engineers**, and assume familiarity with dependent type theory is
either present or acquired in M0. They are calendar estimates, not effort-hours, and the Phase 3
(elaborator) range is genuinely wide because pattern-match compilation and typeclass resolution are
open-ended.

A milestone is done when its acceptance test passes in CI, not when the code is written.

---

## M0 — Spikes and scaffold · 2–3 weeks

**Build:** repo scaffold (pnpm workspace, strict TS, `vitest`, `packages/kernel` with zero runtime
deps enforced by a lint rule); `Level` complete; `Expr` with hash-consing and packed flags;
prototype `whnf` + `isDefEq`; iterative `instantiate`.

**Acceptance:**
- `Level.leq` matches a brute-force semantic model on all parameter assignments up to 4 params × 0–4.
- A synthetic deep-term benchmark runs without stack overflow at nesting depth 100k.
- Recorded throughput number for β/δ reduction, to be compared against Lean later.

**Gate:** if the term-representation benchmark is worse than ~30× Lean's kernel, stop and redesign
the data layout (flat typed-array arena) before continuing. Do not carry this risk into M1.

---

## M1 — First real theorem checked · +4–6 weeks

**Build:** `addDeclaration` for `axiom`/`definition`/`theorem`; type inference; full `isDefEq` with
lazy delta; export-format reader for a hand-picked small module.

**Acceptance:** export a trivial Lean file (e.g. `theorem two_add_two : 2 + 2 = 4`), and have our
kernel verify it end to end and report its axiom dependencies.

**This is the project's credibility milestone.** Everything before it is plumbing; everything after
it is scale.

---

## M2 — Inductives and recursors · +6–10 weeks

**Build:** inductive declaration checking (positivity, universes), recursor generation, ι-reduction,
subsingleton elimination, `Quot`, projections, literal acceleration for `Nat`/`String`, mutual
inductives.

**Acceptance:**
- Lean core (`Init`) checks clean from export.
- The full negative corpus is rejected, each by the *specific* check intended.
- Every accelerated `Nat` operation differential-tested against unary on `0..500` exhaustively.

---

## M3 — Tier A: all of Mathlib · +6–12 weeks

**Build:** nested inductives; streaming reader; persistent environment; axiom tracking; performance
work (whnf/defeq caching, delta heuristics, memory profile).

**Acceptance:**
- Exported Mathlib checks with zero errors and zero skipped declarations, from a cold start.
- The run reports every theorem's axiom set, and flags any `sorryAx`.
- Wall-clock and peak RSS recorded and tracked as regression metrics.

> **At M3 the headline claim is true and independently verifiable: this TypeScript system has the
> same mathematical proving power as Lean.** It is a checker, not yet an authoring environment. Say
> it exactly that way — the distinction is the difference between a credible project and an
> overclaim.

---

## M4 — Surface language, non-tactic · +8–12 weeks

**Build:** tokenizer; extensible Pratt parser with syntax categories; module/namespace system;
a minimal elaborator: implicit insertion, first-order + pattern unification, `def`/`theorem`/
`axiom`/`inductive`/`structure`, `fun`/`let`/application, universe polymorphism inference.

**Acceptance:** write `Nat`, `List`, `Eq`, `And`/`Or`/`Iff` and ~50 basic lemmas in *our* syntax,
with proof terms written by hand, all accepted by our kernel.

---

## M5 — Typeclasses, matching, recursion · +12–24 weeks

The elaborator's hard half.

**Build:** typeclass resolution (tabled, discrimination-tree indexed, priorities, out-params);
structures and inheritance; coercions; dependent pattern-match compiler (index unification, `Eq.mpr`
insertion, no-confusion/injectivity generation); structural recursion via `brecOn`; well-founded
recursion with automatic measure search; mutual definitions.

**Acceptance:**
- A `Monoid`/`Group`/`Ring` hierarchy with diamond inheritance elaborates and resolves instances
  without ambiguity or exponential blowup.
- `match` on `Vector n` with index unification compiles to recursors.
- A non-structurally-recursive function (e.g. `gcd`, `mergeSort`) elaborates via well-founded
  recursion with the measure found automatically.

---

## M6 — Tactics · +16–32 weeks, then ongoing

**Build:** goal state and tactic monad; core structural tactics; `rw` with motive computation;
`simp` with indexed simp sets and congruence lemmas; `decide`; `omega`; reflective `ring`;
`linarith`; `norm_num`.

**Acceptance:** re-prove the M4 lemma set using tactics only, and prove a benchmark set drawn from
early Mathlib (basic algebra, order, arithmetic) at comparable proof length to the Lean original.

---

## M7 — Metaprogramming · +8–16 weeks

**Build:** syntax quotation/antiquotation; `macro_rules`; custom elaborators; attributes; the
ability to define tactics in the object language.

**Acceptance:** `calc`, `simp` extensions, and at least one nontrivial tactic implemented *in the
object language* rather than in TypeScript.

---

## M8 — Tooling · parallel with M6–M7, ongoing

**Build:** LSP (diagnostics, goal view, hover, go-to-definition, completion); incremental elaboration
at declaration granularity; binary module format with streamed load; worker-thread parallel checking
at module granularity; browser playground; doc generation; package manager.

**Acceptance:** a browser playground that loads the kernel plus a prelude and checks a theorem, with
no install step. This is the demo that shows why TypeScript was the right host.

---

## M9 — Library strategy · ongoing

Native `Init`/`Std` for the bootstrap layer. Mathlib consumed through the M3 import path as a
first-class feature. Evaluate a mechanical Lean→Lean-TS source translator once M5 is stable — its
feasibility is exactly why Phase 0 recommends faithful Lean 4 syntax.

---

## Cumulative timeline

| Milestone | Cumulative (1–2 engineers) |
|---|---|
| M0–M1 | ~2 months |
| M2 | ~4 months |
| **M3 — Tier A claim true** | **~7–10 months** |
| M4–M5 | ~1.5–2.5 years |
| M6–M7 | ~2.5–4 years |
| M8–M9 | ongoing |

---

## Risk register

| Risk | Impact | Mitigation |
|---|---|---|
| Kernel too slow in JS | Mathlib check takes hours; dev loop unusable | M0 benchmark gate; flat-arena fallback; reflective tactics to keep proof terms small |
| Stack overflow on deep terms | Hard failures on real Mathlib input | Iterative `whnf`/`instantiate`/`isDefEq` from line one — never retrofit |
| Positivity or subsingleton-elimination check subtly wrong | **Unsoundness — project-ending** | Negative corpus written *before* the check; second naive checker in CI; external review of that specific code |
| Literal acceleration diverges from definitions | Unsoundness | Exhaustive differential tests against unary semantics |
| Nested inductives underestimated | M3 slips | Own workstream; validate directly against Mathlib's real nested types |
| Export format drifts across Lean releases | Import path breaks | Pin a Lean version; re-verify the grammar against `lean4export` each bump; CI against the pinned export |
| Pattern-match compiler underestimated | M5 slips badly | Treat as its own subproject with its own milestones |
| Scope drift toward "our own Mathlib" | Never ships | Tier C is explicitly out of scope; the import path is the answer |
| Overclaiming "same as Lean" before M3 | Credibility | Only the M3 acceptance test licenses the claim, and it is checkable by anyone |

---

## Definition of done for the headline goal

> A TypeScript program, with no non-TypeScript dependencies, that (a) independently verifies every
> theorem in Mathlib, (b) rejects every item in the unsoundness corpus, (c) reports the axiom
> dependencies of any theorem, and (d) lets a user state and prove new theorems in its own surface
> language with tactics.

(a)–(c) land at **M3**. (d) lands at **M6**. Only (a)–(d) together constitute "a Lean-like language
with the same math proving powers, in pure TypeScript."
