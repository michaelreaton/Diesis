# Lean-TS — a Lean-class proof assistant in pure TypeScript

**Goal:** a language and proof assistant written entirely in TypeScript that has *the same
mathematical proving power as Lean 4*.

This document is the strategy and the phase plan. Two companion documents carry the detail:

- [`docs/kernel-spec.md`](docs/kernel-spec.md) — the trusted kernel: term representation, universes,
  definitional equality, inductive families, recursor generation, literal acceleration.
- [`docs/roadmap.md`](docs/roadmap.md) — milestones, deliverables, acceptance tests, effort estimates.

---

## 1. What "the same proving power" actually means

This phrase has three distinct readings, and conflating them is the single most common way projects
like this fail. Separate them up front and target them in order.

| Tier | Claim | Test that settles it | Realistic cost |
|---|---|---|---|
| **A. Logical parity** | Our system accepts exactly the theorems Lean's kernel accepts | Our kernel independently re-checks all of Mathlib from Lean's export format, and rejects a curated corpus of unsound terms | 3–6 months, 1–2 people |
| **B. Authoring parity** | A mathematician can *write* proofs in our language as productively as in Lean | Port a nontrivial Lean development (e.g. `Mathlib.Analysis.SpecialFunctions.Log.Basic`) using only our surface syntax and tactics | 2–4 years, small team |
| **C. Library parity** | The corpus of formalized mathematics available is comparable | Mathlib-scale library available and maintained | Decade-scale — **do not attempt from scratch** |

**Formally, Tier A is the real definition.** Lean's logic is the Calculus of Inductive Constructions
with a non-cumulative universe hierarchy, impredicative `Prop`, definitional proof irrelevance,
quotient types, and three axioms (`propext`, `Quot.sound`, `Classical.choice`). Its consistency
strength sits around **ZFC + countably many inaccessible cardinals** (Carneiro, *The Type Theory of
Lean*). "Same proving power" = implement *that* theory, with no additional axioms and no gaps.

So: **the deliverable that decides the whole project is a kernel, not a language.** Everything above
the kernel is ergonomics. The plan is organized accordingly.

### The strategic lever

Tier C is unwinnable by reimplementation, but it does not have to be won by reimplementation.
Lean has a documented **export format** — a flat, textual serialization of fully-elaborated terms,
declarations, inductive families, recursors and quotients, produced by `lean4export` and consumed by
independent checkers (`trepplein`, `nanoda`, `lean4checker`). If our kernel checks that format, then
every theorem in Mathlib is a theorem of our system, verified by our own trusted code, on day one of
Phase 1.

That single decision converts an unwinnable library race into:

1. an **immediate, brutal, real-world correctness test** for our kernel (~1.5M lines of mathematics,
   millions of declarations — bugs will not survive it), and
2. a **permanent import path**, so our surface language can `import` Mathlib results even before we
   have our own library.

Every serious independent Lean checker has been built this way. We do the same, in TypeScript.

---

## 2. Architecture

Layered, with a hard trust boundary after layer 1. Nothing above the line can make the system accept
a false theorem.

```
┌──────────────────────────────────────────────────────────────────┐
│  7. Tooling      LSP server, incremental driver, package manager, │
│                  doc-gen, web playground (TS = free browser story) │
├──────────────────────────────────────────────────────────────────┤
│  6. Library      Init / Std / Algebra hierarchy, or Mathlib via    │
│                  the import path                                   │
├──────────────────────────────────────────────────────────────────┤
│  5. Tactics      goal state, tactic monad, simp, rw, induction,    │
│                  decide, omega, ring, linarith                     │
├──────────────────────────────────────────────────────────────────┤
│  4. Metaprogram  syntax categories, macros, custom elaborators,    │
│                  quotation/antiquotation, notation                  │
├──────────────────────────────────────────────────────────────────┤
│  3. Elaborator   implicits, unification, typeclasses, coercions,   │
│                  pattern-match compiler, structural/WF recursion   │
├──────────────────────────────────────────────────────────────────┤
│  2. Frontend     tokenizer, extensible Pratt parser, module system │
╞══════════════════════════════════════════════════════════════════╡
│  1. KERNEL  ◄── TRUST BOUNDARY. ~4k LOC. Zero dependencies.        │
│             Expr, Level, defeq, inductives, recursors, env         │
├──────────────────────────────────────────────────────────────────┤
│  0. Import      Lean export-format reader → kernel declarations    │
└──────────────────────────────────────────────────────────────────┘
```

**Kernel invariants, enforced by construction:**

- No dependency on any npm package. No `any`. No reflection. No `eval`.
- The kernel's only public surface is `addDeclaration(env, decl): Env | TypeError`. Everything else
  in the system produces candidate declarations and hands them over; the kernel re-checks from
  scratch and is free to reject.
- No trusted "fast path" that bypasses type checking. Literal acceleration (§ kernel-spec) is a
  *reduction* optimization, and must be proved equivalent to the unfolded definition.
- Kernel code is reviewed as if it were cryptography, because it occupies the same position.

---

## 3. Phase plan

### Phase 0 — Decisions and spikes (2–3 weeks)

Purpose: retire the two risks that could invalidate the whole approach before committing to it.

- **Spike 1: term representation performance.** Build `Expr`/`Level` with the packed-flags design in
  `docs/kernel-spec.md`, plus `whnf` and `isDefEq`. Benchmark against a synthetic workload of deep
  instantiation and delta-unfolding. Target: within 10× of Lean's C++ kernel. If we land worse than
  ~30×, checking Mathlib becomes a multi-hour job and the developer loop suffers; revisit the data
  layout (flat typed-array term store) before proceeding.
- **Spike 2: recursion depth.** JS engines do not do tail-call elimination outside Safari, and CIC
  terms nest deeply. Confirm the explicit-stack (defunctionalized) `whnf`/`instantiate` design holds
  up on real Mathlib terms without blowing the stack.
- Decide: Node-only, or Node + browser (recommended: both — a proof assistant that runs in a browser
  tab with no install is a real differentiator TypeScript hands us for free).
- Decide: surface syntax faithful to Lean 4 (recommended) vs. novel. Faithful syntax means Lean
  material and Lean muscle memory transfer, and it keeps a mechanical Lean→Lean-TS translation open
  as a Tier-C strategy.

**Exit criteria:** benchmark numbers recorded; the two spikes are the seed of the real kernel, not
throwaway code.

### Phase 1 — Kernel + import path (3–6 months) ◄ *the phase that matters*

Build layer 1 and layer 0. Detail in [`docs/kernel-spec.md`](docs/kernel-spec.md).

- `Level`: `zero | succ | max | imax | param | mvar`, with normalization and the decidable
  `≤` / `=` algorithms (the `imax` case analysis is subtle and is where checkers get it wrong).
- `Expr`: `bvar | fvar | mvar | sort | const | app | lam | forallE | letE | lit | proj`, de Bruijn
  indices, hash-consed, cached flags.
- Reduction: β, η, δ (with reducibility control), ζ, ι (recursor + quotient), proof irrelevance,
  structure eta, literal acceleration for `Nat`/`String`.
- `isDefEq`: lazy delta with the standard heuristics (unfold the more-recently-defined constant
  first; try structural congruence before unfolding).
- Inductive families: strict positivity check, universe constraint derivation, automatic recursor
  generation including large/subsingleton elimination, mutual and nested inductives (nested reduce
  to mutual via auxiliary types).
- `Quot` with its four constants and the `Quot.lift ∘ Quot.mk` iota rule.
- Export-format reader (layer 0), streaming so that Mathlib does not have to fit in one heap.
- **Negative test corpus** — a checker is only as good as what it *rejects*. Curate and keep green:
  `Type : Type`, non-strictly-positive inductives, large elimination from a non-subsingleton `Prop`,
  malformed universe levels, bad recursor motives, ill-scoped de Bruijn indices, `Quot.lift` with a
  non-respecting function.

**Exit criteria — this is the Tier A claim, and it is checkable, not a matter of opinion:**

1. Our kernel checks the entire exported Mathlib, from a cold start, with no errors and no skipped
   declarations, and prints the axioms each theorem depends on.
2. Every item in the negative corpus is rejected, with a comprehensible error.
3. Kernel is under ~4k LOC and has no dependencies.

At this point the project can honestly claim *the same proving power as Lean*. Everything after this
is about making it pleasant to use.

### Phase 2 — Frontend (2–3 months)

Tokenizer; **extensible Pratt parser** with syntax categories and precedence levels (the parser must
be data-driven from the start — Lean-class notation is not retrofittable onto a fixed grammar);
module/namespace system with `open`, `export`, aliases; a source-position-carrying syntax tree that
survives all the way to error messages.

### Phase 3 — Elaborator (6–12 months) ◄ *the phase with the most hidden work*

The elaborator is 5–10× the kernel in size and is where the real engineering lives.

- Metavariable contexts with delayed assignment; local contexts; `MetaM`-style monad stack.
- **Unification:** first-order plus higher-order *pattern* (Miller) unification, postponement of
  non-pattern constraints, occurs check, universe-level unification.
- **Implicit arguments:** `{}` strict/`⦃⦄` instance-implicit/`[]` typeclass, with the standard
  insertion rules and `@` for explicit mode.
- **Typeclass resolution:** tabled resolution with cycle detection, **discrimination-tree indexing**,
  instance priorities, out-params, diamond-safe structure inheritance. Getting this wrong makes an
  algebra hierarchy unusable; budget for it.
- **Coercions** and unification hints.
- **Pattern-match compiler:** dependent `match` → recursor applications, with index unification,
  `Eq.mpr`/`cast` insertion, injectivity/no-confusion lemma generation, and overlapping-pattern
  handling. This alone is a multi-month subsystem.
- **Recursion:** structural recursion via generated `brecOn`/`below`, well-founded recursion via
  `WellFounded.fix` with automatic decreasing-measure search, mutual recursion.
- Structure/`class` declarations: projections, anonymous constructor, `with`-update, parent
  projections as instances.

Every elaborator output is handed to the kernel. Elaborator bugs cause bad error messages and
rejected-but-true goals; they cannot cause unsoundness. Keep it that way.

### Phase 4 — Metaprogramming (2–4 months)

Syntax quotation/antiquotation, `macro_rules`, custom elaborators, attribute system, and — the part
that makes tactics tractable — the ability to write tactics *in the object language itself*. Lean's
self-hosting metaprogramming is the reason its tactic ecosystem grew; a TypeScript-only tactic API
would cap the ceiling permanently. Plan for both: TS-implemented core tactics, object-language
metaprogramming for everything else.

### Phase 5 — Tactics (4–8 months, ongoing)

Goal state as a metavariable + local-context structure; tactic monad with backtracking; then:

- Core: `intro`, `revert`, `exact`, `apply`, `refine`, `assumption`, `constructor`, `cases`,
  `induction`, `subst`, `generalize`, `have`/`suffices`/`show`, `calc`.
- `rw` — congruence-lemma-driven rewriting with motive computation (the hard part is finding a
  well-typed motive in dependent contexts).
- `simp` — conditional rewriting, discrimination-tree indexed simp sets, congruence lemmas,
  simp lemma attributes, `simp only`, arith normalization. This is the workhorse; it deserves the
  largest single tactic budget.
- Decision procedures: `decide` (needs the kernel's literal acceleration to be usable), `omega`
  (Presburger), `ring`/`field_simp` (reflective, proof by normalization), `linarith` (Fourier–
  Motzkin with rational certificates), `positivity`, `norm_num`.
- `aesop`-style extensible search.

**Prefer reflective tactics.** A tactic that normalizes both sides and applies a single verified
lemma produces a tiny proof term; a tactic that emits step-by-step rewrites produces terms that make
the kernel — a JS kernel especially — the bottleneck. In TypeScript this is not a style preference,
it is a performance requirement.

### Phase 6 — Library (ongoing, forever)

Two tracks, run in parallel:

- **Native `Init`/`Std`:** the bootstrap layer the elaborator and tactics themselves need — `Nat`,
  `Int`, `List`, `Array`, `Option`, `Prod`, `Sum`, `Eq`/`Heq`, `Decidable`, `Classical`, order and
  monad hierarchies. Must be native; must be small.
- **Mathlib via import.** Ship the export-format import path as a first-class feature so users get
  the mathematics immediately. Later, evaluate a mechanical Lean→Lean-TS source translator, which is
  plausible precisely *because* we chose faithful syntax in Phase 0.

### Phase 7 — Tooling and performance (ongoing)

LSP server with incremental elaboration; goal-view; `.olean`-equivalent binary module format with
memory-mapped/streamed loading; parallel checking via worker threads at module granularity (terms
are object graphs, so share by re-checking, not by `SharedArrayBuffer`); a browser playground;
doc generation; package manager.

---

## 4. Why TypeScript is a defensible choice, and where it will hurt

**Genuinely good:**

- The browser story is free. A full proof assistant in a tab, no toolchain, is something Lean cannot
  match without a large WASM effort. For teaching and for onboarding this is a real advantage.
- Structural typing and discriminated unions model `Expr`/`Level` cleanly, with exhaustiveness
  checking on every match.
- The kernel becomes trivially embeddable — CI, a web service, an editor extension, an agent tool.
- One language across kernel, elaborator, tactics, LSP, and UI.

**Where it will hurt, and the mitigation:**

| Problem | Mitigation |
|---|---|
| No TCO; deep terms overflow the stack | Explicit-stack `whnf`, `instantiate`, `isDefEq`; never recurse over term depth |
| GC pressure from millions of small `Expr` nodes | Hash-consing with cached hashes; interned names; consider a flat typed-array term arena if the spike demands it |
| `bigint` is slow for small values | Hybrid `Nat` literal: `number` below 2^53, `bigint` above |
| No true shared-memory parallelism for object graphs | Parallelize at module granularity across workers; share via the serialized format |
| No cheap C-level `GMP` | `Nat` acceleration must be hand-tuned; `decide`-heavy proofs are the stress case |
| Single-threaded event loop vs. long checks | Kernel must be interruptible/resumable at declaration boundaries |

Expect a 5–20× kernel slowdown vs. Lean's C++ kernel. That is survivable for checking (Mathlib in
minutes rather than seconds) and is exactly why Phase 0's benchmark is a gate, not a formality.

---

## 5. Rejected alternatives (recorded so they don't get re-proposed)

- **Encode the logic in TypeScript's own type system.** TS types are unsound by design (`any`,
  bivariance), non-terminating, and have no proof objects. Fun for blog posts; cannot express
  dependent types or produce checkable evidence. Dead end for real mathematics.
- **Shallow-embed proofs as TS functions/values.** No universe hierarchy, no `Prop`, no inductive
  eliminators, and soundness would rest on the entire TS compiler and runtime. The trusted base
  becomes millions of lines.
- **Compile to Lean and shell out.** Then the proving power is Lean's, not ours; there is no
  independent kernel and no browser story. Useful only as a temporary bootstrap.
- **Start with a different, smaller logic (HOL / Metamath-style).** Smaller kernel, but it is
  explicitly *not* the same proving power, and it forfeits the Mathlib import path.
- **Build the surface language before the kernel.** Guarantees an unsound or under-specified core
  that everything above it has to be retrofitted onto. The kernel is the product.

---

## 6. Immediate next actions

1. Scaffold the repo (`pnpm`, strict TS, `vitest`, zero runtime deps in `packages/kernel`).
2. Implement `Level` with normalization and `≤`; property-test it against a brute-force model over
   small parameter assignments. This is small, self-contained, and the classic source of latent bugs.
3. Implement `Expr` with hash-consing and packed flags; run Phase 0 Spike 1.
4. Write the export-format reader against a small exported Lean module and get *one* real theorem
   checked end-to-end by our own code.
5. Stand up the negative-test corpus before the kernel is finished, not after.

The first genuinely meaningful milestone is #4: the day our TypeScript kernel independently verifies
a real Lean theorem is the day the project becomes credible.
