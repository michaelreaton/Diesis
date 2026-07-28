# LeanSharp — a C# kernel for Lean, and the first conformance map of the Lean kernel ecosystem

> **Thesis.** Typechecking in Lean is undecidable. Every real kernel is therefore a *sound
> underapproximation* of the declarative judgment — and each one underapproximates differently.
> Several independent kernels now exist. **Nobody has mapped how they differ, or measured by how
> much.**
>
> We build a fast C# kernel on a runtime no existing checker uses, and in the process produce the
> conformance map, the protocol that keeps it current, and the corpus that makes it reproducible.
>
> The kernel is the vehicle. The map and the corpus are the contribution.

Companion documents:
- [`docs/conformance-protocol.md`](docs/conformance-protocol.md) — KCP wire protocol, conformance
  ladder, disagreement taxonomy, triage and disclosure.
- [`docs/csharp-kernel-design.md`](docs/csharp-kernel-design.md) — arena representation, GC strategy,
  parallel checking, TCB accounting, verification tooling, performance protocol.
- [`docs/kernel-spec.md`](docs/kernel-spec.md) — language-independent theory: universes, defeq,
  inductives, quotients, export format.

---

## 1. Why this is worth doing

### The gap is documented, not hypothetical

In the Lean 3 era `leanchecker` and `trepplein` were found to disagree on real inputs, in three
distinct ways:

| Class | What happened | What it really is |
|---|---|---|
| Universe normalization | trepplein does **complete** `imax` case-splitting; Lean's normalization is deliberately **incomplete** → different defeq verdicts | A *known theoretical* divergence. Not a bug in either. |
| Binder names | An inductive with anonymous binder names: accepted by trepplein, rejected by leanchecker | A pretty-printing detail leaking into acceptance |
| Parser strictness | leanchecker skipped validating unused lines, accepting malformed input trepplein rejected | The *format* is an untested surface, independent of the logic |

Carneiro, on those same threads: the checkers *"are not actually that well tested against things
other than `mathlib.txt`."* Checking Mathlib tests the composite verdict. It does not test the
primitives — `IsDefEq`, `Whnf`, recursor generation — at the millions of call sites where a fast path
meant the slow path never ran.

### Why .NET specifically

The existing kernels occupy four runtimes: **C++** (Lean's own), **Lean** (Lean4Lean), **JVM**
(trepplein), **Rust** (nanoda). `lean4checker` is not on this list — it re-runs Lean's own kernel, so
it is a tamper check rather than an independent implementation.

**.NET is absent.** That matters more than it sounds, because implementation diversity is where the
assurance actually comes from:

- A different **runtime** — different GC, different JIT, different memory model.
- Different **numeric semantics** — `checked`/`unchecked` arithmetic, `BigInteger` from the BCL
  rather than a third-party bignum, different overflow behavior at the boundaries.
- A different **compiler** turning the same algorithm into machine code.
- A different **author community** reading the same under-specified format.

A fifth C++-like implementation adds a maintained checker. A first .NET implementation adds a new
*class* of latent bug to the conformance map — which is the point of the exercise.

There is direct precedent for a managed-runtime kernel being taken seriously: trepplein runs on the
JVM and nobody discounts it for that.

### Three constituencies who want the output

1. **Lean's own maintainers.** Every kernel PR raises the question *"does this change what is
   accepted?"* Today that is answered by rebuilding Mathlib. A query-level conformance suite answers
   it precisely, from outside the project. Lean4Lean states this goal explicitly — *"help justify any
   future changes to the kernel"* — and an external, differently-implemented harness complements it.
2. **Anyone verifying machine-generated proofs.** Lean proofs are now produced at volume by models.
   The practical failure modes are `sorryAx`, a smuggled axiom, and a proof that typechecks only
   against a doctored environment. A fast independent checker reporting the full axiom closure of a
   theorem is directly useful — and .NET makes it trivially embeddable in the CI and service stacks
   where that checking would actually run.
3. **Future kernel authors.** A published, versioned corpus turns "write a Lean checker" from a
   multi-year exercise in re-deriving folklore into something with a test suite on day one.

### The reframe that makes it tractable

**Conformance is not equality.** If two sound kernels disagree, that does not mean one is broken.
Model each kernel as a sound underapproximation `K ⊆ Typing`, and conformance as a *characterized
relation*:

```
        Typing          (declarative, undecidable)
          ▲
          │  each kernel accepts a subset
    ┌─────┴─────┬──────────────┬───────────┬──────────┐
  C++ ref    Lean4Lean     trepplein    nanoda    LeanSharp
```

Every observed difference lands in exactly one of **BUG**, **KNOWN-INCOMPLETE**,
**UNDER-SPECIFIED**, **HARNESS**. An unclassified difference is the only failure state.

---

## 2. What this project is *not* evidence of

Stated early and plainly, because differential testing invites exactly this overclaim.

**Agreement between kernels is not soundness.** Every kernel could share a misconception and agree
perfectly. Differential testing is a *bug-finding* technique with excellent yield; it is not a
soundness argument. Soundness comes from four other places, and the plan funds all four:

- the negative corpus (does it reject what must be rejected),
- mutation testing (is the corpus strong enough to notice if a check were removed),
- mechanized verification of self-contained fragments — in C#, via **Dafny** (§ design doc §8),
- conformance to a *formalized* spec, which is Lean4Lean's contribution and which we consume rather
  than duplicate.

**And our two kernels are correlated.** `LeanSharp` and `LeanSharp.Ref` are written by the same people
from the same reading of the same documents. `Ref` catches *optimization* bugs — caching, lazy delta,
literal acceleration — which is exactly what it is for, and it catches them extremely well. It cannot
catch a shared misunderstanding of the type theory. Only genuinely independent implementations can,
which is the whole justification for the adapter work.

---

## 3. What we build

### 3.1 The kernel (`LeanSharp.Core`)

A CIC kernel in C#: no `unsafe` in the trusted core, no third-party dependencies, NativeAOT-publishable.
Detail in [`docs/csharp-kernel-design.md`](docs/csharp-kernel-design.md). Four decisions carry it:

- **Chunked struct arena with `uint` indices.** `ExprId` is a 4-byte value type, physical equality is
  an integer compare, memo tables are dense arrays, and the in-memory form *is already* the export
  format's index-table shape, so loading is near-memcpy. A `Node[]` of pointer-free structs is
  invisible to the GC — the 2 GB arena costs nothing in tracing.
- **No object references inside a node, ever.** Names and literals live in side tables addressed by
  index. This is what keeps the arena GC-invisible, and it is the single discipline that decides
  whether this design works on .NET or not.
- **Binder names excluded from the hash-cons key.** Names are hints. Including them destroys sharing
  and is precisely the leak behind the historical binder-name divergence — excluding them puts us on
  the right side of it by construction rather than by vigilance.
- **Two-pass parallel checking.** Sequential type pass, then an embarrassingly parallel value pass.
  Wall-clock gains over the single-threaded C++ kernel come from here.

### 3.2 `LeanSharp.Ref` — the naive reference kernel

Deliberately slow and obviously correct: no caching, no lazy delta, no literal acceleration, no
parallelism. Roughly a tenth the length and a tenth the speed. Built **at M2, not late**, because it
is the highest bug-yield-per-hour artifact in the project and every week it doesn't exist is a week of
optimization bugs accruing undetected.

### 3.3 Emulation modes — grown, not designed up front

Divergent behaviors sit behind an `IStrategy` interface, selected at startup and dispatched through a
generic type parameter so the JIT devirtualizes it and it costs nothing in the reduction loop:

```
--emulate=lean-cpp     # incomplete imax normalization, Lean's delta heuristics
--emulate=trepplein    # complete imax case-splitting, strict format validation
--emulate=maximal      # the most complete approximation we can implement, and the slowest
```

`maximal` is **not** "the declarative judgment" — that is undecidable and cannot be a mode. It is a
strictly more complete approximation than any production kernel, useful for triage and as the
yardstick for *measuring* incompleteness. Never cite it as an authority on its own.

The interface is not designed in advance. It starts with `imax` completeness (the one known
divergence) and **grows one member per finding**. It is the machine-readable form of the conformance
map: the day a divergence gets a strategy member is the day it stops being folklore.

**Emulation fidelity is measured, not asserted.** Each mode carries a number — the agreement rate of
`LeanSharp --emulate=X` against kernel X over the corpus, published in the matrix. The mode is only
useful if that rate is strictly higher than default mode's, and the delta is the honest measure of how
much of X's behavior we have actually captured.

### 3.4 The conformance harness (`LeanSharp.Kcp`) and the corpus

Protocol, adapters, corpora, minimizer, published matrix — see
[`docs/conformance-protocol.md`](docs/conformance-protocol.md). This is the half of the project where
.NET is unambiguously the right tool: `Utf8JsonReader` over a 10 GB NDJSON stream, `Channels` for work
distribution, real process management for driving subprocess adapters, and comfortable ad-hoc data
wrangling for the matrix.

**The corpus is a first-class, versioned, published deliverable**, not harness scaffolding. A deduped,
minimized, reference-answered set of ~10⁸ primitive kernel queries is reusable by every current and
future checker, and is the artifact most likely to outlive this project.

---

## 4. Where the test corpora come from

Five sources, increasing in what they find.

**(a) Mathlib verdict agreement.** Table stakes. Tests the composite, finds almost nothing after the
first pass, must stay green forever.

**(b) Exported recursors — cheap, enormous, high-signal.** The NDJSON export ships `RecursorVal`s
alongside each inductive. We regenerate recursors from the inductive declaration and compare
α-equivalence against what Lean exported. Generation is deterministic, so the bar is exact match, and
it covers every inductive in Mathlib including the nested ones — the hardest code in the kernel — with
zero corpus-construction effort.

Caveat, stated because it is easy to oversell: the exported recursors came *from* the C++ kernel, so
this tests conformance to the de facto arbiter, not independent correctness. It is still the best
value in the plan, and it belongs at **M2**.

**(c) Instrumented oracle traces — the centerpiece.** Log every `IsDefEq(a,b) → bool` and
`Whnf(e) → e'` while checking Mathlib, serialize, replay against every kernel through KCP. This moves
testing from ~10⁵ declaration verdicts to ~10⁸ primitive queries with known reference answers.

Two corrections to the naive version of this idea:

- **Trace sources must be plural.** A trace captured from the C++ kernel contains the questions *that
  kernel's heuristics chose to ask*. Another kernel asks different questions. Replaying only C++
  traces tests "same question → same answer" while under-sampling the questions other kernels would
  generate. Capture from **every kernel we can instrument, and union them.**
- **Instrument Lean4Lean first, not C++.** It is written in Lean, far easier to hook than the C++
  kernel, and already known to check all of Mathlib. This de-risks the centerpiece: if patching C++
  proves invasive, the programme still runs.

**(d) Metamorphic, mutation and generative testing.**

- `IsDefEq(a,a)` holds; `IsDefEq(a,b) == IsDefEq(b,a)`. Symmetry is *not* documented as failing —
  asymmetry would itself be a finding.
- `IsDefEq(e, Whnf(e))`; `Whnf` head-stable under iteration.
- Defeq-preserving mutations of real terms (η-expand, insert `id`, δ-unfold one constant, swap
  `Nat.succ (lit n)` ↔ `lit (n+1)`) must change no verdict in any kernel; defeq-breaking mutations
  must be accepted by none.
- Type-directed generation of well-typed terms seeded from the real environment, because **Mathlib is
  the output distribution of Lean's elaborator, not the distribution of terms** — whole regions of the
  term space appear in no library.
- **Systematic non-transitivity mining.** Non-transitivity is a known property, so triples
  `IsDefEq(a,b) ∧ IsDefEq(b,c) ∧ ¬IsDefEq(a,c)` exist and nobody has catalogued them. Cheap to mine
  from traces, a genuine research output, and — a correctness requirement on our own harness —
  **the deduplicator must not assume transitivity.**

**(e) The unsoundness corpus.** `Type : Type`; Hurkens/Girard encodings; non-strictly-positive
inductives; large elimination from a non-subsingleton `Prop`; ill-scoped de Bruijn indices; recursors
with wrong motives; `Quot.lift` with a non-respecting function; unsafe declarations smuggled in;
malformed NDJSON. Every kernel must reject every item, and the test asserts **which check fired** — a
coincidental rejection masks a missing check.

### How we know the corpus is good enough

**Mutation testing on our own kernel** (`Stryker.NET`). Mutate the positivity checker, the
subsingleton-elimination predicate, universe comparison, literal acceleration — if a mutant survives
the entire corpus, the corpus is inadequate and we know exactly where. This measures the *test suite*
against the *kernel*, and it is the only rigorous answer to "have you tested enough."
Bar: **zero surviving mutants in soundness-critical modules**, gated in CI.

### Expected yield — set honestly, up front

Most findings will be **UNDER-SPECIFIED** and **HARNESS**, not BUG. That is the normal and expected
outcome, and not a disappointment: the spec gaps *are* the deliverable, because they turn folklore
into a written conformance target. A plan that promises kernel bugs is a plan that will be judged a
failure for succeeding.

---

## 5. Milestones

Gated: done means the acceptance test is green in CI, not that the code exists.
Estimates assume 1–2 experienced engineers; ranges are calendar, not effort-hours.

| M | Deliverable | Acceptance | Est. |
|---|---|---|---|
| **M0** | Chunked arena `Expr`/`Level`, hash-consing, strict NDJSON reader, `SharpFuzz` on the reader | `Level.Leq` matches a brute-force semantic model over all assignments ≤4 params × 0–4; reader round-trips a Lean core export; **perf gate: ≤2.5× C++ on a reduction microbenchmark** | 4 wk |
| **M1** | `AddDeclaration` for axiom/def/theorem, `Infer`, `IsDefEq`; C++ and Lean4Lean instrumentation *prototyped* on one small module | One real exported theorem verified end to end with its axiom closure reported; trace hook shown to work | 4 wk |
| **M2** | Inductives, recursor generation, ι, `Quot`, literals, **`LeanSharp.Ref`** | Regenerated recursors α-match **every exported `RecursorVal` in Lean core**; unsoundness corpus rejected, each by the intended check; fast and naive kernels agree on Lean core | 8 wk |
| **M3** | Nested inductives, binary arena + memory-mapped load, parallel pass 2, NativeAOT publish | **All of Mathlib checks clean**; fast and naive kernels agree on all of Mathlib; **JIT and NativeAOT builds agree**; wall-clock and peak working set tracked | 8 wk |
| **M4** | KCP protocol + adapters (Lean4Lean, trepplein, nanoda, C++) | Every available adapter answers a shared smoke set identically; **support matrix published, `n/a` where an adapter cannot run** | 6 wk |
| **M5** | Multi-source trace capture + replay + minimizer | ≥10⁸ queries replayed across every adapter; every difference classified; every reported finding has a <20-line reproducer | 8 wk |
| **M6** | Fuzzing, metamorphic suite, type-directed generation, Stryker gate, Dafny-verified `Level` | Zero surviving mutants in soundness-critical modules; non-transitivity catalogue published | 8 wk |
| **M7** | **Published conformance map + versioned corpus**, CI'd per Lean release | The map and corpus exist, are reproducible from eight pinned inputs, and regenerate automatically | 4 wk |

**M3 is when we have a kernel (~6 months). M5 is when we have the contribution (~9 months). M7 is
when it is infrastructure other people can use (~12 months).**

Emulation modes are **not** a milestone — they accrete continuously from M2 onward, one member per
finding.

---

## 6. Performance

Reference: C++ kernel 1.0×, Lean4Lean 1.2–1.5×.
Targets: **≤1.5× single-threaded, ≤0.25× wall-clock on 16 cores.**

Being honest about the trade made when choosing .NET: `Whnf`/`IsDefEq` are branchy pointer-chasing,
the workload where a managed runtime gives up the most against native code. **We are not claiming to
match the C++ kernel single-threaded.** Landing in Lean4Lean's territory (1.2–1.5×) is the realistic
bar, and it is a perfectly good place to be for a checker.

The wall-clock win is real and comes from parallelism — the C++ kernel is single-threaded. Never quote
our parallel figure against another kernel's single-threaded one.

Measurement protocol in [`docs/csharp-kernel-design.md`](docs/csharp-kernel-design.md) §7: pinned
inputs, cold cache, three runs, median and spread, peak working set alongside wall-clock, and
**figures always labelled JIT or NativeAOT** — they are different programs.

---

## 7. Risks

| Risk | Impact | Mitigation |
|---|---|---|
| Positivity / subsingleton-elimination check subtly wrong | **Unsoundness — project-ending** | Negative corpus written *before* the check; `Ref` cross-check; Stryker gate; external review of exactly those modules |
| Literal acceleration diverges from definitions | Unsoundness | Exhaustive differential test vs unary; cross-check `BigInteger` against GMP out-of-band (test-only) |
| An object reference sneaks into `Node` | Silent 10–100× GC regression at Mathlib scale | Structural test asserting `Node` is unmanaged; enforced in CI, not by review |
| Managed-runtime TCB is larger than a native one | Weakens the assurance story | NativeAOT removes the JIT from the checking-time trust base; used-BCL surface enumerated and constrained; JIT-vs-AOT differential run as a free extra axis; trepplein precedent |
| Instrumenting the C++ kernel is invasive | M5 slips | Prototype at **M1**, not M5; Lean4Lean is the easier and equally valid primary trace source |
| Other kernels are stale or Lean-3-era | M4 shrinks | Assess Lean 4 support in **week one**. `n/a` is published as `n/a` and never rendered as agreement |
| Export format drifts across Lean releases | Pipeline breaks | Pin the toolchain; CI against the pinned export; format changes are first-class maintenance |
| Trace corpus is enormous | Storage and CI cost | Dedup by hash-consed term pair, *without assuming transitivity*; sampled corpus for PR CI, full run nightly |
| Yield is mostly spec gaps, not bugs | Perceived failure | Expectation set in §4 up front; the spec gaps are the deliverable |
| We find a real unsoundness | Serious, and eventually likely | **Disclosure policy defined before M5** — see protocol doc §6 |
| Scope drift into building a language | Never ships | Out of scope. This builds a kernel and a map |

---

## 8. Why this cannot fail to produce a result

The strongest structural property of the plan, and not obvious.

Differential-testing projects usually live or die on whether they find bugs. This one does not,
because **both outcomes are publishable and previously unknown**:

- **If the kernels diverge**, we produce the first map of how and by how much — including the
  completeness measurements that quantify what each production heuristic gives up.
- **If they agree**, then *"every extant Lean kernel agrees to within N documented divergences over a
  10⁸-query corpus spanning five implementations and five runtimes"* is a strong, novel assurance
  claim about the foundations of a system a lot of mathematics now rests on. Nobody can say that
  today.

The corpus, the protocol and the map are deliverables in both worlds. The only genuine failure mode is
an *unclassified* difference — which is why the taxonomy is a hard gate rather than a convenience.

This also fixes the relationship to Lean4Lean, which is complementary rather than competing:
**Lean4Lean is verification — proving properties against a formalized spec. This is validation —
measuring behavior across independent implementations.** Neither substitutes for the other, and a
foundation anyone should trust wants both.

---

## 9. Rejected alternatives

- **Rust for the kernel.** Smaller trusted base and a better browser story via WASM. Rejected because
  nanoda already occupies the Rust slot, and a *new runtime* contributes more to a conformance
  programme than a faster one does. The TCB cost is real and is mitigated by NativeAOT rather than
  denied.
- **Split kernel and harness across two languages.** Considered — Rust kernel, C# harness. Rejected
  once .NET was chosen for the kernel: one toolchain, one debugger, one profiler, shared arena code
  between kernel and harness, and no cross-language build. The KCP protocol keeps the *option* open
  for anyone else, since adapters are subprocesses.
- **Contribute to Lean4Lean instead of building another kernel.** Correlated by construction; a
  second kernel in Lean would not add implementation diversity. We consume its formalized spec and
  instrument it as a trace source instead of duplicating it.
- **Verify the kernel end to end rather than testing it.** Right ambition, wrong decade to gate on:
  full verification is stalled on open metatheory (non-confluence, failure of strong normalization).
  We verify the tractable fragments in Dafny and validate the rest.
- **Class-per-node `Expr` hierarchy** (the idiomatic C# modelling). Gives up physical-equality fast
  paths, dense memo tables, near-memcpy loading, and — fatally at 10⁸ nodes — GC invisibility. The
  arena is not a micro-optimization here; it is what makes the corpus replayable at all.
- **Wall-clock timeouts instead of fuel.** Irreproducible across machines, which destroys the value of
  a published corpus.
- **Compare kernels only on Mathlib verdicts.** The status quo. Tests the composite, misses the
  primitives, and is exactly the gap the record says exists.

---

## 10. Definition of done

> A C# kernel with a ~5k-LOC unsafe-free trusted core that (a) independently checks all of Mathlib at
> ≤1.5× the C++ kernel single-threaded and ≤0.25× wall-clock on 16 cores, (b) rejects every item in
> the unsoundness corpus by the intended check, with zero surviving mutants in soundness-critical
> modules, (c) reports the full axiom closure of any theorem, (d) publishes identical results under
> JIT and NativeAOT, and — the part that makes it worth doing — (e) ships a published, versioned,
> reproducible conformance map and query corpus covering every runnable Lean kernel, in which
> **every observed difference is classified**.

(a)–(d) land at M3. (e) is M7, and is the deliverable the project is actually for.

---

## 11. First actions

1. `dotnet new sln`; projects `LeanSharp.Core` (no unsafe, no third-party refs), `LeanSharp.Load`,
   `LeanSharp.Ref`, `LeanSharp.Kcp`, `LeanSharp.Bench`, `LeanSharp.Tests`. Server GC configured from the first
   commit, and the `where T : unmanaged` compile-time guard on `Node` in place before there is anything
   to guard — it is the discipline the whole design rests on.
2. `Level` arena, normalization, `Leq`, with an **FsCheck** property test against a brute-force
   semantic model **and** a Dafny-verified reference. Self-contained, and it is exactly where the one
   known theoretical divergence lives — start where the interesting part is.
3. Strict NDJSON reader over `Utf8JsonReader` against the pinned `lean4export` spec, with `SharpFuzz`
   and a malformed-input suite from day one. This is a documented historical bug class; treat it as a
   conformance surface, not plumbing.
4. **Assess Lean 4 support in Lean4Lean, trepplein and nanoda this week.** It determines whether M4 is
   four adapters or two, and it is far better known now than in month seven.
5. Prototype the trace hook in Lean4Lean (Lean source, easy) before attempting the C++ kernel.

The first genuinely meaningful result is M2's recursor regeneration match: cheap, it exercises the
hardest code in the kernel, and it is the earliest point at which we are testing something nobody
routinely tests.
