# Speed, against Lean's own kernel

**This is a historical record, not the current state.** Everything below was measured on 29 and
30 July 2026, on the `Init` library of Lean 4.33.0-rc1, with Diesis running on .NET 10, on a
32-core Windows workstation that was doing other work at the same time. That is all the hardware
detail that was recorded.

The kernel changed substantially in December 2026: it now checks nested and mutual inductive
families itself, applies several rules more strictly, and targets .NET 11. **None of the timings
here has been re-measured since.** Current run times, with their dates and toolchain versions,
are in the [README](../README.md). The limits quoted here (fuel, depth) are the ones in force in
July; the current values are also in the README.

What is worth keeping from this document is the method and the negative results, which do not
depend on the numbers still being right.

## Summary

The first measurement, on 29 July 2026, put Diesis at about 9× the wall clock of Lean's kernel on
all of `Init`. After the six changes below, on 30 July 2026, it was about 4.1× (215.9 s against
Lean's median of 53 s). Every row was measured with identical verdicts: 57,335 checked, 12 failed,
4 exhausted, depth 93, 614 inductives, 592 recursors identical to Lean's, 0 K-flag disagreements.
(Later on 30 July a separate change took the same corpus to 57,351 checked, 0 failed and
0 exhausted; see [F-004](findings.md). The timings here predate it.)

| | 29 July | 30 July |
|---|---|---|
| Traversal steps | ~32 billion | **2.04 billion** (−94%) |
| Allocated | 156.2 GB | **37.6 GB** (−76%) |
| Peak working set | 10,697 MB | **2,383 MB** (−78%) |
| Wall clock | 456–957s | **215.9s** |
| CPU | ~480s | **194.7s** |
| vs Lean's kernel | ~9× | **~4.1×** |

## The six changes that did it

All six were found by attribution, and none was the thing that seemed likely beforehand.

| Change | Effect |
|---|---|
| Pool `Subst.Traverse`'s two per-call stacks | allocation −72% |
| Depth-aware skip in instantiation and lifting | traversal steps −33% |
| Batched beta reduction (`instantiateRev`) | steps −37%, `Instantiate1` calls −79% |
| Infer lambda telescopes in one pass | steps −68%, worst declaration −74% |
| Skip abstraction by free-variable range | **abstraction steps −99.8%** |
| Instantiate telescopes once, not per binder | steps −23%, worst declaration −51% |

The through-line is that four of them are the *same defect in different places*: doing per-binder
or per-argument what can be done once for the whole telescope. Each is quadratic in nesting depth,
and each was invisible until the right quantity was counted.

## The method, which mattered more than any single fix

Several attempts made on a hypothesis failed before any of this worked: the five listed under
"Five optimizations that did nothing", the ten-million expansion cap, and the GC heap-count
sweep. What worked was a chain of attribution, each step narrowing the last:

1. **Counts → steps.** Call counts said `Traverse` ran 123 million times; step counts said it
   visited *2 billion nodes*. A count is not a cost.
2. **Per declaration.** One **accepted** declaration,
   `WellFounded.partialExtrinsicFix₃_eq_partialExtrinsicFix`, was 92% of all traversal work — a
   477× outlier over the runner-up. This overturned the hypothesis it was built to test, and
   capping per-declaration work, as had been intended, would have turned the corpus's most
   expensive legitimate proof into a spurious EXHAUSTED.
3. **Per substitution kind.** `Abstract` was 91% of it — not beta, not lifting.
4. **Per call site.** `Infer`'s lambda case abstracted once per binder.
5. **Per productivity.** Abstraction walked 6,909,480,938 nodes for 2,028,281 rewrites —
   **0.03% productive**. That number turned "make the walk faster" into "do not take the walk",
   which is the fix that mattered.

Instantiation was measured the same way and came back **0 inert, 0 renumbered** — a perfectly
tight skip, and the remaining traversal is the ancestor spines that must be rebuilt above 280
million leaf substitutions. That is structural to eager substitution, which is also what Lean
does.

---

## The first measurement (29 July 2026)

Corpus: all of `Init`, checked from scratch by both. The export holds 57,977 declaration records.
The driver's total at the time was 57,370: the definitions, theorems and opaque constants it
checked, failed or gave up on (57,335 + 12 + 4), plus 19 axioms and quotient constants. Both
figures appear in this project's history, and they count different things. The difference of 607
is consistent with one record per inductive family, which the driver counted separately; it was
not re-counted for this revision.

| | wall clock (median) | runs | peak working set |
|---|---|---|---|
| **Lean's kernel** (`leanchecker --fresh Init`) | **53s** | 40, 42, 64, 66 | ~412 MB (sampled, not a true peak) |
| **Diesis** (JIT, default config) | **498s** | 403, 498, 650 | 1,514 / 1,540 / 2,323 MB |
| ratio of medians | **≈9.4×** | — | ≈3–5× |

The spread is wide on both sides — Lean 40–66s, Diesis 403–650s — so individual-run ratios
range from 6.1× to 16.3×. The machine was not quiesced. **The conclusion survives the noise
because the gap is an order of magnitude, not a few percent**, but the figure should be read as
"roughly 9×, somewhere between 6× and 16×" rather than as 9.4.

The 498 s here is the starting point. The 215.9 s in the summary is the same corpus one day
later, after the six changes; the record gives that one figure, with no run count or spread.

Reproduce, with the `leanchecker` binary of the Lean 4.33.0-rc1 toolchain on the path (elan
installs it under `~/.elan/toolchains/leanprover--lean4---v4.33.0-rc1/bin/`):

```bash
# Lean's kernel, replaying every constant into a fresh environment
leanchecker --fresh Init < /dev/null

# Diesis
dotnet run -c Release --project src/Diesis.Cli -- --check-export init.ndjson
```

`leanchecker` needs `< /dev/null`; with an open stdin it hangs indefinitely.

---

## Where the time went at the first measurement

The first runs allocated **156 GB in total** against an arena that retained 130 MB, with ~31,500
gen0 collections. That was the clearest signal available and it is machine-independent, unlike
wall clock on that machine. At that point its cause had not been identified; the sections below
are the search, in the order it happened.

Unary `Nat` reduction was a large part of the cost, but **not** confined to the four exhausted
declarations. Capping the numeral that may be expanded one constructor deep at ten million turned
`Init` from 57,335 checked / 4 exhausted into 53,304 checked / **230** exhausted: 226 further
declarations legitimately walked more than ten million successors and completed inside the
fifty-million-step budget that was the default then (it is 350,000,000 now). Large unary walks
were ordinary business in this corpus.

### A correction

An earlier revision of this document said that disabling the normalize-both-sides fallback
"isolates the cost" of the four declarations at 232s, or 47% of wall clock. **That attribution was
wrong.** `DIESIS_FALLBACK=0` changes three things at once: it removes the four, it removes
fallback normalization from every other declaration, and it causes 5,928 declarations to fail
early and stop consuming time. The 498s → 266s difference is the sum of all three. The cost of the
four is not isolated by that experiment, and no experiment here isolates it.

### What did work: pooling the substitution stacks

`Subst.Traverse` allocated two `Stack`s on every call, and for a term of N nodes the work stack
grows to O(N), reallocating its backing array on the way. It runs on every beta reduction and
every instantiation — roughly **10 KB per inference step**. Pooling them per nesting depth (it
re-enters itself: `Instantiator` lifts its argument, and `Lift` is another traversal) gave, on the
full corpus with every verdict identical:

```
allocated   156.2 GB -> 40.8 GB   (-74%)
CPU                    -12%       (same-binary A/B, 153.0s -> 134s on a 20k subset)
```

`SpineHead` removed a further 15 million allocations by answering "is the head a recursor /
constructor" without building the argument list that nearly every caller then discarded.

**Full corpus, same machine state, verdicts identical in both:**

| | allocated | CPU | wall | peak working set | gen0 |
|---|---|---|---|---|---|
| pooled | **37.3 GB** | 381.4s | 374.3s | 3,574 MB | 10,929 |
| not pooled | 132.6 GB | 440.9s | 459.7s | **2,266 MB** | 26,580 |

The allocation figure is deterministic and is the one to trust. The timing difference is a single
pair on a machine later measured swinging 80% run to run, so treat −13% CPU as suggestive rather
than established.

**Peak working set got worse, by 58%, and that is not a mistake.** Allocating less means collecting
less often — 10,929 gen0 collections against 26,580 — so more floating garbage sits uncollected at
any instant. Allocation rate and peak footprint pull in opposite directions here, and the earlier
"workstation GC is 4× worse" result is the same effect misread as a property of the collector.

**How it was found matters more than the fix.** Exact call counts, not sampled bytes.
`GC.GetAllocatedBytesForCurrentThread` is quantised to the thread's allocation context, so short
spans read low and the arithmetic did not close — 47.5 GB over one long span against 26.1 GB
across its parts. Counting calls is exact, and it was a count that ruled `SpineOf` *out*
(74.5M × ~74 bytes = 5.5 GB) and pointed at something costing kilobytes per call.

### The measurement had to be fixed first

Wall clock on that machine swung **403–957s across identical runs** — far more than any effect
being tested. Four earlier optimizations were judged against that noise, which is why they looked
like no-ops in one direction and wins in another. Two changes fixed it:

- **CPU time** is reported alongside wall clock and was stable to ~2%.
- **Every optimization is switchable at runtime** (`DIESIS_NOPOOL`, `DIESIS_ROLLBACK=0`,
  `DIESIS_FALLBACK`, `DIESIS_LIMIT`), so a comparison happens inside one binary and one
  machine state instead of across two builds.

Even then, a single before/after pair is not enough: the substitution memo below measured −25% CPU
on its first run and nothing at all across three interleaved pairs. **Interleave, take medians,
and distrust n=1.**

### Five optimizations that did nothing

Recorded so they are not retried. All were measured on the full corpus with verdicts confirmed
identical, against a 156.2 GB / ~950s baseline taken on the same machine in the same session:

| Attempt | Result |
|---|---|
| Workstation GC instead of server | **4× worse memory** — 6,185 MB against 1,583 MB. Fewer collections at this allocation rate means more floating garbage |
| `SpineOf` right-sized rather than grown-and-reversed | 159.2 GB — no measurable change |
| Successor counter as `long` rather than `BigInteger` | no measurable change |
| `NatLit(v-1)` on a machine word rather than `BigInteger` | 159.1 GB — no measurable change |
| Memoizing `Lift` and `Instantiate1` on the arena | **`Traverse` calls −72% at a 62% hit rate, and CPU unchanged**: interleaved medians 132.7s against 131.3s. Reverted |

The memo is the most instructive of these. It did exactly what it was designed to do — 123.6 million
traversals became 34.7 million — and bought nothing, because the traversals it eliminated are on
terms of two or three arguments and walking one costs about what a tuple-keyed dictionary lookup
costs. It also *raised* allocation slightly and added two dictionaries with a rollback-invalidation
obligation. **A count is not a cost.**

Before the pooling above, the only change that reduced allocation (to 79.6 GB) was the ten-million
expansion cap, and it did so by *not doing correct work* — it broke 4,031 declarations.

### GC heap count — a trend that was drift

The machine has 32 cores, so server GC runs 32 heaps while the checker is single-threaded. A
sequential sweep of `DOTNET_GCHeapCount` looked decisive:

```
default(32)  134.9s CPU
heaps=8      138.5s
heaps=4       83.9s
heaps=2       69.0s
```

A clean monotonic trend, with a plausible mechanism — every one of ~11,000 gen0 collections
coordinating 32 GC threads for a mutator that uses one. **It did not replicate.** Interleaved:

| pair | default(32) | heaps=2 |
|---|---|---|
| 1 | 121.7s | 121.6s |
| 2 | 105.6s | 88.6s |
| 3 | **67.6s** | 88.1s |

The sweep ran in the order 32, 8, 4, 2 and the machine got quieter as it went. **A monotonic trend
across a sequential sweep is indistinguishable from drift**, and the only defence is to interleave.
Default heap count is kept; working set was in fact slightly worse with two heaps.

### The measurement environment was the limit

CPU time was stable to 2% earlier in the session (136.9 / 137.8 / 135.1s) and later swung
**67.6–121.7s for identical configuration** — 80%. Nothing in the kernel changed between those; the
machine did. Timing differences smaller than about 2× could not be established there, which is why
the claims in this document lean on allocation, a deterministic count, rather than on the clock.

### Two reductions that barely moved CPU

Before the six changes, two large, deterministic reductions produced almost no change in CPU:

| Change | Effect on counts | Effect on CPU |
|---|---|---|
| Pool traversal stacks | allocation −74% | −12% |
| Memoize substitution | traversals −72% | **0%** |

So at that point the workload was **neither allocation-bound nor traversal-count-bound**, and
call counters could not say what dominated: they measure how often, not how long. The gap to
Lean's kernel was still ~9×, and these two had moved it by roughly a tenth of that. What found the
rest was counting traversal *steps* per declaration and per call site, as described under "The
method" above.

### What was left on 30 July 2026

The profile after the six changes:

```
Instantiate    1,735,555,219 steps   (85%)   13.8% productive, 0 inert, 0 renumbered
Instantiate1     292,293,552
Lift             157,820,725
Abstract          14,776,998
intern probe   1,743,639,033 steps           1.25 per call — the table is healthy
```

Instantiation was 99% of traversal and its skip test is provably tight: every bound variable it
reaches is a target. The 86% of nodes that are not leaves are the spines that must be rebuilt to
replace those leaves, which eager substitution requires by construction. Removing that needs a
different term representation — lazy or explicit substitutions — which Lean does not use either,
so it is a research change rather than an optimization.

The remaining ~4× against Lean was therefore not another quadratic. The likely candidates are
constant factors: hash-consing every rebuilt node, cache-miss behaviour on a chunked arena, and
C# against C++. Which of them it is has **not been established**. That needs a sampling CPU
profiler (`dotnet-trace` with speedscope, or PerfView) on a quiet machine, which this
investigation did not use.

---

## Scaling, at the first measurement

| | `Init.Core` (3,268) | `Init` (57,370) | factor |
|---|---|---|---|
| Lean's kernel | ~1s | 53s | ~50× |
| Diesis, 29 July | 0.6s | 498s | ~830× |

The declaration count grows 17.6×, so neither side is linear in count — `Init`'s declarations are
larger. But Lean absorbed that at ~50× and Diesis took ~830×. After the six changes the `Init`
figure was 215.9 s; `Init.Core` was not timed again, so there is no second row.

`Init.Core` is not a useful comparison on its own — at one second, `leanchecker` is dominated by
process startup and `.olean` loading, and Diesis is nominally *faster* there. The number that
matters is how each grows, and Diesis grew much worse. Part of that was the four pathological
declarations, which do not exist in the smaller corpus, and part was the quadratic telescope
handling the six changes removed. Whether anything else is superlinear is **not established**,
and finding out means profiling rather than reasoning — this project's record on reasoning about
its own hot paths is poor.

---

## What the comparison does and does not include

Stated because it is easy to oversell in either direction.

**Favours Diesis:**
- Its figures exclude the 4.8s spent parsing 332 MB of NDJSON, which is reported separately.
  `leanchecker` loads memory-mapped binary `.olean`, so its figure includes its own load.

**Favours Lean:**
- Diesis computed an **axiom closure for every declaration**. `Environment.replay` does not.
- Diesis **regenerates every recursor and compares it** against the exported one. Lean's
  kernel generates recursors when adding an inductive but has nothing to compare against.
- Diesis **rolls the arena back** after each declaration — 9% measured.
- Diesis tracks diagnostics Lean has no equivalent of.

**Neither:**
- `leanchecker` is Lean code driving the C++ kernel through `Environment.replay`, so its number
  carries Lean-side overhead and is **not a pure C++ kernel figure**. It is the standard
  tamper-check tool shipped with Lean, which makes it a reasonable reference.
- Both are single-threaded. Diesis has no parallel checking, so this is like for like. A parallel
  figure, if one ever exists, must not be quoted against another kernel's single-threaded one.

**Methodology gaps, stated rather than hidden.** A sound comparison needs at least three runs
with median and spread, on a quiesced machine, with the cache state controlled. There are three
runs of Diesis and four of Lean at the first measurement, and the medians are reported — but the
machine was running other work throughout and the spreads show it: 40–66s for Lean (±25% of
median) and 403–650s for Diesis (±25%). The 215.9 s after the six changes was recorded as one
figure with no spread. Peak working
set varied 1.5–2.3 GB across identical Diesis runs, which is server-GC heap sizing rather than
anything the kernel did. Cold-cache control was not attempted. The order of magnitude is safe;
the second digit is not. Redo this on a quiet machine, on a current toolchain, before quoting
any ratio from this document.

---

# 10 December 2026: removing avoidable work, on Lean 4.36

Measured on 10 December 2026 on Linux x86-64 (Intel Xeon Gold 6130, 64 logical CPUs, shared),
.NET SDK 11.0.100, exports of Lean 4.36.0 made with `lean4export` 3.1.0. The machine was running
other jobs throughout: its load average was between 22 and 230. So every timing below is a
comparison made **side by side**, the two binaries started together on the same input, or is
stated as one-off, and the deterministic counters (reduction steps, substitution node visits,
call counts) carry the argument wherever the timings are close. Base is commit `185c0ca`.

The inputs: `Init`; a closure of 17,974 Mathlib declarations exported for five slow ones
(`SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf`,
`AlgebraicGeometry.Spec.sheafedSpaceMap_comp`,
`CommRingCat.instCreatesLimitRingCatForget₂RingHomCarrierCarrier`,
`AlgebraicGeometry.LocallyRingedSpace.comp_ring_hom_ext`,
`CategoryTheory.MonoidalCategory.ofBifunctor.Pentagon.firstMap`; "the closure" below); the
first 75,000 declarations of Mathlib (revision `fc4f59e5`); and the Arena's tests.

## Result

| | Base `185c0ca` | After | |
|---|---|---|---|
| `Init`, CPU (side by side) | 152.7 s | **108.6 s** | −29% |
| `Init`, wall clock | 150.7 s | 106.4 s | |
| `Init`, reduction steps | 233,157,063 | 74,953,316 | −68% |
| `Init`, substitution node visits | 501,548,323 | 421,612,224 | −16% |
| `Init`, peak resident memory | 446,284 KB | 445,300 KB | same |
| Closure, CPU (side by side) | 412.9 s | **74.4 s** | 5.5× |
| Closure, reduction steps | 1,040,406,028 | 72,784,827 | −93% |
| Closure, substitution node visits | 1,583,034,679 | 361,325,805 | −77% |
| Closure, peak resident memory | 475,536 KB | 290,328 KB | −39% |
| Mathlib, first 75,000 declarations, checking time (one after the other) | 1,136.8 s | **231.2 s** | 4.9× |
| Mathlib prefix, reduction steps | 1,648,856,917 | 247,127,106 | −85% |
| Mathlib prefix, substitution node visits | 2,747,698,287 | 1,074,359,429 | −61% |
| Mathlib prefix, peak resident memory | 6,661,536 KB | 5,985,628 KB | −10% |
| Arena, total time of 269 runs | 1,122 s | 910 s | |
| Arena, correct / wrong / declined | 237 / 0 / 3 | 238 / 0 / 2 | |

Lean's kernel (`leanchecker --from-export`) took 62.4 s wall clock and 311,596 KB on the closure,
measured once. On the Mathlib prefix both commits check 72,893 declarations and reject the same
308 with the same messages, all from the checks on inductive types and present at base. Loading
the whole Mathlib export took 218 s and 242 s in those two runs, before the reader change.
Every verdict is the same as at base except `perf/magma-list-deep-n36`, which base stopped at
its step budget and which is now accepted in 66 s (the Arena allows 360). The `Init`, Arena and
Mathlib-prefix runs used commit `c2dd0e0`; the reader change after it does not affect verdicts.
No speed was bought with memory: peak resident memory fell or stayed the same everywhere.

**All of Mathlib**, at `45886a5`, measured once at a load average of 60 to 80: 5,932 s wall clock
(320 s loading, 5,609 s checking), 5,679 s of CPU, 7,046,384 KB peak resident memory, 3.29
billion reduction steps. 703,975 declarations checked, 10,838 rejected, none stopped by the
budget. The rejections are the inductive-type defect seen in the prefix, and the list of root
failures is the one the base run (`185c0ca`, started earlier the same day and still running)
reports, less one: `AlgebraicGeometry.Proj.awayι_comp_map`, which base stopped at its step budget
and which is now accepted in 98.8 s and 216,607,011 steps, the largest single declaration. The
base run had reached 550,000 declarations after about 3.6 hours. The Arena allows 4,120 s for
Mathlib and Lean's kernel takes 3,029 s there; on this loaded machine Diesis took 1.44 times the
limit. Declarations over one second account for 764 s of the 5,609; the rest is spread thinly.

## Where the time went at base

Three things Lean 4.36's kernel does and base Diesis did not accounted for most of the work:

- **Universe substitution into unfolded constants**: 72% of `Init`'s reduction steps
  (166,881,858 of 233,157,063) were spent substituting universe levels into a constant's value,
  over 6,755,987 calls, most of them repeats of the same constant at the same levels.
- **Inference that checks inside equality**: Lean infers types without checking them when
  definitional equality needs a type (proof irrelevance, eta, unit-like types). Diesis checked
  every argument there too, which on the closure tripled the reductions.
- **Reduction without delta**: `WhnfCore` was recomputed for the same term each time equality
  met it.

The profiles were taken with `dotnet-trace` (sampled thread time, viewed as Speedscope). Two
cautions came out of using it. The sampler over-weights native code: it put an emptied
`Dictionary` (a `memset`) at 22% of the closure, and counting the bytes it zeroed showed about
1% of the run. And on a loaded machine a single timing says little: one binary's CPU time on `Init`
ranged from 126 s to 175 s between runs made at different times.

## The changes, one commit each

| Commit | Change | Measured effect |
|---|---|---|
| `c46906e` | Cache a constant's value with its universe arguments substituted, keyed by the constant term (Lean's `m_unfold`), and memoise shared subterms within one level substitution (Lean's `replace_rec_fn`) | `Init`: reduction steps 233.2 M → 85.8 M, level-substitution steps 166.9 M → 19.5 M; closure: steps 1,040 M → 298 M; `magma-list-deep-n21` with the cache off and on in one binary: 15.2 s → 10.5 s |
| `0add226` | Empty the substitution memo in constant time, by stamp, instead of clearing a `Dictionary` | `Init` allocation 5.0 GB → 4.0 GB; `magma-list-deep-n21`, interleaved: 12.9 and 12.1 s → 9.7 and 10.2 s |
| `153c114` | Infer without checking inside equality, as Lean's `infer_type` does | Closure: steps 298 M → 104.7 M, node visits 1,583 M → 482 M, `WhnfCore` calls 89.5 M → 26.3 M, CPU 458 s → 175 s (one binary, on then off, at load ~200); `Init`: steps 85.8 M → 79.0 M, CPU unchanged within noise |
| `078e7d1` | Empty the level-substitution memo in constant time | Removes 4.47 billion bucket slots zeroed on the closure and 4.05 billion on `Init`, counted with an instrumented build; the time saved is within the noise of side-by-side runs |
| `1b45758` | Find rolled-back intern slots by comparing slot values, without reading nodes | `RollbackTo`'s own time on the closure, traced side by side: 13.7% of 263 s → 7.9% of 221 s |
| `c2dd0e0` | Cache `WhnfCore` results (Lean's `m_whnf_core`) | One binary, on and off side by side: closure steps 104.7 M → 72.8 M, CPU 151.8 s → 133.4 s; `magma-list-deep-n21` 14.6 s → 7.8 s; `Init` steps 79.0 M → 75.0 M, CPU the same |
| `45886a5` | Decode each distinct property name in the export once | `Init` reader allocation 1.7 GB → 0.5 GB, load median 15.7 s → 13.8 s over three paired runs; closure 0.6 GB → 0.2 GB, 5.8 s → 5.1 s |

Why each is sound, briefly; the commit messages and tests give the detail.

- The unfolding cache is keyed by the constant term, which carries its universe arguments, and
  is emptied with the other term caches before a rollback reuses ids. A test builds two
  declarations whose terms reuse a rolled-back id and fails if the cache survives the rollback.
- Unchecked inference never answers a checked request: the two have separate caches, as Lean's
  `m_infer_type[2]`, and the unchecked one is used only where Lean uses `infer_type`. A test gives
  equality an ill-typed term that unchecked inference types, and requires the declaration using
  it to be rejected.
- A cheap `WhnfCore` result is never stored, so a full call cannot stop where a cheap one did;
  a full result answers a cheap call, as in Lean. Tests fail if cheap results are stored or if
  the rollback leaves entries.
- Rollback deletion relies on the intern table shifting entries back rather than leaving
  tombstones, so a scan from the home slot to the first empty one finds the entry.
- A property-name slot answers only when its bytes match.

## Tried and dropped

- **Storing every term `WhnfCore` passes through**, as Lean's recursion does, not only the first:
  node visits on the closure fell 0.9% and peak memory rose 35 MB; not kept.

## What is left

On the closure, after these changes, the profile is: substitution (`Subst.TraverseCore`) 33% of
samples, almost all of it beta reduction in `WhnfCore`; `RollbackTo` 8%; hash-consing (`Mk`) 7%;
`SpineOf` 4%; level substitution 4%. Beta reduction substitutes eagerly and rebuilds the spine
above every replaced variable, as Lean's `instantiate` does; Lean pays for it in C++ with
pointer-identity sharing instead of a hash-consed arena. Rollback still deletes each discarded
term's intern entry one at a time.

`corner-cases/eta-struct-major-no-whnf` and `-and-no-whnf`, on which Lean's kernel does not
terminate either, now take 86 to 92 s instead of about 60 s to reach the step budget: each step
of their endless loop is now a cache hit and a spine rebuild, so the same budget buys more
iterations. Both are declined before and after; the Arena allows 60 s for them.

The reader took 218 to 320 s to load all of Mathlib (107 million terms) in these runs, at
different machine loads, before and after `45886a5`; that change was measured side by side on
`Init` and the closure only. On the closure, rollback deletes 49.5 million intern entries and
reads 41 million nodes for the backward shift that moves only 0.88 million of them; keeping the
table in insertion order through growth would let a newest-first rollback skip those reads.
