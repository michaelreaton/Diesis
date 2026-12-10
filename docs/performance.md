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
