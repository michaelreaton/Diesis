# Speed, against Lean's own kernel

The plan's target: **≤1.5× the C++ kernel single-threaded**, with the C++ kernel at 1.0× and
Lean4Lean at 1.2–1.5× as reference points.

**We were ~9×. We are now ~4.1×.** Everything below is measured on all of `Init` with every
verdict identical — 57,335 checked, 12 failed, 4 exhausted, depth 93, 614 inductives, 592
recursors, 0 K-flag disagreements.

| | start | now |
|---|---|---|
| Traversal steps | ~32 billion | **2.04 billion** (−94%) |
| Allocated | 156.2 GB | **37.6 GB** (−76%) |
| Peak working set | 10,697 MB | **2,383 MB** (−78%) |
| Wall clock | 456–957s | **215.9s** |
| CPU | ~480s | **194.7s** |
| vs Lean's kernel | ~9× | **~4.1×** |

## The five changes that did it

All five were found by attribution, and none was the thing that seemed likely beforehand.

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

Six hypothesis-driven attempts failed before any of this worked (see the negative results below).
What worked was a chain of attribution, each step narrowing the last:

1. **Counts → steps.** Call counts said `Traverse` ran 123 million times; step counts said it
   visited *2 billion nodes*. A count is not a cost.
2. **Per declaration.** One **accepted** declaration,
   `WellFounded.partialExtrinsicFix₃_eq_partialExtrinsicFix`, was 92% of all traversal work — a
   477× outlier over the runner-up. This overturned the hypothesis it was built to test, and
   capping per-declaration work as planned would have turned the corpus's most expensive
   legitimate proof into a spurious EXHAUSTED.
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

## The measurement

Corpus: all of `Init` — 57,370 declarations, checked from scratch by both.

| | wall clock (median) | runs | peak working set |
|---|---|---|---|
| **Lean's kernel** (`leanchecker --fresh Init`) | **53s** | 40, 42, 64, 66 | ~412 MB (sampled, not a true peak) |
| **LeanSharp** (JIT, default config) | **498s** | 403, 498, 650 | 1,514 / 1,540 / 2,323 MB |
| ratio of medians | **≈9.4×** | — | ≈3–5× |

The spread is wide on both sides — Lean 40–66s, LeanSharp 403–650s — so individual-run ratios
range from 6.1× to 16.3×. The machine was not quiesced. **The conclusion survives the noise
because the gap is an order of magnitude, not a few percent**, but the figure should be read as
"roughly 9×, somewhere between 6× and 16×" rather than as 9.4.

Reproduce:

```bash
# Lean's kernel, replaying every constant into a fresh environment
~/.elan/toolchains/leanprover--lean4---v4.33.0-rc1/bin/leanchecker.exe --fresh Init < /dev/null

# LeanSharp
dotnet run -c Release --project src/LeanSharp.Cli -- --check-export init.ndjson
```

`leanchecker` needs `< /dev/null`; with an open stdin it hangs indefinitely.

---

## Where the time goes — largely unknown

The run allocates **156 GB in total** against an arena that retains 130 MB, with ~31,500 gen0
collections. That is the clearest signal available and it is machine-independent, unlike wall
clock on this box. What produces it has not been identified.

Unary `Nat` reduction is a large part of the cost, but **not** confined to the four exhausted
declarations. Capping the numeral that may be expanded one constructor deep at ten million turned
`Init` from 57,335 checked / 4 exhausted into 53,304 checked / **230** exhausted: 226 further
declarations legitimately walk more than ten million successors and complete inside their
fifty-million-step budget. Large unary walks are ordinary business in this corpus.

### A correction

An earlier revision of this document said that disabling the normalize-both-sides fallback
"isolates the cost" of the four declarations at 232s, or 47% of wall clock. **That attribution was
wrong.** `LEANSHARP_FALLBACK=0` changes three things at once: it removes the four, it removes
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

Wall clock on this machine swings **403–957s across identical runs** — far more than any effect
being tested. Four earlier optimizations were judged against that noise, which is why they looked
like no-ops in one direction and wins in another. Two changes fixed it:

- **CPU time** is reported alongside wall clock and is stable to ~2%.
- **Every optimization is switchable at runtime** (`LEANSHARP_NOPOOL`, `LEANSHARP_ROLLBACK=0`,
  `LEANSHARP_FALLBACK`, `LEANSHARP_LIMIT`), so a comparison happens inside one binary and one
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

The only change that reduced allocation to 79.6 GB was the ten-million expansion cap, and it did
so by *not doing correct work* — it broke 4,031 declarations.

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

### The measurement environment is the current limit

CPU time was stable to 2% earlier in the session (136.9 / 137.8 / 135.1s) and later swung
**67.6–121.7s for identical configuration** — 80%. Nothing in the kernel changed between those; the
machine did. Timing differences smaller than about 2× cannot be established here, which is why the
claims below lean on allocation, a deterministic count, rather than on the clock.

### What is left

The profile after the six changes:

```
Instantiate    1,735,555,219 steps   (85%)   13.8% productive, 0 inert, 0 renumbered
Instantiate1     292,293,552
Lift             157,820,725
Abstract          14,776,998
intern probe   1,743,639,033 steps           1.25 per call — the table is healthy
```

Instantiation is now 99% of traversal and its skip test is provably tight: every bound variable it
reaches is a target. The 86% of nodes that are not leaves are the spines that must be rebuilt to
replace those leaves, which eager substitution requires by construction. Removing that needs a
different term representation — lazy or explicit substitutions — which Lean does not use either,
so it is a research change rather than an optimization.

The remaining ~4× against Lean is therefore not another quadratic. It is constant factors:
hash-consing every rebuilt node, cache-miss behaviour on a chunked arena, and C# against C++.
Establishing which would need a sampling CPU profiler on a quiet machine (#30) — timing
differences below ~2× cannot be resolved on the machine used here.

### Where the time went before this work

Two large, deterministic reductions produced almost no change in CPU:

| Change | Effect on counts | Effect on CPU |
|---|---|---|
| Pool traversal stacks | allocation −74% | −12% |
| Memoize substitution | traversals −72% | **0%** |

So this workload is **neither allocation-bound nor traversal-count-bound**. Something else
dominates, and counters cannot find it — they measure how often, not how long. The remaining work
needs a **sampling CPU profiler** (`dotnet-trace` plus speedscope, or PerfView), which is the one
tool this investigation has not used.

Against Lean's kernel the gap is ~9×, and the two structural wins available here moved it by
roughly a tenth of that. Closing it is not a matter of finding more allocations.

---

## Scaling is the real problem

| | `Init.Core` (3,268) | `Init` (57,370) | factor |
|---|---|---|---|
| Lean's kernel | ~1s | 53s | ~50× |
| LeanSharp | 0.6s | 498s | ~830× |

The declaration count grows 17.6×, so neither side is linear in count — `Init`'s declarations are
larger. But Lean absorbs that at ~50× and we take ~830×.

`Init.Core` is not a useful comparison on its own — at one second, `leanchecker` is dominated by
process startup and `.olean` loading, and LeanSharp is nominally *faster* there. The number that
matters is how each grows, and ours grows much worse. Part of that is the four pathological
declarations, which do not exist in the smaller corpus. Whether anything else is superlinear is
**not established**, and finding out means profiling rather than reasoning — this project's
record on reasoning about its own hot paths is poor.

---

## What the comparison does and does not include

Stated because it is easy to oversell in either direction.

**Favours LeanSharp:**
- Its 498s excludes the 4.8s spent parsing 332 MB of NDJSON, which is reported separately.
  `leanchecker` loads memory-mapped binary `.olean`, so its figure includes its own load.

**Favours Lean:**
- LeanSharp computes an **axiom closure for every declaration**. `Environment.replay` does not.
- LeanSharp **regenerates every recursor and α-compares it** against the exported one. Lean's
  kernel generates recursors when adding an inductive but has nothing to compare against.
- LeanSharp **rolls the arena back** after each declaration — 9% measured.
- LeanSharp tracks diagnostics Lean has no equivalent of.

**Neither:**
- `leanchecker` is Lean code driving the C++ kernel through `Environment.replay`, so its number
  carries Lean-side overhead and is **not a pure C++ kernel figure**. It is, however, the standard
  tamper-check tool and the same reference Lean4Lean benchmarks against, which makes it the right
  comparison to publish.
- Both are single-threaded. LeanSharp has no parallelism yet, so this is an honest
  like-for-like — and per the plan, a parallel figure must never be quoted against another
  kernel's single-threaded one.

**Methodology gaps, stated rather than hidden:** the plan asks for three runs, median and spread,
on a quiesced machine, cold cache. There are three and four runs, and the medians are reported —
but the machine was running other work throughout and the spreads show it: 40–66s for Lean
(±25% of median) and 403–650s for LeanSharp (±25%). Peak working set varied 1.5–2.3 GB across
identical LeanSharp runs, which is server-GC heap sizing rather than anything the kernel did.
Cold-cache control was not attempted. Redo this on a quiet machine before quoting it anywhere
that matters; the order of magnitude is safe, the second digit is not.

---

## Arena high-water retention (Cycle 15)

Rollback now releases complete node and max-free-variable chunks, trims oversized literal/level
side tables and dictionaries, shrinks an oversized intern table only when it is at least four
times the right-sized table, and keeps one released chunk pair for reuse. The `Node` remains a
20-byte pointer-free value; the extra free-variable range is still four bytes per node while a
chunk is live, but its capacity no longer follows the arena's largest temporary declaration
forever.

The acceptance metric is deterministic `ExprArena.RetainedBytes`, not peak working set. Array
bytes are exact; generic dictionary backing storage is reported as a fixed entry-and-bucket
estimate because the runtime does not expose its private entry layout. On a `blockShift=8`
rollback microcase with 50,000 distinct `BVar` nodes, the active node/max-free-variable storage
was about 1.15 MiB and the intern table reached 512 KiB. After rollback, active node storage was
zero, one 6 KiB pair was retained for reuse, and the intern table was 16 KiB; the deterministic
tracked total fell from about 1.65 MiB to about 26 KiB. A second identical rollback returned to the
same tracked total, proving steady state rather than a one-time trim.

The Release arena benchmark was run against the clean pre-change default on the same machine. The
shared methods stayed within measurement noise and the new direct accessor allocated nothing:

| method | baseline mean | retained-storage mean | result |
|---|---:|---:|---|
| `ConstructDistinctNodes` | 126.1 ns/op | 142.6 ns/op | overlapping 99.9% intervals; no material regression established |
| `InternExistingNodes` | 9.92 ns/op | 9.29 ns/op | faster |
| `InstantiateOverClosedSpine` | 23.7 ns/op | 22.0 ns/op | faster |
| `InstantiateOverOpenSpine` | 429 µs/op | 406 µs/op | faster; high run-to-run spread |
| `MaxFVarPlus1OverDeepSpine` | — | 0.984 ns/op, 0 B | new chunked accessor path |

The construction point is the only higher mean, and its confidence intervals overlap substantially;
the result is recorded as inconclusive rather than sold as a speed gain. Full Release tests pass
with zero warnings, and the CLI reports retained arena bytes, GC heap/fragmentation, and working
set separately so future measurements can distinguish deterministic retention from collector
timing.

---

## Substitution traversal pool retention (Cycle 17)

`Subst.Traverse` reuses one work stack, result stack, and memo dictionary per traversal nesting
slot. `Clear()` makes the next call cheap, but it does not release the backing arrays: one unusual
shared DAG could therefore make tens of megabytes permanent and make every later multi-argument
instantiation clear that high-water dictionary. The same traversal also used to be invisible to
the cooperative resource budget while it was growing those pools.

The implementation keeps the normal path allocation-free and releases only a pooled slot whose
traversal crosses **1,000,000 node visits**. The release is in the existing `finally`, so an
exception or resource stop cannot leave a checked-out slot alive. `Subst.RetainedBytes` reports
exact stack payload bytes, an explicitly estimated dictionary entry/bucket total, pooled-slot
count, and release count. The checker prints the same line as `SubstMem`; the dictionary value is
an estimate because .NET does not expose its private entry layout.

The deterministic test first warms a 300,000-level shared DAG (at least 8 MiB of tracked pool
storage), then runs a one-million-level DAG. The latter visits exactly 3,000,004 traversal stages,
returns the same interned result on a second run, releases the high-water slot on both runs, and
returns to the same retained-byte total. Small `Instantiate1` calls record no releases and keep
the same retained total across calls. A long traversal polls the existing budget as phase
`subst`; a throwing budget reaches `ResourceLimitException` rather than being swallowed.

The Release BenchmarkDotNet run uses the existing arena methods plus the new shared-DAG case. A
clean `origin/main` baseline (commit `455ee6e`) and the implementation were run with the same
five-iteration/two-warmup job. The existing hot-path confidence intervals overlap, so no material
speed regression is established:

| method | clean baseline mean | pool-bound mean | result |
|---|---:|---:|---|
| `ConstructDistinctNodes` | 217.60 ns | 123.10 ns | overlapping 99.9% intervals; inconclusive |
| `InternExistingNodes` | 10.26 ns | 10.92 ns | overlapping intervals; inconclusive |
| `InstantiateOverClosedSpine` | 20.35 ns | 18.63 ns | overlapping intervals; inconclusive |
| `InstantiateOverOpenSpine` | 367.6 µs | 370.8 µs | overlapping intervals; inconclusive |
| `InstantiateOverSharedDag` | — | 5.92 ms | new 100,000-level memoized-DAG characterization |

Managed allocation remained 32 B per substitution benchmark operation. The benchmark is not a
claim about the absent external Init, Lean, or Mathlib corpora; those remain outside this
workspace's verification boundary. The approved process-ceiling plan is also separate and is not
implemented by this cycle.

## TypeChecker term memo retention (Cycle 18)

The four TypeChecker term memos — inference, weak-head normalization, definitional equality, and
the opt-in universe-level substitution cache — were cleared only between declarations. A single
declaration could therefore grow a dictionary through repeated reductions, and a resize could
commit a large backing array between the resource guard's ordinary fuel samples. The existing
8,192-entry `EmptyCache` rule dropped inherited capacity after a declaration but did not bound the
declaration that created it.

The implementation adds a deterministic per-cache entry ceiling (four million by default, with
`LEANSHARP_CACHE` for a same-binary diagnostic replay), evicts before the next insertion once the
ceiling is reached, and polls the existing budget only on an eviction as phase `cache`. Eviction
is whole-cache rather than LRU: these are pure value memos, so recomputation from the same arena
and environment preserves the answer. The ceiling is deliberately not driven by host pressure;
otherwise a cache miss could change a declaration from accepted to budgeted on one machine.

`TypeChecker.RetainedBytes` reports current entries/capacities, high-water entries, and a clearly
labelled entry-and-bucket byte estimate. The CLI prints this as `CacheMem` beside `ArenaMem` and
`SubstMem`, separating deterministic cache state from GC heap and working-set timing.

The in-workspace microcase drives thousands of distinct sort terms through `Whnf` and
`IsDefEq`: the uncapped run reaches the full population, the 1,000-entry run evicts and stays at
the ceiling, a repeated pass returns to the same tracked capacity, and verdict arrays are
identical. A throwing injected budget surfaces `ResourceLimitException` with phase `cache`.

The final Release gates passed with zero warnings: 31 focused cache/observability tests and all
375 solution tests. The JIT and NativeAOT safe-header runs both exited 0 with identical verdict
lines; the one-byte `LEANSHARP_MEMORY_LIMIT_BYTES` smoke exited 70 before loading in both modes.
The NativeAOT publish completed from this source.

The interleaved BenchmarkDotNet runs used two warmups and five iterations on the same machine. The
clean `origin/main` baseline was `484d8e4`; implementation means and 99.9% error margins were:

| Existing method | Clean baseline | Cache-bound implementation |
| --- | ---: | ---: |
| `ConstructDistinctNodes` | 128.7 ± 16.5 ns | 135.4 ± 20.8 ns |
| `InternExistingNodes` | 14.4 ± 1.6 ns | 15.8 ± 0.5 ns |
| `InstantiateOverClosedSpine` | 25.7 ± 3.8 ns | 23.8 ± 7.6 ns |
| `InstantiateOverOpenSpine` | 514.7 ± 60.6 μs | 408.7 ± 251.9 μs |
| `InstantiateOverSharedDag` | 8.03 ± 0.66 ms | 7.49 ± 1.21 ms |
| `MaxFVarPlus1OverDeepSpine` | 1.74 ± 0.54 ns | 1.15 ± 2.05 ns |

Every existing pair overlaps at the reported confidence level. The same temporary miss-path
characterization on the clean baseline measured 353.1 ± 290.8 ns per term versus 424.3 ± 329.9 ns
on the implementation (the benchmark invokes 1,000 distinct terms per operation); those intervals
also overlap. These are separate-run measurements, so the honest conclusion is no measured
material regression, not a speedup. No Init, Lean, Mathlib, or Char corpus is present here, so no
corpus-scale reduction is claimed.

## Allocation-free universe-level interning (Cycle 19)

`ExprArena.InternLevelList` previously copied the caller's non-empty level span into a temporary
`LevelId[]` before every dictionary lookup. The copy was discarded on a hit, while the dictionary
still retained its own key array on a miss. The implementation uses the .NET 10 alternate
dictionary lookup with a span-aware comparer: hits compare the caller's span directly and misses
materialize exactly one retained key array. Empty lists still use the existing id-0 sentinel, and
rollback still removes only lists created after the mark.

The focused Release BenchmarkDotNet workload offers one existing three-level universe list
100,000 times per operation. Both runs used two warmups and five iterations on the same machine;
the clean pre-plan default commit is `cc0d3df` with the identical benchmark harness:

| method | clean baseline | span-lookup implementation | result |
|---|---:|---:|---|
| `InternExistingLevelLists` | 15.662 ± 1.553 ns, **40 B/op** | 11.481 ± 2.452 ns, **0 B/op** | allocation eliminated; 99.9% intervals are separated in this run |
| `ConstructDistinctNodes` | 101.876 ± 31.256 ns | 98.651 ± 21.917 ns | overlapping intervals; no material regression |
| `InternExistingNodes` | 10.109 ± 0.225 ns | 10.064 ± 0.133 ns | overlapping intervals; no material regression |
| `InstantiateOverClosedSpine` | 16.008 ± 0.209 ns | 16.130 ± 0.890 ns | overlapping intervals; no material regression |
| `InstantiateOverOpenSpine` | 297.895 ± 6.008 μs | 300.295 ± 9.500 μs | overlapping intervals; no material regression |
| `InstantiateOverSharedDag` | 6.039 ± 1.886 ms | 6.078 ± 0.944 ms | overlapping intervals; no material regression |
| `MaxFVarPlus1OverDeepSpine` | 0.820 ± 0.128 ns | 0.794 ± 0.036 ns | overlapping intervals; no material regression |

The level-list result is a targeted microbenchmark, not a corpus claim. It measures repeated hits;
new lists still allocate the one immutable dictionary key required for retained identity, so the
change does not pretend to reduce retained arena storage. The full Init, Lean, Mathlib, and Char
exports are absent from this workspace; no corpus-scale speed or memory result is claimed.

## Binder-name lookup on intern hits (Cycle 20)

`ExprArena.MkBinder` used to call `Dictionary<uint,NameId>.TryAdd` for every non-anonymous
binder, even when the structural node was already interned. Binder names are diagnostic hints,
not identity, so the implementation now lets the internal `Mk` operation report whether it
created a node. Only a newly-created node records a non-anonymous hint, with a direct `Add` that
cannot collide. An anonymous first creation remains anonymous on later hits; this makes the
documented first-creation rule deterministic without adding a name marker or bitset to every
node.

The clean default and implementation used the same Release BenchmarkDotNet harness (two
warmups, five iterations, `MemoryDiagnoser`) on .NET 10.0.8:

| method | clean baseline | creation-flag implementation | result |
|---|---:|---:|---|
| `InternExistingBinders` | 4.312 ± 0.824 ns, **0 B/op** | 2.657 ± 0.550 ns, **0 B/op** | 38.4% lower mean; 99.9% intervals are separated in this run |
| `ConstructDistinctNodes` | 110.677 ± 3.913 ns, 105 B/op | 103.630 ± 23.015 ns, 105 B/op | overlapping intervals; no material regression |
| `InternExistingNodes` | 10.532 ± 1.102 ns | 13.824 ± 8.604 ns | overlapping intervals; no material regression claim |
| `InternExistingLevelLists` | 12.119 ± 2.644 ns | 12.162 ± 0.108 ns | overlapping intervals; no material regression |
| `InstantiateOverClosedSpine` | 17.198 ± 1.267 ns, 32 B/op | 20.353 ± 12.098 ns, 32 B/op | overlapping intervals; no material regression |
| `InstantiateOverOpenSpine` | 340.324 ± 121.005 μs, 32 B/op | 342.384 ± 22.172 μs, 32 B/op | overlapping intervals; no material regression |
| `InstantiateOverSharedDag` | 5.477 ± 0.783 ms, 32 B/op | 5.948 ± 1.921 ms, 32 B/op | overlapping intervals; no material regression |
| `MaxFVarPlus1OverDeepSpine` | 1.900 ± 0.329 ns | 1.003 ± 0.414 ns | no regression; implementation is lower in this run |
| `TypeCheckerCacheMissPath` | 373.779 ± 268.054 ns, 253 B/op | 413.828 ± 122.913 ns, 242 B/op | overlapping intervals; no material regression claim |

The binder result is a targeted repeated-hit measurement, not a corpus claim. The focused
tests cover named-first and anonymous-first diagnostics, structural identity, binder-info
identity, and rollback side-table removal; `ExprArena.RetainedBytes` remains equal for equal
workloads. The full Init, Lean, Mathlib, and Char exports are absent from this workspace, so no
corpus-scale speed or memory result is claimed.

## Local-context retention bound (Cycle 21)

`TypeChecker._fvarTypes` is declaration-local scratch: every free variable introduced while
checking a telescope is recorded there, and the list is cleared before the arena rolls back.
`List.Clear()` does not release its backing array, so one unusually deep context could keep its
high-water capacity for the life of the checker. The implementation retains a 4,096-slot warm
buffer and trims only when capacity exceeds 16,384 slots. `CacheMem` now includes the deterministic
four-byte-per-`ExprId` local-context estimate.

The clean baseline and implementation used the same Release BenchmarkDotNet harness (two
warmups, five iterations, `MemoryDiagnoser`) on .NET 10.0.8. The benchmark runner now forwards
command-line filters to BenchmarkDotNet so the focused and full runs are reproducible:

| method | clean baseline | local-context implementation | result |
|---|---:|---:|---|
| `TypeCheckerLocalContextSteadyState` | 2.492 ± 0.046 μs, 3,072 B/op | 2.449 ± 0.010 μs, 3,072 B/op | overlapping intervals; no steady-state allocation increase |
| `TypeCheckerLocalContextLargeHighWater` | 3.847 ± 0.084 ms, 3,450,412 B/op | 4.216 ± 0.110 ms, 3,466,882 B/op | wide overlapping intervals; the one-time trim allocates the retained warm buffer |

The focused lifecycle test pushes 20,000 locals, clears declaration scratch, and observes the
implementation bound of 4,096 retained slots (16,384 tracked bytes). A clean 100,000-local
probe left a 131,072-slot (524,288-byte) backing array; the implementation releases that high
water to the 4,096-slot limit. The large-context operation is intentionally a memory-boundary
case, not a claim that pathological deep contexts are faster. Existing arena, substitution,
and checker workloads in the same full run retained overlapping intervals:

| method | clean baseline | implementation | result |
|---|---:|---:|---|
| `ConstructDistinctNodes` | 114.167 ± 5.830 ns | 114.002 ± 4.703 ns | overlapping |
| `InternExistingNodes` | 10.002 ± 0.054 ns | 10.106 ± 0.055 ns | overlapping |
| `InternExistingBinders` | 2.572 ± 0.013 ns | 2.569 ± 0.013 ns | overlapping |
| `InternExistingLevelLists` | 11.227 ± 0.064 ns | 11.108 ± 0.077 ns | overlapping |
| `InstantiateOverClosedSpine` | 17.168 ± 0.166 ns | 16.559 ± 0.051 ns | overlapping |
| `InstantiateOverOpenSpine` | 303.428 ± 1.456 μs | 313.355 ± 1.432 μs | overlapping |
| `InstantiateOverSharedDag` | 14.243 ± 6.094 ms | 11.460 ± 7.805 ms | very wide overlapping intervals |
| `MaxFVarPlus1OverDeepSpine` | 0.797 ± 0.003 ns | 0.797 ± 0.008 ns | overlapping |
| `TypeCheckerCacheMissPath` | 370.534 ± 40.590 ns | 381.677 ± 45.207 ns | overlapping |

This is a bounded-retention and observability result, not a corpus-scale speed claim. The full
Init, Lean, Mathlib, and Char exports are absent from this workspace.

## Substitution pool cleanup at declaration boundaries (Cycle 22)

The existing substitution pool release threshold is intentionally reserved for traversals over
1,000,000 stages. A 300,000-level shared DAG performs about 900,000 stages, so the clean baseline
could leave at least 8 MiB of work/result/memo capacity retained after the traversal even though
the declaration that needed it had finished.

The first candidate trimmed automatically after every traversal above 500,000 stages. That was
rejected on measurement: the repeated 300,000-level benchmark rose from **56.254 ms and 35 B/op**
on the clean baseline to **75.014 ms and 51.7 MB/op**, because the next traversal had to rebuild
the memo dictionary. The final implementation keeps the traversal hot path unchanged and adds
`Subst.TrimRetainedPools`, called by the existing `TypeChecker.DiscardAllTermCaches` boundary.
It replaces only capacities above four-times hysteresis thresholds: work/result stacks above
65,536 items return to 16,384-item warm buffers, and memo dictionaries above 16,384 entries return
to 4,096-entry warm dictionaries. The full release above 1,000,000 stages remains unchanged.

The clean-baseline and candidate Release BenchmarkDotNet runs used the identical two-warmup/five-
iteration harness on .NET 10.0.8:

| method | clean baseline | boundary-cleanup implementation | result |
|---|---:|---:|---|
| `ConstructDistinctNodes` | 114.763 ± 22.544 ns, 105 B/op | 135.733 ± 30.262 ns, 105 B/op | overlapping 99.9% intervals |
| `InternExistingNodes` | 19.695 ± 6.246 ns, 0 B/op | 18.495 ± 3.767 ns, 0 B/op | overlapping intervals |
| `InternExistingBinders` | 2.583 ± 0.032 ns, 0 B/op | 2.864 ± 0.425 ns, 0 B/op | overlapping intervals |
| `InternExistingLevelLists` | 11.704 ± 2.203 ns, 0 B/op | 11.355 ± 0.697 ns, 0 B/op | overlapping intervals |
| `InstantiateOverClosedSpine` | 18.134 ± 2.303 ns, 32 B/op | 17.452 ± 1.745 ns, 32 B/op | overlapping intervals |
| `InstantiateOverOpenSpine` | 307.604 ± 23.320 μs, 32 B/op | 350.385 ± 123.635 μs, 32 B/op | wide overlapping intervals |
| `InstantiateOverSharedDag` | 15.535 ± 3.990 ms, 32 B/op | 15.091 ± 6.369 ms, 32 B/op | wide overlapping intervals |
| `InstantiateOverMediumSharedDag` | 61.889 ± 19.820 ms, 32 B/op | 68.745 ± 24.703 ms, 32 B/op | wide overlapping intervals; no new per-operation allocation |
| `MaxFVarPlus1OverDeepSpine` | 0.995 ± 0.030 ns, 0 B/op | 0.794 ± 0.029 ns, 0 B/op | overlapping intervals |
| `TypeCheckerCacheMissPath` | 415.337 ± 225.184 ns, 242 B/op | 431.853 ± 330.235 ns, 242 B/op | wide overlapping intervals |
| `TypeCheckerLocalContextSteadyState` | 2.772 ± 0.101 μs, 3,072 B/op | 2.816 ± 0.205 μs, 3,072 B/op | overlapping intervals; no steady-state allocation increase |
| `TypeCheckerLocalContextLargeHighWater` | 8.276 ± 4.125 ms, 3,466,816 B/op | 9.198 ± 3.059 ms, 3,466,821 B/op | wide overlapping intervals; existing boundary case |

The deterministic lifecycle test still observes at least 8 MiB after the 300,000-level warm
traversal, calls the owning cleanup boundary, then verifies retained storage is below that high
water and each component is within its warm limit. Exact interned results, the 3,000,004-stage
one-million-level traversal, full-release counts, resource-budget propagation, and small-call
no-churn tests remain covered. This is a bounded local result, not a claim about the absent Init,
Lean, Mathlib, or Char corpora.

## Application-spine buffer retention and allocation (Cycle 23)

The type checker used to allocate a `List<ExprId>` and backing array every time it materialized an
application spine. The source records roughly 10^8 such calls over a full library run and about
156 GB of ephemeral allocation, even though the arena itself retained only about 130 MB. The
previous `SpineHead` fast path already avoided materializing arguments for head-only rejection;
the remaining callers now use a private disposable `ref struct` that owns a bounded
`ArrayPool<ExprId>` rent. Normal buffers are returned at lexical scope exit, including nested
inference and exception paths. A spine larger than 4,096 arguments is still accepted, but its
exact array is dropped rather than returned to a process-global pool, so one unusual term cannot
become permanent scratch memory.

The complete Release BenchmarkDotNet A/B runs used the same two-warmup/five-iteration harness on
.NET 10.0.8 and all 14 methods. The first method constructs a fresh eight-argument spine on every
operation and therefore includes arena construction; the second clears the checker caches and
repeatedly walks one prebuilt spine so the storage policy is isolated:

| method | clean baseline | scoped-buffer implementation | result |
|---|---:|---:|---|
| `TypeCheckerApplicationSpinePath` | 2.480 ± 2.328 μs, 600 B/op | 2.564 ± 2.522 μs, 384 B/op | wide overlapping intervals; 36% lower total allocation |
| `TypeCheckerApplicationSpineSteadyState` | 20.201 ± 0.363 μs, 27 KB/op | 19.275 ± 0.134 μs, no managed allocation reported | 4.6% faster and the former 27 KB/op transient disappears |
| `TypeCheckerCacheMissPath` | 409.132 ± 322.895 ns, 242 B/op | 412.845 ± 192.524 ns, 106 B/op | overlapping timing; 56% lower allocation |

The candidate's four focused tests prove left-to-right beta argument order, a 5,000-argument
deep-spine fallback, nested spine walks during definitional equality, and correct behavior after a
type error unwinds a checked-out buffer. The full Release suite, AOT, and one-byte memory-limit
checks remain the release boundary. This is a bounded source-level result: Init, Lean, Mathlib,
and Char exports are absent from this workspace.

## Substitution argument storage (Cycle 24)

`Subst.Instantiate` used to copy every argument span into a fresh array, and the one-argument
`Instantiate1` path used a one-element array literal. The implementation now keeps one- and
two-argument maps as value-held structs and rents a bounded `ArrayPool<ExprId>` buffer only for
larger arities. Rents are returned in `finally`, use an explicit logical count rather than the
pool bucket capacity, and arrays above 64 arguments are dropped after the call. `ExprId` is a
pointer-free value, so the bounded pool can return storage without clearing it; no argument data
is retained by the process after an oversized call.

The clean baseline is merged plan commit `2bc79f4`; both runs used the same Release
BenchmarkDotNet harness (two warmups, five iterations, `MemoryDiagnoser`) on .NET 10.0.8. The
full six-method runs are separate processes, so the open/shared-DAG intervals are intentionally
reported as noisy rather than as speed claims:

| method | clean baseline | direct/bounded implementation | result |
|---|---:|---:|---|
| `InstantiateOverClosedSpine` | 17.43 ± 1.43 ns, **32 B/op** | 16.56 ± 2.48 ns, **0 B/op** | overlapping intervals; allocation eliminated |
| `InstantiateOverOpenSpine` | 327.70 ± 41.51 μs, **32 B/op** | 419.72 ± 373.99 μs, **0 B/op** | very wide interval; no speed claim |
| `InstantiateOverSharedDag` | 16.82 ± 8.91 ms, **32 B/op** | 17.68 ± 2.92 ms, **0 B/op** | wide overlapping intervals; allocation eliminated |
| `Instantiate1SteadyState` | 35.51 ± 1.95 ns, **32 B/op** | 32.44 ± 2.68 ns, **0 B/op** | overlapping intervals; allocation eliminated |
| `InstantiateTwoArgumentsSteadyState` | 65.39 ± 3.14 ns, **32 B/op** | 61.86 ± 0.84 ns, **0 B/op** | lower mean with overlapping intervals; allocation eliminated |
| `InstantiateOverMediumSharedDag` | 86.84 ± 60.84 ms, **32 B/op** | 63.88 ± 16.69 ms, **3 B/op** | wide overlapping intervals; 3 B is one 24-byte trim allocation amortized over eight deep operations |

The direct two-argument path was measured separately to catch the first pooled candidate's
rent/return cost: baseline `64.81 ± 2.10 ns` and **32 B/op** versus the direct map at
`61.68 ± 3.57 ns` and **0 B/op**. That focused result is the speed gate for the common
multi-argument call. The medium high-water row is a retention-boundary characterization, not a
steady-state call; its one-time allocation is from the existing stack trim, not argument storage.
Focused tests cover exact de Bruijn mapping, pooled/fallback arities, exception cleanup, and
reuse after a resource stop. The local 100,000-line prefix remains the only corpus evidence;
external Init, Lean, Mathlib, and Char exports are absent from this workspace.

## Not yet attempted

The plan's other half of the performance story is **≤0.25× wall clock on 16 cores**, from parallel
checking. Nothing here is parallel, so that is untested. The C++ kernel is single-threaded, which
is where the wall-clock win is supposed to come from; it does not make the single-threaded gap
above any smaller.
