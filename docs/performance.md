# Speed, against Lean's own kernel

The plan's target: **≤1.5× the C++ kernel single-threaded**, with the C++ kernel at 1.0× and
Lean4Lean at 1.2–1.5× as reference points.

**We are roughly 9× slower.** That is far off, and roughly half of it is four declarations.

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

### Where the time actually goes is still unknown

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

## Not yet attempted

The plan's other half of the performance story is **≤0.25× wall clock on 16 cores**, from parallel
checking. Nothing here is parallel, so that is untested. The C++ kernel is single-threaded, which
is where the wall-clock win is supposed to come from; it does not make the single-threaded gap
above any smaller.
