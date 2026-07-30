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

## Where the time goes

Nearly half of it is the four declarations from
[F-004](conformance-protocol.md#f-004--the-normalize-both-sides-fallback-buys-5928-declarations-and-costs-4).
Disabling the normalize-both-sides fallback removes them and the run drops from **498s to 266s**.

```
498s   default
266s   with LEANSHARP_FALLBACK=0 (removes the 4, and loses 5,928 other declarations)
────
232s   attributable to 4 declarations out of 57,370
```

That reframes F-004. It was recorded as a conformance finding about four exhausted declarations;
it is also **47% of the wall clock**. Each of the four burns its entire 50-million-step budget
walking a unary `Nat.succ` chain, and 4 × 50M steps is a large fraction of all the work the run
does.

`LEANSHARP_FALLBACK=0` is not a shippable configuration — it loses 5,928 declarations — so 498s
remains the honest headline. But it isolates the cost, and it means the single highest-value
performance item is a correctness question already on the board (#26), not a profiling exercise.

Excluding those four, the bulk of the library is checked at roughly **5×** Lean's kernel.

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
