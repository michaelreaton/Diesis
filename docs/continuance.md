# Continuance plan

> **Archived snapshot.** This file preserves the 2026-07-31 baseline and is not the current
> execution plan. The canonical, actively updated plan and project-memory page is
> [`docs/wiki/continuance.html`](wiki/continuance.html) (`LS-CONTINUANCE-001`).

Where this stands and what to do next, written to be picked up cold. Everything below is
measured unless it says otherwise.

---

## 1. State

`main` at `0ec7401`. Everything described here is merged. 257 tests, zero warnings, zero
suppressions — warnings are errors and a script gate forbids suppressions, so a clean build is a
real claim rather than a habit.

**Both available corpora check completely, with stock defaults and no environment overrides.**

| | `Init` | `Lean` (includes `Std`) |
|---|---|---|
| declarations | 57,977 | 163,396 |
| **checked** | **57,351** | **160,562** |
| assumed (axioms, quotients, trusted families) | 19 | 607 |
| **failed** | **0** | **0** |
| **budget exceeded** | **0** | **0** |
| **exit code** | **0** | **0** |
| inductives | 614 | 2,778 |
| recursors generated identically | 592 | 2,672 |
| recursors differing | 22 — **all 22 definitionally equal** | 106 — **all 106 definitionally equal** |
| K-flag disagreements | **0** | **0** |
| peak working set | ~1.0 GB | ~2.2 GB |
| CPU | 107s | 266s |

Arena growth is **0.0×** past what was loaded on both — the footprint is the size of the export,
not a multiple of the work. That is what makes a corpus this size runnable at all.

Everything from `Init` and `Lean` is exported from the same toolchain,
`leanprover/lean4:v4.33.0-rc1`, githash `62eed1db`. **That is the newest Lean release** — there is
no 4.33 final and no 4.34; the "latest stable" `v4.32.2` is a patch on the older 4.32 line. Mathlib
pins the identical toolchain, so all three corpora are directly comparable and no re-export is
pending.

### Reproduce

```bash
dotnet build src/LeanSharp.Cli -c Release
./src/LeanSharp.Cli/bin/Release/net10.0/leansharp.exe --check-export <export.ndjson>
```

| Switch | Does |
|---|---|
| `--show <export> <Name>...` | prints what the export says about constants, without checking |
| `LEANSHARP_TRACE=<Name>` | explains one declaration's failure, then stops. Turns rollback off. **Only fires for `TypeCheckException`, not budget exhaustion** |
| `LEANSHARP_LIMIT=<n>` | stop after n declarations |
| `LEANSHARP_SLOW=<ms>` | name declarations slower than this. Default 1,000 |
| `LEANSHARP_FUEL=<n>` | per-declaration logical-step budget, default 350,000,000 |
| `LEANSHARP_WORK=<n>` | per-declaration traversal cap, default 32,000,000,000 |
| `LEANSHARP_TARGET_FUEL=<n>` | override logical-step budget only for `LEANSHARP_STOP` target |
| `LEANSHARP_EXPAND=<n>` | numeral rewrites per declaration, default 65,536 |
| `LEANSHARP_CHAIN=<n>` | successor-run fold limit, default 262,144 |
| `LEANSHARP_FALLBACK=<n>` | normalize-both-sides depth, default 4. `0` disables |
| `LEANSHARP_ROLLBACK=0` | keeps reduction debris (see §4) |
| `LEANSHARP_CROSSCHECK=1` | second pass with the naive kernel |

### Resource safety (current)

Every CLI mode that reads an export (`--check-export`, `--show`, and
`--show-inductive-block`) performs a memory admission check before loading it. The default policy
keeps the larger of 2 GiB or one quarter of the host's memory available as reserve and caps the
process at the smaller of 8 GiB, one quarter of total memory, or the current available headroom. A file is
admitted only when a conservative 3x expansion estimate fits that headroom, and a larger file is
rejected before arena growth. `LEANSHARP_MEMORY_LIMIT_BYTES` may lower
the computed process limit for a smoke or diagnostic run; it cannot raise it or sit below current
process memory.

The loader checks every record through a 256-record sampler and also checks every 64 MiB of UTF-8
input. A single NDJSON record is capped at 64 MiB, and the pooled line buffer plus temporary
forward-reference maps are released at the load boundary. The expression arena samples the same
budget every 4,096 appends, while the type checker checks every 256 logical progress units. The
sampler reuses one process handle rather than opening one per check and reads a fresh native
process-memory counter on every sample; it does not rely on the cached <code>Process</code>
snapshot. Windows also assigns the
process to a Job Object with the same committed-memory ceiling and kill-on-close protection; this
is final containment if cooperative code cannot return first. Linux reads cgroup v1/v2 limits when
present; macOS and Linux without an OS container use the same conservative cooperative checks. A
resource stop returns exit code `70`, emits a `RESOURCE-LIMIT` line and an `INCOMPLETE` marker with
the phase, progress, current bytes, limit, and reserve. Do not retry by raising the limit; reduce
the export scope or use a host with more headroom.

**Read the observability output before doing anything else.** A run prints a heartbeat every
25,000 declarations. Every budget root and every non-cascade failure is streamed with its
one-based declaration index, so an interrupted run still leaves directly targetable evidence.
Slow declarations stream while they belong to a rolling top 40 by duration; a later, slower
declaration therefore remains visible after the first 40. A healthy corpus is nearly silent; one
in trouble explains itself while it is still running. This exists because a Mathlib run once spent
twelve hours printing three lines and another was killed before its summary.

---

## 2. M3, against its stated criteria

| Criterion | State |
|---|---|
| wall-clock and peak working set tracked | done |
| JIT and NativeAOT builds agree | done — every verdict identical over `Init` |
| **`Init` checks clean** | **done — 0 failed, 0 exhausted, exit 0** |
| **whole `Lean` environment checks clean** | **done — 0 failed, 0 exhausted, exit 0** |
| all of Mathlib checks clean | **exported, not yet checked** — see §3(a) |
| naive kernel agrees on all of Mathlib | not attempted |
| nested inductives | not started (#33) — 35 families still trusted |
| mutual inductives | not started (#22) — 7 families, plus 3 both |
| binary arena + memory-mapped load | not started |
| parallel pass 2 | not started |

---

## 3. What to do next, in order

### (a) Check Mathlib — everything is staged for it

**The export already exists and cost 23 minutes; do not redo it.**

```
C:\ml4\mathlib.ndjson    5.64 GB, 690,186 declarations, 102,753,786 terms
```

`C:\ml4` is a Mathlib checkout with its oleans fetched (`lake exe cache get`, 6.7 GB), pinned to
v4.33.0-rc1. **It lives at a short path deliberately**: under the session scratchpad, Windows
`MAX_PATH` broke 4,386 decompressions with `os error 3`. Moving it fixed that with no re-download.

Regenerate only if the toolchain moves:

```bash
cd /c/ml4 && lake env <scratchpad>/lean4export/.lake/build/bin/lean4export.exe Mathlib > mathlib.ndjson
```

**What happened last time, so it is not repeated.** A first check ran **twelve hours (10.2 h CPU)
and was killed without producing a summary.** It was healthy — 0.96 cores sustained, memory fine —
just enormous, and there was no way to tell whether it was 10% or 90% done. That is what motivated
the heartbeat. Re-run it now and the first heartbeat lands within minutes.

Two things to expect, both from the arithmetic rather than a hunch:

- At ~19M traversal steps/second, **one declaration hitting the 8e9 traversal cap costs ~7 minutes
  of CPU.** If ~87 declarations hit it, that alone is the 10 hours observed. Start with
  `LEANSHARP_WORK=1000000000` for a fast first signal, then decide the right cap from the `SLOW`
  lines rather than from taste.
- The first 75,000 Mathlib declarations measured that decision: 1e9 exhausted two declarations,
  16e9 left only `Rep.instMonoidalCategory._proof_14`, and 32e9 completed the prefix with
  **0 failed, 0 exhausted, exit 0**. But the full run later reached
  `IsEvenlyCovered.toTrivialization_apply`, which exhausted 32e9 after 1,386.5 seconds and
  175,964,168,561 reported traversal steps. Treat 32e9 as a provisional prefix default, not a
  Mathlib-complete value; the next task is to optimize its measured substitution traversal. A
  target-only lower cap cannot shorten this case: the budget is checked at `Burn` boundaries, but
  the pathological work is one `Subst.Traverse` call that must return before the next check.
- Per-traversal memoization for multi-argument instantiation closed that case without changing the
  32e9 gate: `IsEvenlyCovered.toTrivialization_apply` is now **accepted**, and the 125,000 prefix
  completed with **122,046 checked, 436 explicitly assumed, 0 failed, 0 exhausted, exit 0**.
  The run recorded 151,084,858 memo hits and 22,039,954,690 total traversal steps. The active gate
  is the complete 690,186-declaration Mathlib export.
- Adaptive memoization now covers `Instantiate1`, one-argument `Instantiate`, `Lift`, and
  `Abstract` after 4,096 visits, preserving the allocation-free small-term path. The next two
  logical-fuel roots accepted at 102,388,719 and 209,489,519 steps. The measured production
  default was therefore raised to 300,000,000, with 1.43x headroom over that measured maximum.
  Mathlib declaration 229,405 later accepted at 305,949,336 steps, so the current calibrated
  default is 350,000,000 with 1.14x headroom.
- Mathlib is the first corpus to stress **lazy delta and long instance chains**, which is where
  [F-004](conformance-protocol.md) lives. `Lean` is the compiler's own frontend and does not
  exercise that the same way.

### (b) The trusted inductive families (#22, #33)

The original full-corpus inventory contained 45 families admitted on the exporter's word. Pure
mutual support now generates the seven non-nested families; 38 nesting-involved families remain
the explicit trust boundary:

| | | |
|---|---|---|
| **35** | **nested** | `Lean.Syntax`, `Lean.IR.IRType`, `Lean.PersistentHashMap.Node` |
| 7 | mutual, no nesting | `Grind.Arith.Linear.EqCnstr` (7 types) |
| 3 | both | `Grind.Arith.Cutsat.EqCnstr` (12 types) |

Pure mutual is implemented and proven on the two-member `RingIneqCnstr` and seven-member
`EqCnstr` real-export blocks. At the latter stop, 2,667 inductive members were generated, all
2,667 recursor types were either byte-identical (2,185) or definitionally equal (482), and no
pure-mutual family remained in the trusted-reason report. Compiling nested declarations to
auxiliary mutual types is now the next trust-boundary reduction after the active full gate.

The widened dependent-index case is also closed: `Lists.Equiv` initially exposed member-local
index binders whose parameter free variables had not been rebased onto the shared telescope.
After explicit re-threading it accepted at declaration 144,647 with 0 failures/exhaustions;
2,689 recursor types were byte-identical and 666 definitionally equal, with 0 disagreements.

The real-export diagnostic adds one non-negotiable ordering rule: the seven `EqCnstr` recursors and
the two `RingIneqCnstr` recursors are both emitted in permutations of member order. Pair members
with recursors by identity and recursor rules, never by positional zip. Motives follow the shared
`all` family order; minors follow the globally grouped constructor order.

### (c) Performance

The gate was ≤1.5× `leanchecker`; the last measured ratio was ~3.1× on `Init`, before this
session's work. **Re-measure before planning anything** — `Init` CPU has since gone 177s → 107s and
`Lean` 464s → 266s, and the old ratio predates all of it. Compare CPU against CPU: both were
measured with [`scripts/measure.ps1`](../scripts/measure.ps1).

Where the time actually is, from the `Lean` run:

- **95 declarations are 39% of the run.** One declaration,
  `blastUdiv.denote_blastDivSubtractShift_q`, is **3,298,101,166 of 8,962,242,581 traversal steps —
  37% of all work in the corpus.** The second-worst is twelve times smaller. Any average over the
  corpus is mostly a statement about the tail, and halving everything else would cut under a third.
- `Instantiate` is 87% of traversal at 17.65% "productive". **That is not a lever** — the loose-bvar
  skip already exists (`Skip(a, e, depth) => a.LooseBVars(e) <= depth`), and the remainder is the
  spine you must walk to reach the leaves. This was checked; do not re-derive it.
- #30 remains: counters have been exhausted, and the next real step is a **sampling profile** — of
  the one 37% declaration in particular, since it is a single reproducible workload.

### (d) Open findings

- **[F-001](conformance-protocol.md)** — 128 recursors differ from Lean's *syntactically* and all
  128 are definitionally equal. Two caveats recorded there: the judge is this kernel's own
  `IsDefEq`, so #32 is to re-run the comparison through the naive kernel; and **binder annotations
  do not affect definitional equality**, so `IsDefEq` cannot see those 5 cases at all — the number
  to quote for them is 5 unexamined, not 0.
- **F-005** — reduction nests on the machine stack and the fuel budget cannot see it. Fixed. The
  driver runs the check on a 256 MB stack so the kernel's limit binds rather than the OS's.

---

## 4. Traps already paid for

Do not re-learn these.

**All four budgets report as "exceeded their fuel".** Fuel, the traversal cap, the Whnf depth guard
and the numeral guards are distinct limits with one label, and attributing an exhaustion to the
wrong one cost two wasted experiments — **12× the fuel changed nothing, twice**, once with CPU
identical to the decimal. Use `LEANSHARP_WORK` / `_EXPAND` / `_CHAIN` to tell them apart without a
rebuild. **A limit reporting a maximum exactly equal to itself is binding, not guarding** — that is
how `MaxWhnfDepth` was caught at 65,536.

**Decline, do not raise.** Refusing to reduce leaves a stuck term, and two structurally identical
stuck terms are still equal — so the comparison can still succeed. Raising abandons it. Changing
one guard from `throw` to `return false` took `Init` from 12 failures and 4 exhausted to **zero**.
The earlier conclusion that a guard could only make things fail *faster* was wrong for exactly this
reason. But declining is not free: below a threshold it converts undecided pairs into reported
FALSE, so **the number to watch when tuning a guard is the failure count, not the budget count.**

**Set limits from the measured distribution, and check the limit actually fires.** Guessing has
failed every time. A cap on a numeral's *value* cannot work — an accepted declaration expands
27,670,116,110,564,327,423 and resolves at once — the quantity that correlates with cost is the
*run length*. And a limit above anything that ever happens is dead code: `MaxNatChain` at 2^20
returned byte-identical fuel, traversal and chain figures, twice, before the window was measured.

**A rolled-back `ExprId` aliases, it does not dangle.** Ids are reused, so a retained reference
silently becomes a different, well-formed term. **Now enforced (#27):** anything outliving a
declaration holds a `TermRef`, which records the arena's rollback epoch. The rule for new code is a
type, not a paragraph: **never put a bare `ExprId` in a field that outlives a declaration.**

**Debris is concentrated in the declarations that do not finish.** Exempting failures from rollback
to protect their diagnostics is not free: four fuel-exhausted declarations produced 231 million of
237 million surviving nodes.

**A conformance verdict of EXHAUSTED is not FALSE**, and a crash is neither. §1 admits four
answers; "the process died" is not among them.

**Reasoning about which rule is missing has failed every time it was tried** — well over a dozen
hypotheses now, including several stated with confidence, and *every* defect was found by building
a diagnostic instead. Corollaries that each cost real time:

- **A stack trace is a histogram, not a narrative.** Count the frames. The top of the F-005 trace
  was `TryProj` and `TryNatOp`, one occurrence each; the actual cycle was 179,316 frames of
  `Whnf`/`WhnfCore`/`TryIota`. Reading the tail blames the wrong rule.
- **Measure a rate over a known interval.** Differencing CPU snapshots across polls without
  measuring the wall gap produced a confident "starved at 22% of a core" that was simply wrong.
- **Check the binary is the one you built.** `dotnet test` builds `Core` into the *test* output; the
  CLI keeps its own copy and will happily run stale. Two conclusions were drawn from stale binaries.
- **Kill the checker before rebuilding.** A running checker holds the output DLLs and the build
  silently retries and fails. Chain build and run with `&&`, never `;`, or a compile error will run
  the previous binary.

---

## 5. Environment

- Exports live outside the repo. `Init` and `Lean` in the session scratchpad under
  `lean4export/`; Mathlib at `C:\ml4\mathlib.ndjson`.
  ```bash
  cd <scratchpad>/lean4export && lake env ./.lake/build/bin/lean4export.exe Init > init.ndjson
  ```
  `Init` ~332 MB / 13 min. `Lean` 713 MB / 13.5 min. `Mathlib` 5.64 GB / 23 min.
- Toolchains under `~/.elan/toolchains/`. `v4.33.0-rc1` is what everything is measured against, and
  is the newest release. Its `src/lean` has the `.lean` sources but **not** the C++ kernel, so
  questions about Lean's own kernel behaviour need the lean4 GitHub repository.
- **This machine is shared with other long-running work.** Wall clock has drifted 118s→190s for an
  unchanged binary, and a 109-hour job once paged the checker out entirely. **Quote CPU, not wall**,
  and prefer the deterministic step counters over either.

---

## 6. The thesis, unchanged

> Typechecking in Lean is undecidable, so every kernel is a sound underapproximation of the
> declarative judgment, and each one underapproximates differently.

The sharpest evidence is still F-002: an **unsound** large-elimination rule survived a completely
clean 3,268-declaration run and was exposed immediately by a 57,977-declaration one, because
`Int.ofNat` happens to be injective so nothing false was derivable from it.

What this session added is the other half of the same point — that the *strategy*, not just the
rules, decides which underapproximation you get. Four separate budgets each changed which
declarations got a verdict, none of them changed what is true, and one of them (declining rather
than raising) turned sixteen failures into zero without weakening a single rule.

The kernel is the vehicle. The conformance map and the query corpus are the contribution, and
[`conformance-protocol.md`](conformance-protocol.md) has five findings in it.
