# Diesis kernel experiment log

See [cumulative progress](submission-progress.md) for direct comparisons
against Diesis 1.1.0 from Round 17 and `79909545` for earlier rounds.
The trial percentages below
use different controls and cannot be added.

## 19 December 2026 · baseline 1eb4000

The [Arena results](https://arena.lean-lang.org/results.json) at revision
`1f5c82b5` put submission `79909545` 14th of 50. Its 1,329,833,224,625
retired instructions would have to fall by more than 26.44% to beat
kefir's 978,198,442,059 at equal correctness. The local V3 kernel is
opt-in. No row below establishes a change in rank.

[Raw paired measurements](experiment-log.csv) include the input,
baseline commit and use. A screen can include instrumentation. Rows
marked `invalid-checker` disabled checks for diagnosis, failed a
soundness test or had a known invalidation error. Exclude them from
performance comparisons.
Rows marked `calibration` compare identical binaries. The
first two rounds and the root retention and Boolean trials use the
[native screen](performance.md#screening-v3-kernel-edits-before-counting-instructions)
on the first 25,000 declarations of the Lean 4.36.0 Mathlib export.
Input SHA-256 is `de0e0f6f37a26c9107a0353cb4c38c337d20acba0c089bf0a79b53fb303c6489`.
Each control checked 24,049, assumed three, failed and declined zero,
and used 6,253,812 fuel. Each completed pair agreed on verdict counts.

Search number and trial name identify a row. Zero warm repeats means a
single cold check. Otherwise entries are medians after one warm-up.
Percentages are trial relative to control, so negative means less.
CPU includes reading, checking and runtime work. Allocation is managed
bytes, not peak memory. Fuel counts selected operations. Hardware
instruction counters were unavailable. Treat small CPU changes on
shared sibling threads as inconclusive. Instrumented trials establish
event counts only. Never add overlapping timing estimates.

## Round 1

| Search and trials | Hypothesis and evidence | Decision |
| --- | --- | --- |
| 1 · dbg1–4, skiptrivial | Of 668,422 conversion calls, 220,637 hit a positive entry. Omitting positive writes costing at most one fuel unit raised fuel 0.92% with CPU +0.02%. | Keep cheap successes. |
| 2 · leafspine, leafgraph | The first edit was outside the graph build. Bypassing open closures for short constant applications with leaf arguments in V3 cut fuel 1.28% but raised allocation 4.88% and CPU 0.25%. | Reject the active bypass. |
| 3 · inference counters | Independent recount found 1,940,864 immediate matches in 2,214,679 constant-path argument checks. Of 273,815 misses, 201,170 reached conversion. Trimming captures exposed 51,106 repeat keys among 1,135,278 closure misses, against 1,696 with exact environments. | Diagnostic only. Use raw counters because the timer formatter also printed some counts as durations. |
| 4 · counts, counts2, appfront | One- and two-argument front caches hit 67% and 53% respectively. Fuel stayed flat and CPU rose 0.34%. | A hit still costs a probe. Drop this layout. |
| 4 · groupfirst, groupfirst2, combined, combined2 | Reading recent entries first in the older open tables misses V3's graph path. Combined runs also had severe timing drift. | No evidence on graph lookup order. |
| 5 · probe1–5, chain1, wchain, wchainwarm | Following projection aliases raised fuel 0.33%. Saving up to six intermediate weak-head results cut fuel 0.66% and warm CPU 0.23%. | Neither warrants a full run. |
| 6 · base, prof1–3, budget4x | Theorems dominated the timing probes. Changing only the session constant left fuel unchanged. CheckExport derives the effective budget from RunTerms divided by eight. | Inactive trial. See the corrected experiment below. |
| 7 · stats, stats2 | The first probe failed CA2211. The corrected one saw 5,454 equivalence calls, 29,395 level comparisons and 34 splits. It added normalization calls and perturbed fuel. | Diagnostic only. No speed claim. |
| 8 · base0, base1, fieldinferonly | Identical builds differed by +0.006% cold and −0.087% warm. Switching two inductive field checks to inference only saved 0.16% fuel with CPU −0.35%. | Reject. The substitution argument for this shortcut remains unproved. |

### Effective session size

The independent `root` trials use the same V3 benchmark assembly for
both arms. Set `DIESIS_RUN_TERMS` to the number in the trial label.
The control uses 1,048,576. The final pair swapped CPUs. Session counts
verify that the parameter reached the driver.

| Multiple | Sessions | Fuel change | CPU change | Allocation change |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 59 | — | — | — |
| 1.125 | 55 | −0.89% | −0.03% | +0.38% |
| 1.375 | 52 | −4.04% | −0.10% | +9.78% |
| 1.75 | 47 | −4.72% | −1.12% | +10.16% |
| 2 | 46 | −4.94% | −0.67% | +14.70% |
| 4 | 40 | −9.76% | −1.52%, −1.34% | +36.59% |

Keep the default. Extra retained state buys reuse at a substantial
allocation cost. A future trial should discriminate between frequently
reused entries and one-use values and charge for that selection.

## Round 2

| Search and trials | Hypothesis and evidence | Decision |
| --- | --- | --- |
| 9 · diag1–3, timediag, trimdiag, rootdepth1–3, jitonly1–2, jitpush1–2 | Storing depth and a direct root reference saved about 2% cold CPU and 0.07% warm. Splitting EnvLookup alone gave about the same cold effect. | No warm case for storing depth. |
| 9 · trie1–4, triediag, trie4diag, openbit1–2, openbitdiag, final1–3, combo1–3 | A per-parent child hint and an index for multiple children bypassed 62% of binding probes. A wider slot and an extra openness bit added little. Openbit1 actually reran the plain trie after a patch failed. The trie with a split lookup reduced CPU 2.90% and 3.28% cold and 2.08% warm, allocation +0.30% and unchanged fuel. | Candidate for independent instruction measurement. Check child hints on storage reuse. |
| 10 · diag1–5, heads, seen, inferonly, a1, a1warm | Reusing argument values while checking raised forced values from 3.3k to 79k but left fuel almost unchanged and raised warm CPU 1.03%. | The large majority of ordinary evaluation misses have no checked type to share. |
| 10 · b1, b1count, b1warm, b1warm4, bonly4, bclean4, bclean4b, bcleancold | Resuming the binder program after a verified closed prefix reduced slow argument iterations from 866,104 to 120,591 in a counter build. Stripping counters gave −3.06% and −2.50% warm CPU with −1.83% fuel. | Advance a V3-only version with a single bounded scan. |
| 10 · ab2, ab2b, ab2cold | Adding value reuse gave −3.62% and −3.34% warm CPU with identical fuel to the simpler version. | Marginal gain unresolved. Keep the smaller design for confirmation. |
| 11 · piwalk, piwalkwarm, pidiag–6 | Walking Pi bodies with a shared local found direct agreement on just 513 of 19,323 entries. Of 18,807 fallbacks, 12,509 evaluated to identical values. Fuel rose by 464 and cold CPU by 0.71%. Warm timings were unstable. Probe 3 failed to compile with CS1002. | Drop the syntactic walk. The existing interner recognizes agreement after evaluation. |
| 12 · diagA–F, piA, piAwarm, multiA, multiAwarm | Matching expected Pi syntax directly succeeded 57,063 times in 92,538 attempts and saved 0.13% fuel. Adding a bounded walk through multiple compound children saved 0.17% in total. Warm CPU changed −0.12% and −0.68%. | Most matches replace already cheap work. Drop both. |
| 13 · diag1–3, batch1, batch1warm, check1–3, nullwarm, prefixcache, sharedprefix, final1 | Batching binder abstraction and sharing the recursor prefix cut Abstract steps from 1,273,692 to 305,004. All 4,404 differential builds matched. Sequential timings suggest a small gain. Identical builds in the concurrent screen differed by 15.73%. | Retain as an inductive-specific candidate. Check the lifetime of prefix domains across rollback before reuse. |
| 14 · diag1, hitage, timeoc, timepaths | 6.84M open closure requests produced 3.65M narrow agreement walks with just 7.1M steps. Only about 192k of 4.1M exact probes hit. | Most walks stop early. Target the cost of a miss. |
| 14 · sigidx, sigdiag | Indexing by captured values with exact agreement on hits took 26M walk steps, cut fuel 1.93% and raised allocation 4.78% and cold CPU 13.18%. | Full signatures cost more than early exits. |
| 14 · tagidx, preload | An eight-byte tagged index initially failed to compile after a trim type mismatch. After repair, warm CPU rose 14.68%. Preloading the slot raised CPU 4.25%. Both left fuel unchanged under heavy contention. | Advance neither. |
| 15 · diag1–8, pathmemo | 317,053 lazy delta iterations in 118,882 calls. Saving weak-head results on intermediate nodes cut fuel 0.95% and warm CPU 0.61%. | Little reuse. Similar to search 5. |
| 15 · template1, template1d–f, program1, program1d–e, program2, program2cold | Wrapper templates, nested application programs and then captured lambdas cut fuel 0.44%, 0.99% and 1.45%. The last used 1.26% more allocation with CPU −0.78% cold and −1.51% warm. Template probe 1e failed to build. | Keep the mechanism on record. No clear timing win and traversal charges differ. |
| 16 · diag1–9, prof1–3, sess1 | About 77% of newly created closures saw no later hit. The GC paused for 177 ms in one cold run. First timer probe failed with CS0128. | High write volume alone does not establish removable work. |
| 16 · recent16, recent16w, recent16c, gidx1, gidx1w | Wider recent entries changed warm CPU by −0.89% then +0.73%. Sizing the exact index by occupancy gave −0.58%. Fuel stayed flat. | No repeatable win. |
| 16 · noexact, noexact2 | Disabling the exact index failed to build with CS0162 at first. After repair warm CPU fell 2.66% in a noisy pair, but fuel rose 2.29%. | Diagnostic only. Keep exact sharing. |

### Which small input predicts conversion work?

Two private Array.extract proofs at declaration records 22,439 and
22,840 account for 1,343,545 of 6,253,812 fuel on 25k (21.5%). In a
full run, even the two largest declarations together used just 2.7%.
A large gain on that specific pair could be misleading.

I also traced dependencies starting at record 680,000, including
types, bodies and inductive rules, plus the first 5,000 declarations.
I retained declaration order and remapped the referenced names, levels
and expressions. Round-tripping the 25k prefix reproduced every byte.
Selecting 10, 30 or 100 consecutive roots gave 10,749, 21,749 and
50,407 declarations respectively. Diesis accepted all three. The last
two pulled both large Array.extract proofs back in through dependencies.

The first diagnostic grouped comparisons by the heads of neutral
applications, with a single catch-all bucket for other pairs. The
total variation distance in exclusive traversal shares from the
existing eight-worker full run was 14.31% at 10k, 24.87% at 20k,
26.15% at 22,438 and 35.62% at 25k. The three dependency samples
scored 16.40%, 38.25% and 18.57%. Larger inputs need not match
full Mathlib more closely.

I repeated the comparison with a fresh full run, finer buckets and
timers. For each call entering IsDefEqBody, subtract the traversals,
fuel and elapsed ticks of nested bodies. For each metric, normalize
its histogram to a sum of one. The table gives half the sum of
absolute bin differences relative to full Mathlib. Lower is closer.

| One-worker input | Body calls | Traversals | Fuel | Elapsed ticks |
| --- | ---: | ---: | ---: | ---: |
| First 10,000 | 19.80% | 27.49% | 24.95% | 25.78% |
| First 25,000 | 20.83% | 38.23% | 36.88% | 29.96% |
| Ten late roots plus dependencies | 20.95% | 27.66% | 26.21% | 24.41% |

The reference accepted 714,712 checked and four assumed with zero
failures or declines. It used eight workers. Scheduling, timer overhead,
JIT and contention affect elapsed ticks. The diagnostic classifies
application heads by reducibility and body shape. The finer version
also splits non-application pairs by value kind and some binder cases
by shared syntax. A few numeric bins combine multiple shapes. Neither
histogram measures instructions or predicts the cost of the reader.

Prefer the 10k prefix for first-pass conversion experiments. Keep 25k
as a separate stress test for deep reductions. Confirm large effects
on whole Mathlib, particularly closed Boolean reduction.

### Closed Boolean reduction

Of 352,208,955 fuel on the full diagnostic, 55,875,817 went to
67,054 closed Boolean reductions that reached the classic machine.
This is 15.86% compared with 3.05% on 10k and 5.94% on 25k.
The machine uses lazy closures and rolls back its arena after each
call. The value evaluator can share work between calls.

The unrestricted `valbool` trial used ordinary value reduction instead.
On 25k, fuel fell 3.27% but allocation rose 12.05%. Both eight-worker
instrumented builds accepted full Mathlib with the same verdict counts.
Fuel fell from 352,227,824 to 315,823,489 while CPU rose from 388.84
to 410.36 seconds in one concurrent pair. Logging changed both timings.
Previous trials on deep lists also exposed large memory costs. Drop the
unrestricted change.

I recorded the head constant and first and last argument heads at
each dispatch. Using the names available in the 25k prefix to classify
the full run, Int.Internal.Linear accounted for 20.03M fuel and
Lean.Grind.CommRing for 20.34M. The corresponding value reductions
took 5.95M and 6.80M fuel. Aggregate time inside these calls fell from
12.10 to 6.41 seconds for linear arithmetic but stayed near 8.14 seconds
for rings. The number of calls changed with the evaluation order.
Names were used only for analysis.

To isolate linear arithmetic, I selected records in the first 100k
that reference any of the 15 observed Int.Internal.Linear heads,
starting with the first 5,000 records. Taking only direct references
found 23 roots and barely exercised the target. Including calls to
theorems and definitions whose types reference those heads recovered
238 roots. Following all dependencies, preserving order and remapping
IDs yielded 9,727 records and 757,148 terms. The 25k and 50k versions
also passed, with 6,052 and 8,604 records. The largest sample checked
9,318, assumed three and failed or declined zero. SHA-256 is
`0cd11303424cf7ddb8081628f2b8a3196996ecb5edf1a823acb95a4dcfb0145a`.
This deliberately overweights one kind of work.

### Confirmation of the two V3 changes

The first change adapts search 10. Check a closed prefix once, then
resume the constant's binder program with its required values. The
second change selects ordinary value reduction for a subset of closed
Boolean comparisons. Outside speculation, a call with at least two
arguments qualifies when the final one is a fully applied visible
constructor with fields and no inductive parameters. This shape does
not imply a particular result. The evaluator must produce the requested
Boolean. No declaration names from the diagnostic enter the checker.

Cachegrind 3.26 counted the second check in a fresh process after a
warm-up and full GC, with one worker, tiering off and
`DOTNET_PROCESSOR_COUNT=4`. Each cell gives guest instructions. All
checks accepted. A dash means the combination was not measured.

| Input | V3 control | Prefix only | Prefix and guarded Boolean |
| --- | ---: | ---: | ---: |
| First 10k | 3,598,430,809 | 3,561,925,314 (−1.01%) | 3,519,326,527 (−2.20%) |
| First 25k | 13,705,129,665 | 13,439,774,642 (−1.94%) | — |
| Selected arithmetic | 4,929,560,208 | 4,838,210,474 (−1.85%) | 3,855,844,201 (−21.78%) |

The unrestricted Boolean change alone used 3,883,891,467 guest
instructions on arithmetic (−21.21%). The 10k combined measurement
finished with CPU affinity released after contention delayed the run.
Only the guest count was used.

On full Mathlib, run both builds concurrently with normal tiering,
eight workers and 16 GiB per process. Swap CPU groups for the second
pair. All four checks accepted 714,712, assumed four and had zero
failures or declines. CPU seconds include system time.

| Pair | Build | Wall seconds | CPU seconds | Peak KiB | Fuel |
| --- | --- | ---: | ---: | ---: | ---: |
| A | Control | 127.63 | 456.23 | 6,574,604 | 352,072,515 |
| A | Combined | 119.86 | 423.04 | 6,341,276 | 321,096,125 |
| B | Control | 141.23 | 421.96 | 6,454,052 | 351,804,807 |
| B | Combined | 123.84 | 423.02 | 6,045,972 | 320,963,311 |

Mean elapsed time fell from 134.43 to 121.85 seconds (9.36%).
Mean CPU fell 3.66% but rose slightly in pair B. Peak memory averaged
4.92% lower and fuel 8.78% lower. The host load averages at launch
were about 88 and 116. Two pairs under contention give limited timing
evidence. No full-file hardware instruction count was available.

The combined V3 build matched all 278 archived Arena exits and counts.
All 1,953 tests passed on each of 4.36.0, 4.37.0 and 4.37.1. Initial
runs placed the binaries outside the source tree and five script tests
per profile could not find the repository. Running the same binaries
inside the source tree resolved those failures. Deliberately omitting
the prefix check failed the new cases at arities 3, 31 and 32. Returning
true solely on constructor shape failed the new Boolean test. Both
changes remain opt-in through `-p:DiesisV3=true`.

## Round 3

Searches 17–24 started on the same `1eb4000` baseline before the two
changes above. They use the first 10,000 declarations, SHA-256
`4b046857b5e4dafea1862f5a96b059d7136050252817f7f72a4c8fbd70fe7e44`.
The control checked 9,541, assumed three, failed and declined zero
and used 1,342,439 fuel.

| Search and trials | Hypothesis and evidence | Decision |
| --- | --- | --- |
| 17 · uf1–3, diag1–7 | Union-find classes for completed conversions reduced fuel 0.91%. Joining weak-head results to their sources saved 0.99% total. Warm CPU changed −0.23% and +0.35%. The first noisy pair had opposite timing signs. Probe 5 failed CS0123 and the harness refused reuse of its label. | Drop both. With union-find only 1,384 of 99,527 conversion bodies repeated a pair. Focus on first comparisons. |
| 18 · diag1, dbl1, time1–3, apptab1, apptab2, apptab2cold | Duplicating intern calls raised warm CPU 1.63% in one pair. Storing six or two arguments inline raised allocation 4.42% or 1.46% and CPU 0.76% or 0.19%. | Larger entries did not pay for the saved loads. |
| 19 · diag1–7, phase1–3, flatbeta1, flatbeta1w | Only about 2,700 of 236,000 lambda arguments peeled by ApplyMany were unused. Building trimmed argument frames saved three fuel units, grew allocation 0.57% and cost 0.9% CPU in an alternating comparison. Probe 4 failed CS0123. | Drop the frame change. Environment pushes were about 2% of timed work. |
| 19 · telecount, telescope1, telescope1w | Walking dependent binders directly in the fallback loop avoided about 106,000 instantiations but saved only 114 fuel units. Alternating on one CPU gave −1.5% warm and +0.6% cold. Only summaries and the script survive for those alternating runs. | No reliable speedup. Much of the measured fallback loop predates the checked-prefix change. |
| 20 · diag1–5, plan1, plan1warm | Direct recursive rules built just 2,851 of 6,727 induction hypotheses but raised fuel 0.39%. CPU and wall time disagreed. Only 144 of 376 K-rule entries had a constructor major already. | Drop direct construction. Too few cases to pursue K-rule specialization on this input. |
| 21 · diag1–9, trace1–2, cheapcount, pidiag | Of 18,688 pairs of projection applications, 18,585 were equal. Different heads accounted for only 3,640 calls but 184,574 of 257,722 exclusive traversals (71.6%). Probe 3 failed CA2211. | Investigate unfolding different definitions. Memoizing stuck projections and special-casing proof irrelevance had little reach. |
| 21 · projmask, projmask2, projmaskwarm, nullwarm | Skipping parameters dropped by the same projection saved 1,375 fuel (0.10%). The identical control pair showed +45.68% CPU and −16.54% elapsed time. An alternating single-CPU trial reported −1.3% CPU within roughly 3% spread. Only its summary and script survive. | Drop the shortcut. The common same-head case is already cheap. |
| 22 · dx1–19, null1 | The phase sampler attributed 10.4% to OpenClosure and 7.2% to InferApp. Two identical builds differed by 40.25% CPU. Probes 8 and 12 failed with CS0136 and CS1002 respectively. | Use the counts to select work. Recheck timings on a shared logical CPU. |
| 22 · argstack1, argstack2, argstackcold, nocompact1 | A shared argument buffer saved no fuel, added about 65 KB and changed warm CPU by +2.32% and +1.18%. Disabling compaction saved 10.5 MB of allocation with +3.43% CPU in one comparison. | Keep existing buffers and compaction. Leave per-step budget checks intact. |
| 23 · diag1–4, trim1 | Memoizing trimmed binder environments added 0.08% warm CPU with unchanged fuel. Of 85,496 dependent function types, 72,772 had their domain read. | Drop the memo. Deferring domains risks losing sharing for little benefit. |
| 24 · ablconv, ablconvwarm, ablconvwarm3, ablconvwarm5, ablproof | Invalid diagnostic builds forced conversion success. Fuel fell 39.52%, with warm CPU changes from −12.33% to −27.58%. The first proof trial accidentally retained this edit. | These measurements cannot establish a speedup for a valid checker. |
| 24 · ablproof2, diagproof | Replacing proof arguments by dummy values produced 6,177 rejections. The valid counter build attributed 69,879 of 6,383,575 traversals to those arguments. | Reject erasure. The checker needs proof values for readback and typing. |
| 24 · ablvalue, ablvalue2, ablvaluewarm, ablallwarm | Invalid probes skipping value checks and then whole declaration checks reduced warm CPU by 41.77% and 59.15%. Initial build failed CA1805. | Diagnostic only. Keep every check. |

### Did an internal memory budget slow the submitted checker?

The Arena snapshot at `1f5c82b5` runs Diesis `79909545` with
`--check-export "$IN" --jobs 8`. Its command sets no Diesis memory
limit. At that commit, `Program.RunGuarded` calls `ResourceGuard.TryEnter`,
which prints `RESOURCE-GUARD` to standard error when a limit is active.
The archived Mathlib result has empty standard error. The evidence
rules out that internal budget as the reason for the submitted score.
Runner limits and available memory can still affect allocations.
In the current build, `CompactLoadedBlocks` can decline when memory is
insufficient even without a budget.

### Detecting misleading timing comparisons

For 34 of the first 158 pairs, the signs of the CPU and elapsed time
differences disagreed. This also happened in search 13's `nullwarm`,
which compared byte-identical assemblies. CPU time divided by elapsed
time was 50.9% for the control and 100.0% for the trial. The screen
now prints both ratios and flags opposite directions without another
benchmark pass. Agreement still leaves possible noise from simultaneous
multithreading, frequency changes and unrelated work on the host.
In round three, CPU and elapsed changes had opposite signs in 56 of
90 completed pairs, including instrumentation runs and invalid probes.

After search 21, I repeated the 10k comparison with the exact same
control assembly in both processes. Each process ran a warm-up and
two measured checks. Runs on CPUs 16 and 48 bracketed two runs where
both processes time-shared CPU 48. The signed differences in median CPU
time were +10.10%, +0.02%, −0.19% and +7.95%, in order. Mean duration
per pair including warm-up rose from 9.43 to 15.28 seconds on the shared
CPU. Both processes used 1,342,439 fuel on every check.

For a separate end-to-end check of `--cpu 48` on `d998b1c`, both copies
of the updated V3 kernel used 1,322,187 fuel. Their warm CPU medians
differed by −0.09%. This is a useful way to recheck promising trials
under uneven load. These few pairs cannot establish a general noise floor.

### Which application results deserve a permanent value?

The [combined type and value trial](performance.md#returning-a-canonical-term-together-with-its-checked-type)
removed 126 million ordinary evaluation calls but barely changed the
number of new applications. The [source argument trial](performance.md#reducing-and-comparing-applications-straight-from-the-export)
avoided evaluating 22.96 million slots while adding 23.31 million
records. The [projection change](performance.md#computing-one-field-on-demand-in-v3-19-december-2026)
did better on its target because it could calculate a selected field
without constructing the record and still return an ordinary value.
The question is where the checker can predict this behavior in advance.

I instrumented the V3 build at `9197f9b`. I counted a new neutral
application once on a miss in the value interner. Each record remembers
whether the checker was inside an outermost `IsDefEqBody` call at
creation. Nested comparisons inherit that call's stamp. A later exact
hit means a request to intern the same head and argument ids found
that record before its store reset. Ten hits on one record count once.

The first full run with eight workers created 112,172,391 applications.

| Where created | New applications | Later exact hit | Share with a hit |
| --- | ---: | ---: | ---: |
| Outside conversion | 40,959,910 | 20,751,886 | 50.66% |
| During conversion | 71,212,481 | 8,901,020 | 12.50% |

Of those created during conversion, 56,470,847 had neither an exact
hit nor a recorded use outside their original comparison. This count
includes applications whose id may have made another value shareable.
By itself it does not justify skipping interning.

I narrowed the group by tracking node reads in reduction and equality,
explicit comparison operands, use in newly interned parent spines,
selected reduction cache hits and subsequent reduction steps. Of the
71.21 million, just 13,135,313 had an observed reduction, reads confined
to reduction or equality, and none of the other tracked uses. Requiring
reads only in the reduction file left 10,282,894. The probe misses some
uses of ids alone, environment captures and memo reads. The observations
are retrospective and do not establish that a value is safe to discard.

#### Predicting the next reduction

For the second full run, I tested a condition available *before* applying
the body. After the usual visibility and universe checks, take a definition
whose value is a lambda. Walk one lambda per supplied argument. Does
the remaining body apply a constant? This is the `direct` group. The
diagnostic checked syntax only and let normal evaluation run.

Of 9,060,843 qualifying calls, 8,787,049 returned a newly allocated
application (96.98%). Of these records, only 64,174 were subsequently
found by the interner (0.73%). The new result passed the narrower
reduction test above 5,772,080 times. This includes 3,608,015 general
unfoldings, 321,527 argument projections, 1,796,840 recursor steps and
45,698 natural number reductions. These observations need not be
consecutive. The probe records a set of events, without their order.

| Input or subset | New direct results | Passed reduction test | Share of new direct results |
| --- | ---: | ---: | ---: |
| First 10k | 32,291 | 24,545 | 76.01% |
| Selected arithmetic | 63,470 | 52,685 | 83.01% |
| Full Mathlib | 8,787,049 | 5,772,080 | 65.69% |
| Full, closed results | 4,457,198 | 3,846,302 | 86.29% |
| Full, open results | 4,329,851 | 1,925,778 | 44.48% |

The 5.77 million records cover 43.5% of the 13.27 million records
meeting the reduction test in this run, but only 5.14% of all new
applications. Neither share measures instructions. Closedness describes
the result after construction. A closed input is a more conservative
guard to try at the call site. Using the sample's 83% as an estimate
for every definition would overstate the opportunity.

#### What to build next

Try passing the next head and evaluated arguments straight from a
definition body to the next reduction step inside full weak-head
reduction. Start with closed inputs. If that step is a visible recursor
on a known constructor, select its rule using the normal checks. If it
is stuck, needs an identity for comparison or reaches a store boundary,
intern the original application once. Preserve evaluation order, sharing
of subterms, speculative deadlines, stack probes and work charges.
Keep the ordinary representation for arguments, returned values and
the lazy comparison path where staying folded can end a comparison.

Measure new applications per completed reduction and count how often
the fallback rebuilds a value. Check that conversion calls and cache
misses stay flat. The earlier source-argument trial shows how losing
canonical identity can multiply that work. Only a reduction in measured
instructions on a mixed input would justify promoting the change.

#### Reading the data

[Counts for every probe and input](application-lifetimes.csv) use one
worker on the two samples and eight on the full export. Each full run
checked 714,712 declarations, assumed four, failed and declined zero.
The probes added fields to the diagnostic value nodes and ran with
normal checking decisions. Their timing is unsuitable for performance
comparisons. The full runs used 321,309,945 and 321,501,607 fuel.
Scheduling affects session boundaries. On the single-worker samples
all probes matched the uninstrumented fuel and counts.

* `live` recorded interning, operand, parent and checker accesses.
  `kinds` added reduction and memo events plus scratch-copy reads.
  `flow` marked newly allocated application results of successful
  unfolding and recursor calls. `forward` added the syntax test.
* `p10000` and `uses100000` denote the first 10k and selected arithmetic
  inputs above. `full` denotes the entire Mathlib export. A blank field
  means the measurement was unavailable or inapplicable.
* Only `outside` and `inside` partition `all` by creation site. Other
  groups can overlap. The `direct_calls` denominator includes calls
  returning pre-existing values. `later_interner_hit` counts distinct
  records. `no_hit_or_later_use` requires both observations to be absent.
* `reduction_chain` requires the narrower reduction test described above.
  `reduction_chain_without_defeq_read` also excludes direct node reads
  in the equality file. For each sample, dropping the extra flags from
  the last probe reproduced every histogram bin of both `kinds` and
  `flow`.

## Round 4

The V3 control at `f257801` includes the checked prefix and Boolean
changes. Searches 25 and 26 use the selected arithmetic input with
9,318 checked and 1,650,815 fuel. Searches 27 through 32 use the first
10k with 9,541 checked and 1,322,187 fuel. Both assume three declarations.
The search harness uses sibling threads for cold pairs and time-shares
a logical CPU for warm pairs.

| Search and trials | Hypothesis and evidence | Decision |
| --- | --- | --- |
| 25 · fused1, fused1b, burnsites, burnsites2–3 | Pass the arguments of an unfolded definition directly to the next reduction. Moving stack allocation outside the loop fixed CA2014. The first version raised allocation 0.59%. Counters pointed to calls with more arguments than leading lambdas. | Include trailing arguments. |
| 25 · overapp1, overapp1warm, countsoff, countson, chain16, openfuse | Including trailing arguments cut allocation 4.86%. Increasing the chain length from four to sixteen skipped only 47 additional intermediate results. Extending to open calls hit 587 stuck recursors with little change in allocation. | Test closed calls only. |
| 25 · clean1, cleanwarm1–2 | With the counters removed, allocation fell 4.87% and CPU changed −0.03% cold, −0.98% and −2.45% warm. | Reject after the paired instruction measurements below. |
| 26 · duplicate counts, scan1, scan1w, attempt256, attempt256w | Looking up to 16 nodes deep for constructor data cost 8.67% more allocation and 0.24% more warm CPU. Trying ordinary reduction for 256 fuel before fallback cost 2.91% more allocation and 1.01% more warm CPU. | Reject both. A stack trace per fuel charge distorted the first timing probe. Diagnostic builds also needed fixes for CS1061 and CA1822. |
| 27 · null1, dg1–16, bothwhnf1–2, loop1, loop1warm | The 7,901 open pairs with different reducible heads spent about 124,700 fuel. Normalizing both sides raised total fuel 3.07% when extended to open terms. Restarting comparison in place used 0.17% more warm CPU. Renaming locals exposed at most 0.6% of fuel in the restricted sample. | Preserve lazy reduction. Four diagnostic builds failed and a diagnostic formatted a nonconstant as a name and crashed. |
| 27 · pdcount, projdirect1–4, stress runs | Selecting constructor fields directly saved up to 2.57% fuel on 10k. Version four saved 2.17% on arithmetic and 3.43% on 25k, but CPU rose 0.15% and 0.87%. Allocation rose 3.83% on 25k. | Reject. Supplementary runs have raw logs but no recorded affinity or trial binary hash. Only version three had a reported suite pass. |
| 28 · dg1–5 | Open terms with one incoming syntax edge returned a value or checked type directly on 80,173 of 637,797 requests (12.57%). Terms with multiple edges did so on 503,686 of 837,610 (60.13%). At graph resets, 310,601 of 626,098 entries held only a value and had no later lookup hit. | The reset tally covers only graphs observed at reset. Count other ways a caller can consume a result. |
| 28 · sp1–3, sp3w | Private closures for terms with one incoming edge raised fuel 4.83%. Restricting to arguments reading the same variables as their parent still cost 2.44%. Limiting private closures to evaluation cost 0.75% fuel and 2.03% allocation with flat warm CPU. | Keep sharing. |
| 28 · bo1, bo1w, bo1free | Skipping closures for single-parent binder domains and bodies added 4,260 fuel. Warm CPU rose 0.34% or 0.12% when reusing the parent table across identical passes. | Drop both. The reused table is a diagnostic for setup cost only. |
| 29 · diag1–9, time1–2, app1–2, whnfcanon | Comparing modulo local renaming covered only 2.3% of conversion fuel and 5.4% of outer weak-head reduction fuel. Two diagnostic builds failed and one probe tried to read a loose local. | Insufficient reuse to pay for normalizing keys. |
| 29 · lamcheck1, appmemo1–2, warm and counter variants | Checking lambdas against a known domain saved 1.15% fuel with 1.65% more allocation. The application cache hit 122,048 times in 202,836 complete probes, skipping 358,241 argument comparisons. Warm CPU changed −0.44% or +1.53% when restricted to four or more arguments. | Reject both. The key required inferring every argument first. |
| 30 · calib, diag1–6, constdiag, envdiag, timediag, timediag2–3 | A 10k pass made 36,286 outermost conversion calls. Conversion created 284,937 of 587,291 values, 257,354 of 371,235 environments and 318,192 of 751,368 closures. Chained lambda applications created 70,633 intermediate environments. The timer probe included a 103 ms outlier. | These counts locate creation. They do not measure the cost removable by changing the layout. |
| 30 · scr128, scr8192, load50 | Moving closed reductions to scratch storage after 128 steps raised allocation 91.88% and warm CPU 3.82%. Waiting 8,192 steps saved 2.88% allocation and 0.92% CPU in one noisy pair. Growing tables at half full cost 0.12% CPU. | Keep the current threshold and table sizing. A separate store requires copying live values back. |
| 31 · base0–1, diag1–16 | Only 18,504 of 419,043 fresh main-store closures had an earlier environment agreeing on the variables read. Of 12,308 application type requests, processing 45,786 arguments drove 32,766 evaluation misses. | Skip the intermediate domains when only the result type is required. One build failed CA1805. Two probes mixed environment ids across stores and crashed. |
| 31 · tof1, tof1warm, final1warm, arith1warm, mutantspine | Evaluating the result once saved 1.18–1.40% warm CPU on 10k and 0.92% on arithmetic. Allocation rose 1.48% on 10k. Reversing the arguments caused 6,660 failures. The first arithmetic command had a stray argument. | Measure the implementation independently. |
| 32 · phase0, warm0, solo, diag1–11, batch1–2, batch1diff | The inductive checker repeatedly abstracted the growing term. The first change compared 3,910 abstractions with the old path. Opening each domain under its prefix also avoids repeated whole-body substitutions. One probe failed CA2211. | Combine the two changes. Differential coverage was for abstraction alone. |
| 32 · clean1, clean1w, clean1w2, arithmetic | Traversal fell from 963,753 to 586,270 steps and warm CPU fell 2.69–3.95% on 10k. Filtered tests reported 440 passes with three class cleanup failures on both arms. The single arithmetic pair lacked the wrapper's CPU and binary records. | Verify with instruction counts, full suites and malformed inputs. |

### Which consumer reuses the result?

A source node can have one parent and still feed many calls. For example,
`x` can have a single edge from `f x` while both `f x y` and `f x z` use
that prefix. I counted incoming child edges in the arena at first use,
then walked applications in descending id order. When an application
has multiple incoming edges, mark its whole function spine as shared.
Split arguments with one incoming edge according to that mark on their
parent. This is a syntax classification. It omits declaration roots and
leaves later node ids unclassified.

| Single-parent argument | Checked types returned directly by VerifyClosure | Rate | Extra visits when those returns are disabled |
| --- | ---: | ---: | ---: |
| 10k, shared prefix | 17,019 / 41,912 | 40.61% | 164,263 |
| 10k, other | 227 / 129,552 | 0.18% | 3,368 |
| Arithmetic, shared prefix | 15,968 / 37,838 | 42.20% | 143,440 |
| Arithmetic, other | 192 / 129,725 | 0.15% | 3,569 |

This split explains where 98.68% and 98.81% of the direct checked-type
hits in this group occur. Even in the low-reuse group, 226 of 227 hits
on 10k and 186 of 192 on arithmetic used different environment ids.
Matching the captured variables still matters. The two samples overlap.

Binder bodies show the opposite trap. A cached type can be read by a
different operation. On 10k, binder bodies with one incoming edge
returned 437 checked types directly in verification and **18,132**
in inference without checking. On arithmetic the counts were 478 and
18,584. Disabling only the direct returns for both binder domains and
bodies added 5,667 and 5,577 visits. Disabling only the secondary reads
added 121,122 and 129,124. Preserve the transfer of a verified type to
later inference even if the verifier seldom asks for the type again.

### Does the split pay for itself?

The `root` trials `arg-warm`, `arg-reverse`, `arg-cold` and `arg-arith`
bypass the verification cache only for the single-parent arguments
outside shared prefixes. Every argument still goes through type checking.
All four pairs used CPU 44. Warm checks reuse the classification table
from a prior identical pass, an optimistic assumption for a single export.
The first 10k pair saved 1.62% CPU. Submitting the trial first saved
2.44%. Including setup on a cold pass cost 0.36% CPU and
1.65% allocation. Warm arithmetic cost 0.20% CPU. No promotion or full
run. The next experiment should account for all consumers before adding
metadata, including its construction on a fresh input.

### Reading the closure probes

[All 50 diagnostic checks](closure-reuse.csv) used one worker, tiering
off and the same inputs as the screens. All accepted with the control
counts. A visit is a call to `Burn` or `CountTraverse` in ValueChecker.
Deltas are whole-run differences from the corresponding control, including
downstream cache effects. They cannot be added or converted to instruction
savings. The three controls agree on common counters for each input.

* `roles` bypasses the graph lookup and storage in `EvalCompound`,
  `VerifyClosure` or both. Bypassing verification caching also loses
  the closure passed to the caller. The binder pair on 10k reproduced
  the exact fuel of `bo1`.
* `separate` retains graph writes while ignoring direct checked-type
  hits or disabling the request to build the argument value during
  verification. The latter still allows ordinary evaluation.
* `readers` can also ignore eligible checked types at the three
  `TryInferCheckOpen` consumers. The first control label accidentally
  selected other nodes, binder domains and shared prefixes. That row is
  a separate diagnostic. A second label still selected shared prefixes,
  duplicating the prefix experiment. A neutral marker outside the flag
  alphabet reproduced both earlier controls and the duplicate on both
  samples. These prefixes had zero eligible secondary reads.
* `binder` combines domains and bodies with a single incoming edge.
  `argument` and `prefix` are the two single-parent argument groups
  above. `other` covers nodes with multiple or no incoming edges and
  ids outside the snapshot.

### Does skipping an intermediate application save instructions?

Search 25 passed the arguments of one definition directly to a recursor
or another definition. It still evaluated the arguments, constructed
the environment and identified the next rule. The first counter also
counted lambdas. Separate counters reproduced its arithmetic totals of
579,586 and 515,008 exactly, including 89,657 and 88,630 lambdas.

| Input | New applications, control → fused | Warm guest instructions, control → fused | Change in instructions |
| --- | ---: | ---: | ---: |
| First 10k | 339,509 → 320,372 | 3,497,843,585 → 3,518,174,369 | +0.581% |
| Selected arithmetic | 489,929 → 426,378 | 3,848,675,104 → 3,849,503,162 | +0.022% |

The meter used the exact V3 assemblies from `cleanwarm2` with one
worker, tiering disabled and Cachegrind 3.26.0 counting the second
pass. Each arm accepted twice with the expected counts. The allocation
counters used separate builds with fusion off and on and matched the
corresponding fuel. The arithmetic result is effectively flat. The
stuck recursor branch had zero hits in the closed arithmetic trial.
These screens establish neither correctness on adversarial inputs nor
a full-file speedup. The prototype remains outside the kernel.

### Which closed computations actually repeat?

[Closed reduction counts](closed-reduction.csv) include two separate
tests of reuse. The first compares structural hashes of arguments and
captures. The second records successes on the value itself, so a reused
integer id after a reset cannot count as another hit on the old value.

* Search 26 originally labeled all previously seen hashes as repeats
  from earlier sessions. On arithmetic, 10,481 of 45,327 successful
  closed recursor steps had a previously seen hash. Only 4,120 had
  one from a prior session. The corresponding unfold counts were
  21,194 and 13,389 out of 74,618. The original within-session
  counters of 108 and 237 counted only ids different from the first
  id for each hash. Hashes are diagnostic. They can collide or miss
  equivalent terms and are unsuitable as evidence for conversion.
* The second probe found 8,484 repeat successes on the very same
  recursor application. Inside those calls the checker used 8,353
  traversal charges and zero additional fuel. This excludes the
  caller's step charge and the cost of dispatch and table lookups.
  Another 11,694 successful unfolds already had a delta memo at entry.
  Repeated events alone overstate the opportunity for another cache.
* The remaining question is how often **different calls follow the
  same rules**. For each fresh result of a closed unfolding, record
  the source head, result head and next step in that reduction loop.
  Restrict to constant heads and a successful core step or another
  unfold. The ten most frequent combinations accounted for 7,124
  of 16,515 occurrences on 10k and 20,861 of 51,640 on arithmetic.
  These are event shares in a subset. A useful follow-up would derive
  the branch selection from validated rules and measure how much
  argument evaluation disappears, keeping every source argument check.

In the CSV, `fusion` reports the meter and application recount.
`digest` groups events between session resets. A digest can have been
seen both in this epoch and in an earlier one. `memo` counts reuse
within one live store. Visits and fuel cover outermost repeated
recursor calls. `next` groups results by whether the returned id was
allocated during the unfold. The six outcomes from memo through stop
partition the successful unfolds. The three route counts describe the
constant-head subset defined above. Both observational builds agreed
on all common counters and matched the control counts and fuel.

### Evaluating a result once across multiple binders

Searches 13, 31 and 32 point to the same source of wasted work. To
compute a result under several binders, the checker repeatedly built
intermediate terms or evaluated domains that no caller needed. The
joint implementation in `65d762f` changes two paths.

* In the classic inductive checker, instantiate each domain with its
  preceding locals and the remainder once with all the locals. When
  wrapping a lambda or forall, abstract each expression over exactly
  the variables in scope there. A reversed parameter array supplies
  each constructor domain with the appropriate suffix. This applies
  only where the checker reads explicit binders without reduction.
* In V3, when asking for the type of a constant application already
  represented as a value, walk the explicit binders of its declared
  type. Evaluate the tail against a slice of the stored arguments.
  This replaces search 31's temporary array and handles long spines.
  If a binder needs unfolding, resume ordinary type computation there.
  Source argument checks stay in `InferApp`.

Warm one-worker Cachegrind counts, with tiering off and one measured
pass after warm-up. Each column was measured separately. The control
and individual prototypes used the `f257801` screen builds. The joint
version used a Release publish. Both passes matched verdicts and counts.

| Input | V3 control | Search 31 | Search 32 | Joint | Joint vs control |
| --- | ---: | ---: | ---: | ---: | ---: |
| First 10k | 3,497,934,133 | 3,467,156,204 | 3,365,264,604 | 3,334,868,443 | −4.66% |
| First 25k | 13,399,380,229 | 13,321,552,256 | 13,049,037,066 | 13,023,535,582 | −2.80% |
| Selected arithmetic | 3,848,666,294 | 3,803,516,986 | 3,774,060,171 | 3,728,152,315 | −3.13% |

The 10k binder prototype alone used **five more fuel units** while
saving 132.7 million guest instructions. By contrast, search 27 saved
3.43% of 25k fuel with no observed CPU gain. Use fuel to investigate
a mechanism. Require an independent measurement before choosing a build.

All 278 published inputs matched the recorded exits and counts under
V3, including 98 mandatory rejections. The V3 suite passed 1,963 tests
on each of 4.36.0, 4.37.0 and 4.37.1. The default suite passed 1,943 on
4.36.0. Reversing constructor parameters broke 240 tests, including both
kernels' new dependent-domain test. Reversing the V3 spine broke 63,
including four new argument-position cases. The fault runner printed
a missing-file error when displaying the results. Both individual
test logs had complete totals.

### Which classic traversal grows later in Mathlib?

The existing by-kind counters include nested traversals. For example,
materializing a closure can materialize its captured values. A separate
eight-worker diagnostic at `65d762f` recorded visits by concrete map
type around each call to `Subst.Traverse`. Subtract the inclusive visits
of immediate children on the same thread to get exclusive visits.
For each input the sum of exclusive visits matched both the outermost
inclusive sum and the checker's traversal total. All three checks
succeeded. [Raw counts](traversal-costs.csv) include the visits in
calls of at least 256 and 4,096 exclusive visits.

| Input | All classic visits | Closure materialization | Share |
| --- | ---: | ---: | ---: |
| First 10k | 588,179 | 28,365 | 4.82% |
| First 25k | 1,382,654 | 252,148 | 18.24% |
| Full Mathlib | 48,637,909 | 27,919,497 | 57.40% |

On the full export, counting nested calls twice would report 37,261,974
visits for closure materialization. Of the 27,919,497 exclusive visits,
23,149,483 occurred in calls with fewer than 256 visits. No individual
call reached 4,096 exclusive visits. A design targeting one enormous
substitution would miss this work. Measure how often a caller could use
the closure directly before paying to reconstruct an expression.
These shares apply to classic substitution visits only. The V3 value
engine, reader and runtime have separate costs.

## Round 5

These searches started at `ef7c562`, before the joint binder changes.
The kernel source matches round four. Searches 33 and 34 use the
arithmetic sample. The other six use the first 10k declarations.

| Search and trials | Hypothesis and evidence | Decision |
| --- | --- | --- |
| 33 · diag1–7, ruleshape1, branch1 and warm variants | Decode simple recursive rules and construct only the induction hypotheses the minor premise reads. This alone saved 2.46% warm CPU on arithmetic. Adding selection through a cases wrapper saved 1.47% vs control. | Compare against a more general selector. |
| 33 · branch2, branch2b, branch2bw, bonlyw | Forwarding discarded hypothesis slots to the selected branch caused 3,069 rejections. Forwarding only fields and trailing arguments fixed the sample. A diagnostic found 41,192 agreements with ordinary weak-head evaluation. The selector alone saved 3.59% warm CPU. | Separate checks for forwarding and unused binders are important. |
| 33 · final1–2 and warm variants | The combined prototype selected 27,099 branches in 72,559 attempts in a counting build. Warm CPU fell 4.57% and 4.72%. | Keep for further work outside the kernel. See the instruction counts and safety issues below. |
| 34 · probe1–16, rb1 | The two closed Boolean paths used 151,717 and 44,822 fuel on arithmetic. About 77k argument checks needed conversion. The 9,025 comparisons between equality types accounted for 343,438 fuel. Two instrumentation runs crashed on an out-of-range array access and the detailed probes distorted timings. | Count the work behind each equality before specializing arithmetic. These categories overlap. |
| 34 · aos1, frame1 and warm repeats | Placing a node next to its memo increased warm CPU 0.75%. Binding multiple lambda arguments in one frame cut allocation 1.58%, with CPU −0.18%, elapsed +2.67% and one more unit of fuel. | Neither change produced a reliable gain. |
| 35 · diag1–10, closedchild1 | Of 830,545 short constant-path arguments, 35,815 were lambdas. Reusing evaluations of closed compound children left fuel and allocation unchanged. The first probe failed CS0103 and the detailed timers increased CPU cost. | A flat screen alone cannot establish that a branch never ran. |
| 35 · lamcheck1, lamcheck1w, lamcheck1w3, lamcheck2, lamfinal, lamfinalcold | Check lambda arguments against the expected type in both short argument loops. The final warm pair showed 2.53% less CPU, 2.22% less elapsed and 1.19% less fuel. | Reject after the shared-proof comparison below. |
| 36 · census1–7, timer1–4, timer2w, heavy1–3w | Of 565k closure verification requests, 229k hit. Beta applications accounted for 146k of 571k compound evaluation misses and instantiating function types in conversion accounted for 126k. The timer1 build failed CS0169 and timer3 crashed while initializing a diagnostic array. | Treat the large elapsed tails on a shared CPU cautiously. Some calls used just eight fuel. |
| 36 · canon1–3, canon3w, canon1dist | Before inferring arguments, 93,440 of 256,707 keyed misses repeated only after renumbering free variables. Outermost repeats covered 144,740 fuel. The wider diagnostic visited 22.33M nodes with 717,905 distinct nodes summed over sessions. | A composable key might avoid repeated walks. Its cost remains unmeasured. |
| 36 · canon1a, canon1aw, canon1cnt, canon1b20, canon1b20w, canon1b20nohitw | Verify matching shapes, substitutions, captures and declaration context before reusing a judgment. Walking up to 48 nodes yielded 43,917 hits and 5.13% less fuel but 9.96% more warm CPU. At 20 nodes, 37,765 hits saved 2.68% fuel with 5.73% more warm CPU. Ignoring successful hits cost 6.80% extra CPU. | Reject. Moving the probe before argument inference still duplicates work on already cached children. Measure the cost of finding a hit separately from what it saves. |
| 37 · diag1–19 | Only four of 11,389 same-head comparisons differed solely in locals. Renaming locals exposed 683 outer repeats costing 8,962 of 459,842 open conversion fuel. One probe failed CS8600 and two crashed indexing arrays. | This independently supports the small opportunity measured by search 29. |
| 37 · projhop1, projhopwarm | Unfolding the first open projection inline increased fuel by 2,211 with −0.02% warm CPU. The cold CPU and elapsed results disagreed. | Reject. Preserving reuse after the first step matters. |
| 38 · dx1–6, modeAppOnly, modeLamOnly, regs1–2 and diagnostics | Of 55,525 general application bodies in `ApplyMany`, only 4,153 hit an existing root closure. Evaluating bodies against argument slots cut pushes by 30.5% but increased allocation by 7.4%. Skipping a second trim on lambdas alone barely changed allocation. | The low hit rate says little about the cost of the hits. The first dx5 failed to compile and an attempted reuse of the regs1dx label produced no new run. |
| 38 · regs3–5 and warm variants | Extended the shortcut to more binders and dense captures. Two failed edits left regs4 and regs4b equivalent to regs3. With a stack probe every 32 compound calls, regs5 used 3.25% and 2.79% less warm CPU, 0.37% more allocation and 0.39% more fuel. | Reject after independent checks below. |
| 38 · pifuse, pifusewarm | Constructing dependent function values directly from argument slots on top of regs5 saved 175 fuel against regs5. Warm CPU fell 3.97% against the original control. | The warm comparison does not isolate the additional change. It still bypasses the same closure cache. |
| 39 · phasediag, phases2–5, counts1, calls1–3 | The first counter build failed CS1519. Instrumented methods included 667k environment comparisons and 617k closure forces. The most detailed timer added 38.33% CPU. | Use the counts for prioritization only. Instrumentation changes generated code. |
| 39 · h1a, h1disasm, h2a | Simplifying exception handling changed warm CPU by −0.18%. Infer shrank from 3,722 bytes to 3,582 plus a 138-byte helper. Outlining throws and splitting neutral evaluation changed warm CPU by +0.24%. Both kept fuel and allocation unchanged. | Reject both. Moving code to another function barely changed total size. |
| 40 · base0, diag1–7 | Of 111,804 structural misses, 34,716 produced identical types after evaluation. Of those, 23,454 were nondependent arrows whose result reads outer variables. The 1,358 expensive conversions used about 247k fuel. | Separate cheap misses from expensive conversions. The latter include open reflection proofs. |
| 40 · arrow1, arrow1w, arrow1w2, arrowcount, arrowdiff, child2 | Matching the codomain under an extra unused binder succeeded 26,363 times in 27,879 attempts. Of 35,125 total Pi matches, 35,109 produced identical ids and 16 had known equality. Warm CPU fell 0.90% and 0.63% with 100 less fuel. Recursing into another compound child added 44 fuel vs control. | Retain the prototype outside the kernel. These small changes on valid inputs do not establish an instruction win or test false acceptance. |

### When a rare closure hit saves an entire subtree

Search 38 used `EvalRev` to evaluate a lambda body against its captured
slots and arguments. It avoided building a persistent environment.
Of 128,505 attempts on 10k, 53,356 used empty captures, 66,597 used
dense frames and 8,552 fell back. In counting builds the number of
environment pushes fell from 674,054 to 373,933 and the number of new
closures fell from 751,368 to 539,119.

I compared the exact uninstrumented `regs5` and control binaries at
`ef7c562` on warm one-worker Cachegrind passes with tiering off.
Every pass matched the expected verdict and counts.

| Sample | Control instructions | Trial instructions | Change |
| --- | ---: | ---: | ---: |
| First 10k | 3,497,946,019 | 3,534,684,371 | +1.05% |
| First 25k | 13,399,133,655 | 13,349,848,356 | −0.37% |
| Selected arithmetic | 3,848,732,878 | 3,847,458,132 | −0.03% |

Both builds accepted `con-leche` with eight workers. Fuel rose from
52,184,012 to 53,064,060. The most expensive declaration, again
`ConLeche.Cached.reduceNatI._mutual.eq_def`, took 23,461,729 traversal
steps in the control and 25,545,528 in the trial. The patch on
`af82965` passed all 1,963 existing V3 tests on Lean 4.36.0.

I isolated the failure in [a regression test](../tests/Diesis.Tests/ValueCheckerTests.cs)
that starts with the identity function. Each layer replaces `f` by
`fun x => B (f x) (f (id x))`. The two arguments evaluate to the same
value. Ordinary evaluation reuses the forced closure for the shared
body. The trial starts a fresh memo epoch on each call and evaluates
both subtrees again. Both checkers decided equality correctly.

| Layers | V3 traversal steps | With regs5 |
| ---: | ---: | ---: |
| 6 | 90 | 1,061 |
| 10 | 146 | 16,913 |
| 14 | 202 | 270,365 |

Reject the shortcut. Future experiments that replace persistent closures
should run `Shared_beta_bodies_reuse_equal_arguments` before timing.
Measure the work saved per cache hit as well as the hit rate.

### When a cheaper lambda check loses sharing

Search 35 checked a lambda directly against the consumer's expected
function type. This saves constructing the inferred function type.
However, the success cache in `CheckTerm` requires the same expected
value id and environment. A reusable inferred type can serve several
consumers with different but definitionally equal expected types.

I compared the exact final trial and control screen binaries at
`ef7c562`. One worker, tiering off and a warm Cachegrind pass gave
3,497,883,650 → 3,467,647,345 guest instructions on 10k (−0.86%) and
3,848,591,136 → 3,824,041,312 on arithmetic (−0.64%). Applying the
same patch to `dfa0d97` passed all 1,963 V3 tests on Lean 4.36.0,
including the shared-lambda regression test.

On the published `con-leche` export, the screen binaries both accepted
36,275 checked and three assumed. The worst declaration was
`ConLeche.Cached.reduceNatI._mutual.eq_def` in every run. Its traversal
steps and the whole file's fuel use different counters.

| Workers | Worst traversal, control → trial | File fuel, control → trial | Peak KiB, control → trial |
| ---: | ---: | ---: | ---: |
| 1 | 23,482,196 → 88,537,794 | 50,997,535 → 69,453,273 | 1,098,636 → 1,642,112 |
| 8 | 23,461,729 → 87,293,543 | 52,121,798 → 70,372,503 | 1,765,848 → 2,362,380 |

Each configuration ran once per arm on disjoint CPUs. The one-worker
run used the opposite CPU group for each arm. The traversal regression
persisted. This is consistent with lost sharing, though the runs did
not count individual cache misses. For future changes that replace
type inference with checking against a known type, measure this case
before spending time on full Mathlib.

### Choosing a branch before evaluating alternatives

The final search 33 binaries at `ef7c562` reduced warm one-worker guest
instructions from 3,497,871,214 to 3,448,440,806 on 10k (−1.41%) and from
3,848,616,196 to 3,684,565,487 on arithmetic (−4.26%). Both passes in
each arm matched verdicts and counts. On `con-leche` with eight workers,
both builds accepted and fuel fell from 52,142,651 to 49,037,642.
The most expensive declaration used 23,461,729 and 23,469,376 traversal
steps respectively. The same patch on `b091859` passed 1,963 V3 tests on
Lean 4.36.0.

Two issues remain before integration. The rule decoder and the argument
builder both allocate stack space proportional to the recursor prefix.
The 48-element buffer for the body spine does not bound this prefix.
Also, the decoded branch stored on the constant retains expression ids
and can depend on another definition's visibility. Verify reuse across
workers, rollback and redeclaration or keep those dependencies local.
The differential run on valid arithmetic expressions cannot establish
these properties. No cumulative gain is credited to this candidate.

### What each open closure hit reuses

I instrumented V3 at `6fcadb1` after search 38. The one-worker checks
matched the uninstrumented verdict, declaration counts, fuel and worst
accepted traversal on each input. These are event counts only.

For each open closure, I recorded separate costs for producing its
value and verifying its type. Each cost was one for the root plus the
increase in `_traverseSteps` during the computation that populated the
slot. I classified each later hit by the stored cost. Evaluation includes
hits in `EvalCompound` and direct reads of a checked child in `InferApp`.
Verification includes only successful `VerifyClosure` lookups. A value
produced during inference without a separate evaluation has no measured
cost and appears in the fused column.

| Input | Operation | Hits | Fused | 1–8 steps | Over 512 steps | Share of recorded work over 512 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 10k | Evaluate | 461,394 | 3,896 | 345,956 | 0 | 0% |
| 10k | Verify | 228,955 | 0 | 121,562 | 470 | 11.41% |
| 25k | Evaluate | 1,690,901 | 9,140 | 1,220,163 | 1 | 0.004% |
| 25k | Verify | 864,655 | 0 | 450,830 | 5,579 | 34.32% |
| Arithmetic | Evaluate | 478,134 | 3,083 | 367,255 | 0 | 0% |
| Arithmetic | Verify | 230,657 | 0 | 128,639 | 425 | 16.51% |

The last column sums each recorded cost once per hit and divides the
sum for hits above 512 by the sum for all measured hits. On 25k, the
5,579 verification hits above 512 contributed 9,648,918 of 28,110,646
steps. Of that 9,648,918, hits from a different environment with the
same captures contributed 5,468,637. Nested costs overlap, and a second
evaluation might reuse children. These sums cannot predict savings.

For verification, preserve reuse across environments when their
relevant bindings agree. For evaluation, look for cheaper access to
small results while retaining the full fallback for shared bodies.
The exponential example above shows why a low observed cost cannot
justify dropping the fallback.

## Round 6

These searches use V3 at `6fcadb1`, including the binder changes.
Searches 41 and 42 use the arithmetic sample (1,632,413 control fuel).
Searches 43–48 use the 10k prefix (1,313,523 control fuel).

| Search and trials | Hypothesis and evidence | Decision |
| --- | --- | --- |
| 41 · probe1–12, valpath1 and warm | The 12,143 outer equality-type comparisons used 541,625 fuel. Failed attempts to compare arguments under the same head accounted for under 10k fuel. Sending closed Boolean computations through value reduction alone raised warm CPU 2.40% and allocation 4%. | Reject the change of Boolean engine. Focus on recursor work within conversion. |
| 41 · p33base, lazysel1/b, selcount1, lazydiff1, selmemo1, final1/w | Extended search 33 to lazy unfolding, cached the selected result in the ordinary unfolding slot and bounded the prefix buffer. Warm arithmetic CPU fell 7.86% and fuel fell 4.66%. Of 63,752 comparisons with ordinary unfolding, 4,614 intermediate ids differed. All eventually agreed after further reduction or conversion. | Hold. The cache can change the next reduction step and the decoded shapes still live on shared declarations. Agreement after further reduction does not establish the same behavior. |
| 42 · sel1, diag1–4, knob0/1/3, warm0/7 | Decoder state lives on each checker. A diagnostic field overwritten during recursion produced 3,878 spurious differences. The corrected diagnostic matched all 21,366 selected results by id. Without extra charges the selector cut warm CPU 2.85%. Charging for the loop and binder steps cut it 0.26%. | The uncharged measurements are diagnostics only. Check scratch behavior separately. |
| 42 · ruleA, comboAB, final1/w | Construct induction hypotheses only for used binders. Alone this saved 1.75% warm CPU. With branch selection the final version saved 2.53% warm CPU while fuel rose 1.38%. | Retain as a candidate. Memoized steps can be charged again, which matters near a caller's limit. |
| 43 · shape1/w, shapecnt, shapeonlyw, persistw/2, resetcount | Compute the class of each open node from its children, up to renaming of free variables. Warm CPU rose 10.75% despite a 7.69% fuel reduction. Persisting the memo between passes still cost 3.92% CPU. The first persistence build failed CA1822. | Reject. Even a warm classification cache leaves probe costs. |
| 43 · spine1/w, spineclassw, spinenohitw, shapeverify, spine2clean | One key per spine gave 44,507 hits on 216,906 probes. All hits agreed with a separate structural walk. Key construction alone cost 9.16% warm CPU. Ignoring hits cost 11.47% and taking them cost 7.82%, with 7.71% less fuel. A cleanup edit removed a comparison and was caught before running. | Reject. Sharing the classification work from search 36 still leaves most lookups unsuccessful. |
| 44 · pitel1–3, pitelcnt, ifsites/2, pairs1, ecoff0/1/on, spine1/w, clean1/w | Walking paired function types across a binder sequence also handled types inferred from lambdas. Function-type evaluation misses fell from 80,985 to 60,198. Warm CPU fell 0.61%. Extending the walk to other application heads gave no clear benefit. Two builds failed CS0117 and CS1061. A stale log selection and incorrect diagnostic switch also cost runs. | Hold. The skipped intermediate judgments could serve other callers. |
| 45 · beta1–3, warm repeats, dxbeta1/2, final1 | Added a table of beta results to search 38. A probe saw 8,551 hits on 59,581 eligible applications. The initial diagnostic failed CS0103. The growable table keyed by body, frame, substitution and up to two arguments saved 2.85% warm CPU. | Reject. Larger applications still bypass the persistent table and lose sharing. |
| 46 · diag1–3, share1/b/w, verify1, clean1 | Reuse the abstracted parameter, motive and minor domains when closing recursor types and rules. All 2,869 recomputed domains matched. Classic traversal fell from 586,062 to 503,096 steps. Warm CPU fell 0.18%. The first tagged diagnostic failed CA2019. | A small opportunity on this prefix. The mutual and nested paths need separate coverage. |
| 46 · iotadiag, timediag/2, phase1–3, viaV3 | Classic recursive reduction fired 88 times and used 2,623 traversal steps. Replacing it was deferred. The first phase edit failed. Routing sort checks through direct value inference reduced allocation about 20% but increased warm CPU 5.71%. | Reject the direct route. Creating separate checking sessions costs work. |
| 47 · pub1, pub1w, pub2w, pub2w5, finalcold, finalwarm | After checking a lambda against its consumer's expected type, store that type as the inferred result for later consumers. The final version restricted publication to empty substitutions, no absent reads and closed expected values for closed lambdas. Warm CPU fell 2.36% and fuel fell 2.84%. | Reject. A second consumer can now pass a conversion the kernel would reject directly. |
| 47 · pub2cnt, nopubcnt, attr1–3 | Of 26,712 stored judgments, the diagnostic recorded 4,374 hits including 1,083 comparisons with a different expected type. Disabling publication reduced the fuel saving to 1.17%. Of 293,427 application inferences, 5,609 used a cached open prefix. | Deferred replay of the binder program for those prefixes. The 974 open application comparisons using at least 64 fuel accounted for 131,601 fuel and warrant separate study. |
| 47 · nolamtab | Removing the separate cache of successful checks against specific expected types added 5,158 fuel relative to the final version. | No improvement. |
| 48 · null1, census1–6, diagtime1/2 | In the first 8,000 checker declarations, 1,783 of 263,592 parameter subset checks failed. The 55,457 unfolds covered 1,516 constants. Two probes missed their reporting sites and census3 failed CS0123. | No optimization built. These counters gave little reason to specialize individual definitions or record smaller parameter sets. Fuel per input term does not bound the savings from sharing. |

### A successful check cannot replace the inferred type

Search 47 addressed the sharing regression from search 35. Both
eight-worker builds accepted `con-leche`. The worst declaration went
from 23,629,272 to 23,537,481 traversal steps. The trial failed one of
1,964 V3 tests on Lean 4.36.0. After a lambda with domain `A` was
checked against a consumer expecting `AliasA`, inference returned a
type with the alias in place of the original domain.

The warm one-worker Cachegrind counts at `6fcadb1` went from
3,334,780,690 to 3,292,154,025 on 10k (−1.28%) and from
3,728,195,793 to 3,684,370,314 on arithmetic (−1.18%). I stopped
both 25k runs after reproducing the verdict change. No gain from this
trial counts toward submission progress.

This changes verdicts. I took the declarations through `Q` in the
Arena's `bugs/proj-of-subst-prop` export. With its terms `a`, `b` and
`c`, let `A`, `B` and `C` represent `a = a`, `a = b` and `a = c`.
The checker accepts A against B and B against C, but rejects A against
C. I passed the same identity lambda on A twice to a function expecting
an endofunction on B followed by one on C. The control rejected the
second argument. The trial reused the first expected type and accepted
the declaration. Reversing the two expected types made both builds
reject. These were local variations of the export.

The [self-contained regression](../tests/Diesis.Tests/ValueCheckerTests.cs)
`Shared_lambda_arguments_do_not_chain_nontransitive_conversions`
recreates the three comparisons with a recursive proof and a recursor.
An initial nonrecursive fixture failed to separate the endpoints.
The recursive version passes on the default and V3 kernels and fails
on the trial. Keep the actual inferred judgment available for new
consumers. A cached check against one particular expected type can
only answer that same question.

### Round six cross-checks

I remeasured the five other candidates against V3 at `6fcadb1` with
one worker and tiering off. Both passes accepted in every run. The
table gives warm Cachegrind guest instructions. These samples do not
measure full Mathlib retired instructions.

| Search | First 10k | Arithmetic |
| --- | ---: | ---: |
| Control | 3,334,781,311 | 3,728,194,872 |
| 41 | 3,257,749,661 (−2.31%) | 3,500,504,854 (−6.11%) |
| 42 | 3,294,310,718 (−1.21%) | 3,604,054,018 (−3.33%) |
| 44 | 3,319,907,336 (−0.45%) | 3,721,431,137 (−0.18%) |
| 45 | 3,365,235,316 (+0.91%) | 3,736,179,393 (+0.21%) |
| 46 | 3,316,325,482 (−0.55%) | 3,714,144,793 (−0.38%) |

The control and searches 41, 42, 44 and 45 accepted `con-leche` on
eight workers. In that order, total fuel was 52,231,755, 47,129,525,
51,830,229, 51,894,113 and 52,644,980. The same declaration was the
most expensive in all five runs. Its traversal took 23,629,272,
21,717,157, 23,555,681, 23,477,459 and 24,937,778 steps.

I counted entries into `ReduceClosedInScratch` separately. The control
and searches 41 and 42 entered once each on 10k and six, one and five
times respectively on arithmetic. The probes preserved fuel and verdicts.
The algorithms also differ in what they unfold and memoize, so this
does not isolate the cost of switching. A useful next experiment would
keep the single-step unfolding result and measure branch selection with
checker-local storage while preserving the caller's charges.

On Lean 4.36.0 the control and 41, 42, 44 and 46 passed all 1,968 V3
tests. The first suite runs misplaced the test project and failed five
script lookups per build. I reran every suite inside the source tree.
Search 45 failed only the two new sharing cases at arities 3 and 33.
With 14 layers it visited 376,859 and 1,359,869 nodes respectively.
The beta table holds at most two arguments, but larger applications
still took the shortcut. Arity 1 and 2 passed. All four cases also
passed on the default kernel. When a key cannot represent a call, the
fallback must retain sharing for that call. No round six change was
adopted.

### Work inside the scratch stores

Counting switches alone overstated the opportunity in arithmetic.
In a separate diagnostic build at `b9995e3` I sampled `_fuelBurned`
before renting scratch stores and after returning both stores in
`ReduceClosedInScratch`. I counted only outer calls to avoid double
counting. The same three builds accepted each input on one worker.

| Input | Search | Calls | Fuel inside | Total fuel |
| --- | --- | ---: | ---: | ---: |
| 10k | Control | 1 | 77 | 1,313,523 |
| 10k | 41 | 1 | 174 | 1,277,716 |
| 10k | 42 | 1 | 77 | 1,313,491 |
| 25k | Control | 24 | 7,932 | 5,995,991 |
| 25k | 41 | 13 | 4,642 | 5,458,014 |
| 25k | 42 | 24 | 8,004 | 5,863,822 |
| Arithmetic | Control | 6 | 2,587 | 1,632,413 |
| Arithmetic | 41 | 1 | 390 | 1,556,391 |
| Arithmetic | 42 | 5 | 2,501 | 1,654,890 |

Of the 76,022 fewer fuel units in search 41 on arithmetic, only
2,197 (2.89%) came from the difference inside these calls. On 25k the
corresponding difference was 3,290 out of 537,977 (0.61%). Search 42
saved 132,169 fuel units on 25k with the same switch count and 72 more
units inside. Look for the difference in work outside the scratch
stores, including branch construction and how it is charged. These
counts cannot distinguish downstream cache effects or measure the
instructions spent copying values.

## V4 shared calls and domain checks

Commit `21629b6` adds an opt-in kernel. Build the CLI with
`dotnet publish src/Diesis.Cli -c Release -p:DiesisV4=true`.
V3 at `195328d` was the control. A new call frame replaces repeated
environment pushes when a closed lambda consumes several arguments.
The cached program contains syntax, arity and a mask of the slots read.
An unused binder still occupies a slot. The value store interns the
whole frame so repeated calls can share the evaluation of the body.
Captured lambdas and prefixes wider than the 32-bit mask keep the
ordinary path. The reduction loop also borrows the argument slice from
the append-only pool. Resizing keeps the original array alive for the
duration of the read.

On a checked open application used as a binder domain, verification
and evaluation now use the same closure handle. The checker verifies
the application with its original arguments, reduces its inferred
type to a sort and forces the value through that handle. Only syntax
is shared between stores. Each exact lookup still compares the expression,
environment and substitution, and a judgment hit still observes the
visibility and universe guards. An index collision links to the previous
node in the same bucket. Growth rebuilds those links at the new mask.

### Root trials

Warm guest instructions on one worker, tiering disabled, second pass.
The samples are the same hashed inputs as campaign `20261219c` in the
[progress tracker](submission-progress.csv).

| Trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| V3 | 3,334,784,206 | 13,023,464,413 | 3,728,245,086 |
| Calls and borrowed slice | 3,334,152,379 | — | 3,718,041,089 |
| V4 including domain checks and exact index | 3,326,009,045 | 12,843,744,761 | 3,711,319,606 |
| V4 plus first-child cache | 3,328,057,841 | 12,847,725,506 | 3,709,866,277 |

The initial `frame` build failed with CS1513 at a conditional boundary.
The corrected `calls` build barely changed 10k. The first combined
`graph` trial accidentally removed probing in the separate push index
during growth. Inspection caught it and all three jobs were stopped.
Their counts are excluded. The corrected `exact` build is V4. The
`child` variant cached the first child in the parent and split the
environment lookup. It lost on two inputs and was dropped.

Against V3, V4 saved 0.26%, 1.38% and 0.45% respectively. Fuel rose by
34, 49 and 8. A change of representation affects sharing and can move a
caller across a tight work budget. The combined measurement does not
isolate how much each of the last two changes contributed.

### Validation

All 1,975 V4 tests passed for each of Lean 4.36.0, 4.37.0 and 4.37.1.
On 4.36.0 the default passed 1,948 and V3 passed 1,975. Reversing
slot order broke three tests and dropping collision links on growth
broke two. Tests exercise computed domains, wrong arguments, frame
boundaries up to 65 binders and every inserted key after growth.
The local V4 binary matched the archived exits and counts on
all 278 hash-verified files, including 150 required accepts, 98
required rejections and 30 corner cases.

The pilot ran submission, V3 and V4 concurrently. CPU / elapsed seconds
are retained here because parts of the rotation overlapped replay and
unit tests. All three pilot rounds are excluded from the tracker.

| Pilot | Submitted | V3 | V4 |
| --- | ---: | ---: | ---: |
| 0 | 400.43 / 69.22 | 254.08 / 54.05 | 240.94 / 52.54 |
| 1 | 425.66 / 73.67 | 267.51 / 69.82 | 265.52 / 58.53 |
| 2 | 400.00 / 90.72 | 292.34 / 61.34 | 285.19 / 60.24 |

## Round 7 · V3 at b9995e3

Searches 49–50 used 25k, 51–52 arithmetic and 53–56 the 10k prefix.
All comparisons below are native screens or diagnostic counts. The
[paired rows](experiment-log.csv) include instrumented builds. The
[submission tracker](submission-progress.md) excludes these trials.

* **49, repeated work across sessions.** Fingerprints of expensive
  outer conversions recurring after a reset covered 3.6% of fuel at
  a threshold of 16. Repeated closed judgments covered 1.8%. The
  categories overlap. Hash equality cannot certify a conversion.
  Diagnostic builds E, G and L hit CA1834, CS0162 and CA1822. N
  corrected M's histogram.
* **50, reduction density.** Large declarations incurred about 19
  times the variable-headed beta steps and 14 times the closed
  reduction steps per source node of smaller declarations. Increasing
  the deep-read cache to 65,536 slots cost 1.43% CPU with identical
  fuel. Switching to scratch at 64 steps cost 17.20% CPU and 359.63%
  more allocated bytes. Copying and losing sharing outweigh the benefit
  of a smaller store. Diagnostic errors included CS0105, CS0123 and
  CA2211.
* **51, rule execution and branch selection.** The combined trial
  left lazy delta alone, constructed only demanded hypotheses and
  charged skipped steps. A diagnostic compared 28,297 rule results
  and 21,194 selected reducts to ordinary execution with zero id
  mismatches. Five warm pairs gave −3.54% median CPU, −0.65%
  allocation and +0.44% fuel. Cold CPU rose 0.63%. The rule alone
  saved 1.84% warm CPU. The final build directory contained that
  narrower trial. The combined patch remains unmerged. Its recursive
  cost estimator traverses shared arguments without a memo or stack
  check and can write a cost to the shared failure sentinel. These
  risks rule it out even with the encouraging sample agreement.
* **52, arithmetic work.** Reduction caused 43% of evaluator calls.
  In 23,241 lambda re-inferences, 22,698 already hit a one-unit
  cache entry. The two closed Boolean evaluators together took roughly
  12% of warm CPU. These are estimates from diagnostics. An incomplete
  stage1 edit built, and cbool1 and iota1 failed with CS0219 and CS0592.
* **53, alternative environments.** Testing four or 32 additional
  environments for agreement saved 1.26% or 1.63% fuel. Four candidates
  cost 4.28% more warm CPU and about 7.4% more allocation. The first
  diagnostic failed to dump its counters. V4 follows bucket links
  only for exact identity.
* **54, indexing by expression first.** Dense per-expression heads cut
  warm CPU by 2.92% but added 11.21% allocation and require up to
  eight bytes per term per worker. Hashed heads cost 8.47% more
  allocation and moved CPU by −0.38% and +0.07%. Both versions saved
  0.57% fuel. Neither advanced.
* **55, dependent lambda checking.** The final open-lambda trial
  retained the exact inferred type. Warm CPU fell 0.96% and fuel
  fell 2.25% while allocation rose 5.95%. Exclude the undercharged
  lamchain1w and variants comparing a closed lambda to a live consumer
  inside the reset binder scope. Locals can alias there. Two pattern
  builds failed with CS8352 and CS0103.
* **56, evaluator overhead.** A 16k deep-read cache cost 1.73%
  more warm CPU. Removing it cut CPU 0.67% and increased elapsed time
  2.13%. Neither result resolves the timing noise. The diagnostic
  found 136 repeated failures out of 1,021, costing about 0.2 ms.
  The first failure-key build hit CS0165.

### Quick V4 control

At `402536b` the quick screen froze V4 on 10k in 29.23 seconds.
A same-source rebuild and one warm comparison took 12.63 seconds.
Both assemblies had the same SHA-256 and each pass reported 9,541
checked, three assumed and 1,313,557 fuel. The identical controls
differed by 0.5% CPU and 0.1% elapsed on that run. A single native
pair at this scale is weak evidence for a small gain.

## V5 demand propagation and reduction dispatch

Build with `-p:DiesisV5=true` or initialize the quick screen with
`--kernel v5`. V5 at `5e82472` keeps V4's checking rules and per-store
closure graph. The default build is unchanged. See the
[submission comparison](submission-progress.md) for full runs.

### What demand means

Consider `make (pair (pair x y) x)` where `pair : Prop → Prop → Prop`
and `make : (z : Prop) → P z`. Neither argument occurs in the result
type of `pair`. Both occur in the **value** that `make` needs. V4 stopped
constructing the value during verification at the first independent
binder. The caller then walked the application again.

V5 propagates the caller's demand through the argument checks. A
complete constant application can publish its exact value from the
slots already in hand. Verification still checks every argument and
records the inferred type separately. A partial walk, a checked
prefix or a computed head can still require the ordinary evaluator.
Closed calls without demand still leave unused slots empty. The order
of evaluation and sharing can change fuel and the point where a tight
budget stops a check. The caller's limits and stack checks still apply.

The graph lookup now uses the syntax already in hand to compare
bindings. It checks the expression and effective universe substitution,
then compares the captured values on just the indices used. Indices
outside the inline mask use the existing full support computation.
A failed match uses the exact collision chain. Frame reads handle
the first binding and dense slots directly. Reduction reads cached
results before entering the loop and checks recursor, quotient and
natural operation eligibility before entering the respective handlers.
Visibility reads and the order of rules stay in place.

### Which parts paid for themselves

One warm pass under Cachegrind on one worker with tiering off, including
reading. Counts are guest instructions. Each row starts from the named
parent. Both passes of every measured input accepted with matching
declaration counts. A first publish of the selector collided with a
generator filename. Renaming the generator allowed the finished build
to publish.

| Trial | Parent | 10k | 25k | Arithmetic |
| --- | --- | ---: | ---: | ---: |
| V4 `556ea86` | | 3,326,188,415 | 12,844,312,464 | 3,711,320,582 |
| Argument offset in application syntax | V4 | 3,372,253,492 | — | 3,766,514,520 |
| Graph and frame lookup | V4 | 3,316,962,287 | 12,785,804,347 | 3,694,241,716 |
| Direct recursor selector | Lookup | 3,316,844,346 | 12,794,024,172 | 3,692,939,750 |
| Reduction dispatch | Lookup | 3,297,156,028 | 12,640,317,436 | 3,661,705,303 |
| V5 with propagated demand | Dispatch | 3,247,455,944 | 12,449,550,864 | 3,614,246,711 |

Dropped the offset and selector. The selector added fuel on fallback
and lost on 25k. Propagating demand alone saved 1.51%, 1.51% and
1.30% over dispatch in this sequence. Search 63 measured 196,278
open evaluation misses on closures already checked in V4 on 10k.
Propagating demand reduced that to 89,510. The combined V5 build
saved 2.37%, 3.07% and 2.62% against V4.

### Where the same result comes from

A separate V5 diagnostic tagged the first observed source and path of
each returned value id within its store lifetime. It observed ordinary
and reverse application evaluation after memo misses, plus applications
published directly by verification. A new allocation clears its tag.
An existing id with no tag counts as a first observation. A repeat
records whether the first expression id matched. This counts returns
including nested ones. It measures neither avoidable instructions nor
distinct proofs. An arbitrary head can reduce to a previously seen
value without constructing an application at all.

On one eight-worker Mathlib check, 155,649,573 of 256,010,353 observed
returns repeated an id. Of these, 124,220,496 came from a different
expression than the first observation. 85,853,727 changed paths,
counting the five rows below separately. The categories overlap.

| Returning path | Total | Repeat, same expression | Repeat, different expression |
| --- | ---: | ---: | ---: |
| Reverse, constant head | 107,181,170 | 23,880,455 | 62,307,884 |
| Reverse, other head | 5,279,428 | 447,815 | 4,317,981 |
| Ordinary, constant head | 104,516,218 | 5,978,133 | 35,805,329 |
| Ordinary, other head | 13,504,233 | 904,536 | 8,804,413 |
| Direct publication | 25,529,304 | 218,138 | 12,984,889 |

Reverse evaluation instantiates expressions against a slice of
arguments, including declaration result types and argument domains.
Of its 107.18 million constant applications, 39.44 million first
appeared in direct publication. That gives a concrete producer and
consumer to connect. A larger syntax cache cannot identify those
cases in which the expression ids differ.

In another full run, 107,197,977 such reverse results included
266,985 already in the register slice, another 922,713 in cached
types of registers and another 2,500,849 among immediate application
arguments of registers. Together that covers only 3.44%. A separate
8,192-slot table indexed by head value predicted 62,853,477 results
(58.63%) by id. On 10k it predicted 144,503 of 263,788 (54.78%).
These predictions were taken **after** evaluating children. In
particular, a hit does not establish that a proposed fast path can
find or verify it cheaply on entry. Any reuse must check the full
universe instance, arity and argument ids. A previous successful
conversion cannot substitute for identity here. Neither diagnostic
altered a checking decision.

### Validation

The opt-in kernel passed 1,981 tests on each of Lean 4.36.0,
4.37.0 and 4.37.1. V4 passed 1,981 and the default passed 1,954
on 4.36.0. A mutation reading the first dense slot for every index
broke the new frame test. Reversing published arguments initially
escaped detection because checking the statement primed the very
same syntax. Giving the statement a beta-equivalent expression
caught all five mutated cases across binder distances 1, 10, 11,
31 and 64. All suites were rerun after the correction. The same
release binaries used for the measurements matched archived exits
and counts on 278 hash-verified inputs, including all 150 required
accepts, 98 required rejections and 30 corner cases.

### Testing the high hit rate

I tried forwarding the last application published for each head to
the reverse evaluator's compiled constant programs. The trial checked
the exact head value, argument count and entire argument slice before
returning the candidate. It still had to gather the operands, maintain
the table and compare the slice. This is a narrower path than the
postorder predictor above. Search 57 also looked promising in native
timing on V4, so I applied its unchanged patch to V5. Both trials
accepted every sample twice. Both raised instructions on all three.

| Trial over V5 | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Latest result | 3,255,286,038 (+0.24%) | 12,498,195,175 (+0.39%) | 3,626,342,588 (+0.33%) |
| Shallow calls from argument slices | 3,252,815,087 (+0.17%) | 12,566,095,051 (+0.94%) | 3,697,845,145 (+2.31%) |

The current interner already returns the same id for an exact match.
A replacement must also remove work **before** interning. In particular,
a hit after gathering the whole spine saves only the hash and probe.

### Does a shared syntax store explode under binders?

The independent proposal is to intern both the exported syntax and
inferred types in a single de Bruijn term store. Looking up a variable
at index `i` lifts its domain by `i + 1` under the current binders.
This could replace evaluating a type into values solely to compare
it to syntax already in the export. A proposal for a single worker
with permanent tables, a new reader and a new conversion machine
put the total at 185–265 billion instructions. That is an unverified
design budget. No measurements here establish it. We would still
need resource accounting, cancellation, a complete fallback, precise
visibility and scope, and separate verified judgments. The 4.5× goal
requires at most 295.52 billion full-file retired instructions.

I measured one potential failure mode on the complete Mathlib export.
The census reads the known export layout, follows every closed binder
into its open body and resets context at closed subterms. It interns
context chains by parent, raw domain id and optional let value.
It visits each open node and chain pair once. Variable occurrences
request a lift of the domain from the corresponding chain entry.
A memo keyed by source id, shift and binder cutoff skips repeated
lift work, with no work below a term whose loose variables are all
bound. This is a static workload model. It includes unused syntax
and excludes additional contexts and substitutions created at runtime.

| Static count | 10k | 25k | Mathlib |
| --- | ---: | ---: | ---: |
| Export terms | 784,177 | 2,438,940 | 107,037,712 |
| Applications | 613,320 | 1,988,892 | 91,561,354 |
| Open terms | 731,725 | 2,268,524 | 102,619,785 |
| Contexts | 71,897 | 208,165 | 7,359,541 |
| Open term and context pairs | 1,335,124 | 4,887,686 | 246,540,130 |
| Application lifts | 250,538 | 680,218 | 43,057,070 |
| Other composite lifts | 26,245 | 70,686 | 1,936,458 |

Counting those 44,993,528 composite lift operations as new nodes
would almost reach the design's proposed 45 million cutoff. I ran
a second census that indexed **all** exported applications by their
two exact child ids before lifting. It reproduced the first census
counts and broke the 43,057,070 application lifts down as follows.

| Application returned by lifting | Count |
| --- | ---: |
| Existing export pair | 29,852,524 |
| Previously constructed pair | 2,012,603 |
| New pair | 11,191,943 |

With immediate variables and no sharing credit for other composite
kinds, that leaves 13,128,401 new composite nodes. At 16 bytes each
that is about 200 MiB before indexes. The census also created two
variable ids. Indexing the entire file in advance gives a streaming
reader credit for future terms. Storing the raw binder chain on every
memo key has the opposite problem. On this model there are 2.40
contexts per open term on average. The census itself used about
10 GiB including the sets of visits and lift keys. That is not a
measurement of kernel memory.

The result supports testing **one term identity across phases**.
Measure the cost of deriving and interning types against the export
prefix actually loaded. Compare exact-id hits and lift costs as the
prefix grows. Start with a side calculation on checked declarations
and validate against the existing checker. Keep conversion for every
non-identical pair and never use equality of evaluated values to
certify an unchecked expression.

## Round 8 · V4 at 556ea86

Searches 57–58 used 25k, 59–60 the arithmetic sample and 61–64
the 10k prefix. [The ledger](experiment-log.csv) reports native screens,
including diagnostics. These trials overlap. Only independently
validated builds enter the [submission tracker](submission-progress.md).

* **57, lambda calls from argument slices.** For closed lambdas with
  shallow application bodies, use reverse evaluation instead of
  interning a frame. Frame interns went from 489,551 to 38,925 and
  closure creations fell 19.5% in the diagnostic. The final warm
  median changed CPU by −5.03%, allocation by −0.73% and fuel by
  +0.38%. Extending it to one-argument calls hardly changed work.
  The first inclusive timer double counted recursive calls and
  diag10 hit CS0136. A depth bound on source syntax alone cannot
  bound repeated calls through a variable substituted by a lambda.
  Losing the body memo at that boundary needs adversarial testing.
* **58, prechecking complete telescopes.** A separate version
  scanned ahead before propagating demand. It fused 205,252
  applications and removed 8.1% of evaluator entries on 25k.
  Warm CPU fell 0.5%. Matching multiple compound children
  succeeded in 13,728 of 28,685 attempts. Together the two
  changes moved CPU +0.1%. V5 tests demand inside the existing
  walk without scanning ahead.
* **59, replacing environment pushes and merging memo fields.**
  A virtual push succeeded in 13,669 of 179,838 attempts and cost
  0.87% CPU. Combining node and memo fields moved CPU by +0.06%.
  Neither changed fuel. The attempted builds included CS8602 and
  CA2014 failures. Negative caching of blocked reductions was set
  aside due to visibility changes.
* **60, compiled branch selection.** The plan applied to 23,642
  of 81,828 unfold calls. Warm CPU moved −1.04%, cold CPU +0.24%
  and fuel +1.72%. The flat charges cannot reproduce memo-dependent
  costs and the differential check was unfinished. The estimated
  opportunity in combining adapter beta steps was below 0.3%.
* **61, remembering inferred results.** A signature key found
  182,523 repeats among 269,585 tails. Saving about 3.3 visits per
  hit cost 0.77% CPU. Priming a body judgment under the same local
  saved 1.47% fuel and left CPU within 0.02% of control.
* **62, recognizing type patterns.** Peeling identity wrappers
  matched 21,118 of 23,540 attempts and raised warm CPU 0.74%.
  Most avoided comparisons were already cheap. Matching one
  instantiated Pi body against the other syntax succeeded 1,372
  times in 10,173 attempts. CPU moved −1.90% and fuel −0.13%.
  Build failures included CS0123, CS0162 and CA2014.
* **63, joining verification to evaluation.** Passing demand
  through independent binders cut warm CPU about 1.5% with four
  repeats. V5 independently measured this mechanism above.
  A second trial cached result types by live slots. It bypassed
  393,330 visits but only 24 open misses beyond demand propagation.
  Warm CPU ranged from −0.63% to +0.44% and allocation rose 1.07%.
  A first diagnostic failed to reset its table between stores,
  causing 24,196 spurious disagreements. The corrected count was
  zero. A zero-repeat option was invalid.
* **64, inductive admission.** Routing closed checks to the value
  kernel cut allocation 4.26% but warm CPU moved from −2.96% in
  three repeats to +1.07% in five. Timing instrumentation itself
  distorted the estimate. The second analysis estimated ceilings
  on isolated operations. It yielded no second implementation.

## Round 9 · competition on V5

The control is V5 at `c10cc43`. The kernel and tests are identical
to `5e82472`. Each entrant has its own native screen. To compare
designs, rebuild the production patch on this control and count the
second check in one process with one worker and tiering disabled.
Use the same [three inputs as V5](submission-progress.md). Check
the input hashes, both verdicts, declaration counts, inductive and
recursor reports and process exit for every measurement. Compare fuel
separately. Negative changes below mean fewer guest instructions.
A native screen and a warm instruction count answer different questions.
Only direct full-file comparisons belong in the cumulative tracker.

### Parent entry

| Change from V5 | 10k | Arithmetic |
| --- | ---: | ---: |
| Hash application arguments two words at a time | +0.044% | +0.067% |
| Keep the expected register value for conversion | −0.190% | −0.165% |
| Move uncommon calls out of the hot methods | −0.460% | −0.573% |
| Merge the absent-read flag on return | −0.041% | −0.035% |
| Split evaluation hits and simplify closure dispatch | −0.158% | −0.030% |
| Compile one compound operand in an application | −0.068% | −0.025% |
| Register conversion and uncommon calls together | −0.612% | −0.701% |

A failed identity comparison need not interpret the domain again.
The binder already names the register. Charge the bound-variable
traversal and pass its value to ordinary conversion. The inferred
type still comes from checking the actual argument. Keep eager
reduction scoped to that call and move exceptional exits and the
constant cache miss out of the inlined code. All stack, step,
visibility and cancellation checks remain in order. The optimized
`InferApp` listing shrank from 10,493 to 9,163 bytes. The amount
of work charged stayed the same on all three inputs.

On 25k the combined entry used 12,356,191,332 guest instructions
against 12,449,578,442 (−0.750%). Warm native medians moved −0.4%
CPU and +0.1% elapsed with the same allocation. This timing was
inconclusive. Each Lean profile (4.36.0, 4.37.0, 4.37.1) passed
1,984 tests. Bypassing conversion and reversing the cancellation
condition in a fault build failed all three new cases. They cover
alias conversion, two incorrect argument positions and the order
of fuel exhaustion, cancellation and retry.

The parent entry matched all 278 hash-verified Arena exits and
reports, including all 98 mandatory rejections. Full Mathlib accepted
714,712 checked and four assumed with no failures or declines. The
single replay on four cores with both hardware threads occupied
is correctness evidence only.

### Independent trials 69–72

Each final patch matched its test archive and timed source. The
tests column counts passes on **each** of the three Lean profiles.
Every row below uses a fresh build on the same V5 source. Entries
in the sample columns are guest instruction counts.

| Trial | 10k | 25k | Arithmetic | Tests |
| --- | ---: | ---: | ---: | ---: |
| V5 control | 3,247,361,853 | 12,449,578,442 | 3,614,073,378 | 1,981 |
| Parent | 3,227,502,604 | 12,356,191,332 | 3,588,728,287 | 1,984 |
| 69 · Support and environment agreement | 3,239,867,095 | 12,380,223,063 | 3,611,554,082 | 1,989 |
| 70 · Closure index | 3,244,392,302 | 12,439,195,347 | 3,610,457,297 | 1,983 |
| 71 · Key by captured values | 3,243,441,743 | 12,425,528,434 | 3,607,051,230 | 1,986 |
| 72 · Hash while evaluating | 3,203,611,550 | 12,239,479,752 | 3,565,266,082 | 1,988 |
| Parent and 70 | 3,224,989,472 | 12,347,576,729 | 3,585,453,668 | — |
| Parent, 70 and 71 | 3,216,270,370 | 12,303,272,534 | 3,571,996,150 | — |
| Only the arena changes from 69 | 3,242,672,522 | 12,419,994,326 | 3,609,422,320 | — |

* **69.** Decoding mixed arguments in advance added 0.5% warm CPU.
  Reusing the group hash alone added 0.1%. Over 3.02 million
  environment comparisons on 25k, about 1.15 million first differed
  at variable zero. Recording agreements for distant captures avoids
  doing bookkeeping on those cheap comparisons. The final probe
  agreed with every reference comparison. Retain the guard when
  binding the last variable, since a conservative wide marker may
  otherwise survive. Faults broke seven of the eight new cases.
  Reading support from flags already in hand accounted for much of
  the gain on 10k and outperformed the whole patch on arithmetic.
* **70.** Only 212,326 of 3,477,658 exact graph probes hit on 25k.
  Insertion is the common case. The final design keeps the recent
  slot by reference across an exact miss. Nearby expression ids at
  a fixed environment tend to use nearby buckets. Reference and
  trial agreed on all probes. Both new tests detected a lost slot
  on growth. Storing one id in the environment instead could leave
  a stale id after reset. Even 512k recent slots would have displaced
  1.96 million entries, limiting the benefit of indexing only spills.
* **71.** A closed prefix continuation needed an explicit width
  after CS1061 and saved 0.1% warm CPU. The final design keys small
  closures by one or two exact value ids for an empty substitution.
  Wide support must take the ordinary path. Dropping that guard
  let a bad middle argument through and failed a new test.
  Arithmetic avoided 48,226 closure allocations and used 1.04% less
  fuel but saved only 0.19% of instructions. On 25k the fuel saving
  was 108,180 with a similarly small instruction gain.
* **72.** Memoizing binder steps increased warm CPU by 2.6% and
  fuel by 4.3%. Restricting hits to open compound arguments still
  increased CPU by 1.6%. The alternative shares a constant-headed
  application walk between registers and ordinary environments.
  It computes the existing hash in argument order while filling
  the spine. Interner hits still compare every operand. The initial
  generic version needed an explicit span field after CS9110. The
  mixed operand cache hit CS1061 and then increased CPU by 1.3%
  after the width fix. Reusing its storage cost the same. Four
  new tests failed when the last argument was left out of the hash.
  At unchanged fuel the final version saved 1.35–1.69% on all three
  samples, the largest improvement among these five individual entries.

### Combining the first five entries

The first combined graph uses 70's new hash and passes the recent
slot through insertion. For 71's exact captured keys, insertion
writes to a private local instead. Publishing a tagged value in the
recent table would let the next caller read it as an environment.
The full combination adds 69's wide agreement table, store epoch
invalidation and arena changes. It leaves out 69's alternative hash.
Both variants use the parent's changes and 72's application path.

| Combination | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Without agreement table | 3,172,023,256 | 12,086,366,428 | 3,524,436,950 |
| With agreement table | 3,161,190,831 | 12,016,831,041 | 3,516,920,218 |
| With agreement table vs V5 | −2.65% | −3.48% | −2.69% |
| With agreement table vs submission in campaign 20261219d | −39.52% | −40.20% | −49.04% |

This is a direct comparison to each baseline. Fuel was the same
in both combinations as in 71 alone. The larger saving at identical
fuel illustrates what the step count misses. Two separate loops over
a spine and a single loop that hashes while evaluating it can have
the same step count. The agreement table was more useful here than
the difference between 69 and its arena changes alone suggested.
That comparison also changes the hash. Only the two combined rows
isolate the agreement path under the shared hash.

The full combination matched all 278 replay exits and reports,
including full Mathlib and the 98 mandatory rejections. The first
combined test patch inserted two methods inside an existing test
(CS0106). Merging insertions by original line number fixed the test
layout. The suite wrapper compared the production sources against
the measured build before testing.

All 2,006 tests passed on each Lean profile. The archived combined
patch against `c10cc43` has SHA-256
`71e092c3bd598a956ebf43baecd9b08608abea1bbe77bfbe3d33cf661aef36c5`.
The first comparison ran V5 and the combined build concurrently
with eight workers each and a 16 GiB limit per process without swap.
The builds swapped even and odd CPUs 16–31 after each pair. The first
four rounds used the same full Mathlib export as campaign 20261219d.

| Round | V5 CPU s | Combined CPU s | V5 elapsed s | Combined elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 1 | 254.72 | 250.25 | 56.11 | 55.61 |
| 2 | 251.26 | 254.85 | 54.70 | 54.96 |
| 3 | 269.21 | 241.82 | 57.99 | 53.50 |
| 4 | 256.04 | 258.81 | 56.70 | 57.22 |

CPU fell 2.47% and elapsed time fell 1.87% on the means. The
median paired changes were −0.34% and −0.21%. Round 3 alone
accounts for more than the whole mean improvement. Both builds won
twice. Peak memory averaged 1.52% lower and fuel fell 0.43%.
The full-file timing evidence is inconclusive. All eight runs
matched the reference counts.

The second comparison replaced V5 with a fresh Release build of
the submitted checker at `79909545`. It kept the same CPU rotation,
resources and input. The two comparisons ran at different times.
Compare each entry only to the other build in its own pair.

| Round | Submitted CPU s | Combined CPU s | Submitted elapsed s | Combined elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 1 | 438.98 | 250.60 | 77.17 | 55.82 |
| 2 | 396.62 | 235.65 | 68.13 | 53.21 |
| 3 | 396.96 | 232.98 | 66.97 | 51.00 |
| 4 | 389.04 | 231.30 | 66.68 | 50.94 |

The combined candidate used 237.63 CPU seconds against 405.40
(−41.38%) and 52.74 elapsed seconds against 69.74 (−24.37%).
It won all four pairs on both measures. Peak memory averaged
5,902,214 KiB against 5,391,815 KiB (+9.47%). All eight runs
matched the reference counts. This measures cumulative performance
for an experimental combination. It does not establish a new Arena
rank, a full-file instruction count or a win over V5 on elapsed time.

### Trial 67 · nested projections through recursors

**Reject the submitted trial.** It could accept a proof of an
unrelated proposition. The fault was in the experimental patch.
The V5 control and the first five entries combined do not include
its shared projection state.

* A two-pass arithmetic census found only 910 exact repeats in
  283,410 core reductions and 100 in 208,884 conversion bodies.
  Of 26,704 projections requiring reduction, 18,464 selected fields
  from `PProd`. The trial evaluated only the selected constructor
  argument when a recursor's minor premise built the record.
* Four initial tests exceeded the expected traversal bound. Limiting
  a fallback to actual constant minors fixed those tests. All 1,996
  then passed on each Lean profile. Two mutations broke 55 and 65
  tests. An earlier attempted mutation made no change.
* The checker kept the requested structure and field on the checker
  instance. Reducing a recursor's major premise can reduce another
  projection before the outer step reads the field. The inner request
  overwrote the outer index. Clearing the pending flag at entry did
  not protect the saved index.
* The [regression test](../tests/Diesis.Tests/ValueCheckerTests.cs)
  makes both inner fields contain a box holding proposition P.
  The outer pair has P at the requested index and Q at the other.
  Unboxing the selected field makes the goal P. The trial accepted
  a proof of Q for either choice of outer index. Both cases fail on
  the tested trial and pass when the demand travels as a local
  argument to that reduction step. The five related rows in the
  native log are marked `invalid-checker`. Their diagnostic counts
  cannot support a speed claim.
* The repaired variant preserved the original argument and field
  order on six additional cases including nested equality proofs.
  It reduced arithmetic fuel by 7,182 steps on its own. Added to the
  first five entries, it saved 2,285 steps on arithmetic while
  slightly increasing instructions. This is another case where the
  computation being avoided was cheap relative to the extra tests.

| Repaired trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Alone, guest instructions | 3,244,949,535 | 12,425,702,509 | 3,609,278,012 |
| Change from V5 | −0.074% | −0.192% | −0.133% |
| Added to first five | 3,157,212,648 | 11,993,277,049 | 3,517,814,673 |
| Change from first five | −0.126% | −0.196% | +0.025% |

The small mixed effect and a second copy of the rule for switching
to scratch storage argue against carrying this path into the current
combination. No full-file gain is attributed to it.

The repaired trial passed 2,000 tests on each Lean profile. The
permanent two-case test ran separately against the faulty and
repaired versions. With it, the Lean 4.36.0 suites passed 1,956
tests on the default build, 1,983 on V5 and 2,008 on the first
five entries combined.

### Final selection for opt-in V5

Keep the parent entry and trials 69–72 together. They reduced warm
guest instructions on all three inputs, preserved the ordinary
conversion fallback and matched the archived verdicts. Trial 72
alone was the strongest individual result that improved all three
inputs. Trial 65 won on 25k alone. It also illustrates why the
largest single saving on one input is a poor selection rule.

Each final build below used the same V5 control and meter as
69–72. The percentages are changes **from V5**. The arithmetic
sample includes dependencies. The three samples overlap.

| Variant | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 65 · Closed judgments across sessions | +0.31% | −3.06% | −0.003% |
| 66 · Defer a matched argument's result type | +0.79% | +1.86% | +0.57% |
| 68 · Compare delayed bodies | −0.49% | +0.53% | −0.55% |
| **Selected five** | **−2.65%** | **−3.48%** | **−2.69%** |
| Five plus 65 | −2.23% | −7.07% | −2.55% |
| Five plus 68 | −2.75% | −3.11% | −2.82% |
| Five plus 65 and 68 | −2.42% | −6.86% | −3.01% |

* **65.** Interning closed values structurally allowed successful
  conversions to survive a session reset. On 25k, keeping only
  conversion hits saved 8.1% fuel. Keeping only checked expressions
  saved 1.6%. The combination saved 9.0% fuel and 3.06% instructions.
  Extending the keys to open terms added 9.4% cold CPU. Trial
  `clean1` accidentally required several invalidation conditions
  to hold together. Its ledger row is excluded. The final version
  also discards retained results after a refusal, since otherwise
  an earlier success could defeat a retry's low fuel ceiling.
  Each profile passed 1,992 tests. Six separate faults were caught.
* **66.** Of 307,621 attempts to check a producer directly against
  its consumer, 190,674 deferred the result type. Another use needed
  the type 45,907 times. The extra syntax walk and later work raised
  both fuel and instructions on every input. A separate probe of a
  256-slot environment memo reported 25 stale answers. Keep the
  existing checks. Each profile passed 2,010 tests, and five fault
  builds failed tests.
* **68.** Deferred application results raised arithmetic fuel 7.0%
  and warm CPU 2.8%. Comparing lambda and Pi bodies directly with
  a 128-node limit helped arithmetic, but an unsuccessful comparison
  adds a walk before ordinary conversion. It increased instructions
  on 25k, even in combination. Each profile passed 1,996 tests.
  Five mutations were caught, including treating exhaustion of the
  walk limit as equality.

#### Does retaining closed judgments pay on full Mathlib?

Adding trial 65 to the five saved another 3.72% of 25k guest
instructions. We ran these two builds together twice on full
Mathlib, exchanging the even and odd cores on CPUs 16–31. Each
had eight workers, 16 GiB and no swap. All four runs matched the
archived counts.

| Round | Five CPU s | With 65 CPU s | Five elapsed s | With 65 elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 1 | 228.78 | 240.82 | 48.30 | 49.94 |
| 2 | 228.28 | 241.19 | 48.45 | 50.00 |

Mean fuel fell from 317.35 to 294.87 million. CPU rose 5.46%,
elapsed time rose 3.30% and peak memory rose 2.52%. These two
pairs cannot settle the full-file retired instruction count. Given
the mixed sample results, the full-file timing cost and the added
rules for reusing judgments, leave 65 out of V5.

The most consistent gain came from using facts already available
at the point of use. A register still holds the expected domain,
an argument still in a register can contribute to the spine hash,
and the probed slot is still valid on insertion. These changes
remove repeated reads without extending the lifetime of a proof.
The [cumulative measurements](submission-progress.md) compare the
selected build directly with the submitted checker.

## Round 10 · V5 at ef73ac0

The source at `ef73ac0` includes the five changes selected in round 9.
All entries use Release builds with `-p:DiesisV5=true`. One worker
checks each input twice with tiering off. Cachegrind counts the second
pass after garbage collection. The 10k, 25k and arithmetic inputs
match the hashes in the [submission tracker](submission-progress.csv).
At baseline they cost 3,161,351,000, 12,017,143,717 and 3,516,760,960
guest instructions, respectively. Their fuel counts are 1,297,932,
5,887,359 and 1,615,349. These are overlapping samples. All percentage
changes in this round's instruction tables use that baseline.

### Parent trials

| Change | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Compute the value table growth threshold on resize | −0.22% | −0.29% | −0.27% |
| Move node and spine growth to separate methods | −0.09% | −0.13% | −0.12% |
| Both | −0.31% | −0.43% | −0.39% |
| Pair each value with its memo in one array | +0.07% | −0.39% | +0.07% |
| Paired array plus both growth changes | −0.27% | −0.84% | −0.35% |
| Reserve spine space before allocating the id, with both growth changes | −0.32% | −0.44% | −0.40% |
| Move the arena block lookup to a separate method | +1.84% | +0.76% | +1.56% |
| Remember nonconstant heads in application programs | −0.05% | −0.06% | −0.05% |
| Both lookup changes | +1.78% | +0.71% | +1.52% |
| Pass the root node to application inference | −0.48% | −0.36% | −0.43% |
| Retain the node where the function walk stops | −0.16% | −0.12% | −0.14% |
| Retain both nodes | −0.61% | −0.47% | −0.54% |

* Every interned value consumes one id. The value table starts
  with room for twice the initial node capacity and grows at the
  first insertion reaching 70% occupancy. When the table is as
  large as the runtime allows, the existing id ceiling keeps it
  at most half full. The growth threshold can therefore be computed
  once per table allocation. Node and spine capacity checks still
  run before writing. The final variant reserves spine space before
  allocating the id so a failed reservation cannot consume an id.
* In search 59 the combined node and memo layout had little effect on
  native timing. Here the two 16-byte records share a single array
  and retain separate views. The instruction result depended on the
  sample even after the growth changes. Keep the separate arrays.
* The arena still needs block access for terms outside the contiguous
  loaded prefix. Moving this access out of line increased the count
  most on 10k. Saving a second head classification alone was too
  small to justify a sentinel in the application program.
* Application inference can reuse the node just read to check the
  closure. If the caller needs the value, the same closure still
  receives it. Walking back to the function head also leaves its
  node available. A successful closed prefix replay changes the
  head and must update that reference. Both changes retain the
  original argument checks, large-application fallback and demand
  rules.
* The intermediate store change passed 2,013 tests on each of the
  three Lean profiles. Replacing memo growth with an empty array
  failed the new tests for both compaction and session reset. Each
  found zero where the memo should have held 16,384. The tests
  also fill a store to its configured ceiling and verify that a
  fresh key fails while existing keys still resolve.

The parent entry combines the two retained syntax nodes with
capacity checks and a precomputed threshold. It reserves spine
space before allocating a value and leaves the existing code in
place outside V5. Its 3,132,060,521, 11,907,581,583 and 3,483,584,834
instructions saved 0.93%, 0.91% and 0.94%, respectively. All three
fuel counts were unchanged in every parent trial. The final entry
passed 2,015 tests on each of Lean 4.36.0, 4.37.0 and 4.37.1.
Two cases exercise the same closed function prefix under different
open predicates. All 278 hash-verified Arena inputs matched the
reference exit statuses, counts and verdicts, including 98 required
rejections. Full Mathlib checked 714,712 with four assumed, zero
failures and zero declines.

### Shared work in the four Astra entries

The four searches independently converged on binding lookup and
closure construction. The paired screen rows for searches 77–80
include 42 measurements. Timing was too variable to rank the
changes. Diagnostic builds in these rows include the cost of the
counters and, in some cases, a second implementation for comparison.

* **77** counted 1,020,536 narrow trims on 25k. They wrote 6,362,201
  slots for 3,111,503 live bindings. Only 71,691 trims returned the
  input frame. The final entry hashes during the fill, tracks openness
  there and stores the first 29 sparse support bits in frame metadata.
  Of 834,809 sparse reads, 729,295 had indices in that range. Counting
  lower set bits gives the rank in the sorted pair array. The rest
  use the existing search. Omitting dummy slots from one producer's
  hash broke five new identity tests. The correct entry passed 2,020
  tests per profile.
* **78** found that only 437,295 of 11,911,718 parent links in 25k
  capture probes could use consecutive ids. Sharing positive reads
  with evaluation instead saved 10,426,631 loop iterations in a
  diagnostic with 5,218,608 checked reads and zero mismatches. One
  1,024-slot table uses distinct slots per environment for indices
  1 through 1,023, verifies the environment and falls back on wider
  reads. The candidate passed 2,013 tests per profile. Expanding
  the index range without expanding the table broke three tests.
  A separate reset fault was stopped after 22 failures and is
  excluded from timing and test totals.
* **79** looked one step earlier. Two environments can give the
  same lambda when they agree on every captured binding. On the
  arithmetic input, all 169,894 proposed lambda hits agreed with
  ordinary construction, including 95,189 open hits. The sort cache
  likewise matched 175,388 of 178,502 requests. Both reuse the space
  budget of a push table superseded by the graph index. Dropping
  checks on level, substitution and one support bit broke six
  tests and rejected 1,863 declarations in the failed screen.
  The correct entry passed 2,017 tests per profile.
* **80** staged dense arguments in unused pool space and computed
  the hash while writing. Only an exact miss publishes the slots
  and needs the openness check. A full pool falls back so a hit does
  not have to grow it. On arithmetic, 451,911 staged frames matched
  the original construction over 1,944,756 slots. Changing only
  the register producer's hash broke eight tests. The correct
  entry passed 2,021 tests per profile.

The parent independently built each entry from the patch matching
both the screen and the three test runs. The combinations use 80
for dense frames. The separate sparse experiment takes only 77's
rank lookup, its metadata and its boundary test. Combining the
two complete dense implementations would count the same work twice.

| Entry | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 77 · Dense fill and sparse rank | −0.54% | −0.65% | −0.58% |
| 78 · Share binding reads | −0.42% | −0.25% | −0.23% |
| 79 · Reuse lambdas and sorts | −0.75% | −0.95% | −1.24% |
| 80 · Stage dense frames | −0.78% | −1.08% | −1.00% |
| Parent | −0.93% | −0.91% | −0.94% |
| Parent + 80 | −1.72% | −1.99% | −1.95% |
| Parent + 80 + 79 | −2.36% | −2.71% | −2.98% |
| Three + sparse rank from 77 | −2.47% | −2.85% | −3.05% |
| Three + 78 | −2.82% | −2.75% | −3.26% |
| Three + sparse rank + 78 | −2.96% | −2.94% | −3.37% |

Here “Three” means the parent, 80 and 79. All combinations in this
table preserved the three fuel counts and all reported verdict and
declaration counts. Sharing reads saved 0.42% on 10k alone, but adding
it to the three entries on 25k saved only 0.04 percentage points there.
The sparse index also saves little by itself on top of the three.
Together the two additional changes saved 0.60, 0.23 and 0.39
percentage points on the three samples. These differences come from
measuring each combination from scratch.

### Testing the first combination

Combining the parent, 78, 79, 80 and the sparse part of 77 gave
3,067,708,480, 11,663,398,365 and 3,398,303,869 guest instructions.
Each Lean profile passed 2,043 V5 tests and 1,956 default tests,
with zero failures or skips. The measured V5 binary reproduced the
reference counts and exits on all 278 inputs, including all 98
mandatory rejections. Full Mathlib checked 714,712 declarations
with four assumed and no failures or declines.

### Opus 5.5 entries

**76 · Constructor fields.** In the arithmetic sample a probe using
the entire incoming environment as the lambda key found only about
15,000 hits in 320,000 visits. Compare that with search 79's 169,894
hits using agreement on the free variables. The two probes also used
different table sizes and layouts. This suggests looking for the
smallest sufficient key before growing a cache.

The implemented change in 76 infers the universe of a constructor
field after checking the entire constructor type. Nested auxiliary
members retain the full field check. It saved 0.68%, 0.25% and 0.47%
of guest instructions and 7,169, 10,127 and 5,256 fuel on the three
samples. The arithmetic control with no code change moved 0.90% on
CPU. The candidate moved −0.57%. It passed 2,016 tests per profile.
Omitting the initial constructor check broke four existing tests.
Also omitting the generated recursor check broke eight tests,
including the new ill-typed field cases.

The constructor and family parameters need only be definitionally
equal. Replacing the former with the latter can change the outcome
of a later conversion. A separate parent test built three types with
the first convertible to the second, the second to the third and the
first incompatible with the third. The family uses the first, its
constructor uses the second, and a field expects the third. Both
builds rejected the declaration and rolled back the family and its
constructor on Lean 4.36.0.

The 25k input contains 948 inductives for 24,049 checked declarations.
The full export contains 7,162 for 714,712. Single-worker full Mathlib
runs accepted with the same counts. Fuel went from 311,635,417 to
311,447,424, a saving of 187,993 steps (0.060%). Fuel does not measure
instructions. Given this limited reach and the change to rechecking
after substitution, keep the original field check.

### First full-file comparison

Four pairs compared the five-way build with V5 at `ef73ac0`. Each
pair ran concurrently with eight workers per build, a 16 GiB limit
each and no swap. The two builds exchanged the even and odd CPUs
on 16–31 on each pair. All eight checks accepted with identical
reference counts. CPU includes user and system time.

| Pair | V5 CPU s | Five CPU s | V5 elapsed s | Five elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 1 | 231.25 | 226.23 | 48.96 | 48.17 |
| 2 | 230.51 | 228.79 | 49.10 | 49.91 |
| 3 | 228.97 | 224.44 | 48.77 | 47.94 |
| 4 | 229.53 | 225.17 | 48.48 | 48.08 |
| Mean | 230.07 | 226.16 | 48.83 | 48.53 |

The five-way build used 1.70% less CPU and finished 0.62% sooner
on the means. CPU improved in all four pairs and elapsed time in
three. Mean peak memory fell 0.18%. The small elapsed difference
is within the observed run-to-run variation.

### Other Opus entries and the combined checker

The [paired log](experiment-log.csv) now has 1,198 distinct rows,
including 121 new screens in searches 73–80. All eight final patches
matched their test archives, timed sources and isolated checkouts.
Each was built again from `ef73ac0` for the instruction runs. Parent
experiments use the instruction tables in this section.

**73 · Reduce through case wrappers.** About one quarter of 418,000
unfoldings on 25k were `casesOn`. A wrapper builds the recursor
application and alternatives that the next reduction immediately
takes apart. Decoding the argument positions let 107,149 of 109,523
attempts select a branch directly. Of the successes, 64,862 were
direct and 42,287 passed through one further definition. The combined
implementation handles those two forms. Longer chains unfold as
usual. A fixed 4,096-entry table with exact declaration identity
replaces a growing array indexed by name. This avoids allocating a
slot per exported name per checker. A collision costs a fresh decode.

The decoder consults only readable declarations. A hit repeats
visibility and identity checks, requires a matching constructor and
rule, and preserves argument order including extra arguments. A
wrapper that needs an induction hypothesis goes through the usual
rule. Swapping fields broke four tests and changing the alternative
broke 55. Removing just the first guards for withdrawal and induction
hypotheses passed. Removing both layers broke two tests. The entry
passed 2,014 tests on each profile. The `cases2w` screen accidentally
retained counters. Use `cases2clean` for that trial. The first test
draft collided with constructor names.

**74 · Check generated recursor types with the value checker.**
The entry carries forward the remaining fuel, checks the generated
type and returns the unspent balance. The guard for repeated level
names matters because the generated motive universe can share a name
with a family parameter. The entry passed 2,016 tests per profile.
Giving the checker fresh fuel broke one test. Omitting the repeated
name fallback broke 21. Skipping the generated-type check altogether
went undetected by this entrant's tests, a gap in fault coverage.
The combined checker retains the check and adds all eight regression
cases from 74. Its production route overlaps 75.

Exclude 74's `admit1` through `admit4`, `prof6` and `prof7` from
timing comparisons. Earlier variants did not carry the remaining
fuel. The fourth admission variant carried it but still lacked the
duplicate-name fallback. The `prof2` timer landed on an inactive
path and `prof6` was only partly instrumented.

**75 · Batch closed types during inductive admission.** This includes
the type formers, constructors and generated recursors. Of 1,215 calls
on arithmetic, 1,207 continued the existing session. A second part
records which subterms mention the family while looking for nested
occurrences. The final screen changed CPU by +1.46% in three warm
repeats and −3.63% in seven. The instruction runs agree on the
direction across the three inputs. Incorrect indexing of the first
field after the parameters broke 122 tests. Changing the fuel
allowance and ignoring binder domains in the nested scan broke 92.
The first combined fault also broke the fixture, so the faults were
split. The candidate passed 2,024 tests per profile.

The integrated version keeps one traversal counter for a finite
budget by staying on the classic path. A new test measuring calls
during List admission failed against the original patch (three extra
calls) and passed with that guard. Fields are checked again after
any change in parameter domain id. The nontransitive parameter
example above also rejected and rolled back in the original 75.
Before changing session state, the combined build checks for repeated
level parameters and lets the classic checker handle that case. It
retains the reserved family and recursor fallback from 74.

Five attempts produced no complete paired measurement. They were
`73/casesdiag2`, `74/prof1`, `75/diag3`, `75/vk4diag2` and the
deliberate `79/fault`. The first four were instrumentation attempts.

| Entry | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 73 · Case reduction | −0.81% | −5.71% | −2.22% |
| 74 · Generated recursors | −1.63% | −1.50% | −1.52% |
| 75 · Batch type checks and scan nested occurrences | −4.64% | −2.64% | −2.74% |
| 76 · Infer field universes | −0.68% | −0.25% | −0.47% |
| Five · Parent and Astra selections | −2.96% | −2.94% | −3.37% |
| Five + guarded 75 | −7.70% | −6.04% | −6.24% |
| Five + revised 73 | −3.88% | −8.76% | −5.37% |
| Five + guarded 75 + revised 73 | −8.49% | −10.18% | −8.83% |
| Final with additional recursor safeguards | −8.48% | −10.16% | −8.83% |

### Round 10 selection

The parent entry led the first five on 10k. Search 80 led them on
25k and 79 on arithmetic. Across all nine entries the two strongest
results came from different parts of the kernel. Search 75 won 10k
and arithmetic. Search 73 won 25k. The final row keeps both mechanisms
with the safeguards described above. It saves 8.48%, 10.16% and 8.83%
against this round's V5 control. Adding individual percentages would
overstate the measured result on 25k. Search 73 changes the demand
for the very closures and frames the other entries make cheaper.

| Final V5 | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Guest instructions | 2,893,419,081 | 10,795,653,395 | 3,206,171,080 |
| Fuel | 1,248,405 | 5,470,404 | 1,551,857 |
| Checked | 9,541 | 24,049 | 9,318 |
| Assumed | 3 | 3 | 3 |

The intermediate build combining the first five with guarded 75
passed 2,061 V5 and 1,974 default tests per profile, plus all 278
Arena replays. The final build passed 2,075 V5 and 1,988 default
tests on each of 4.36.0, 4.37.0 and 4.37.1. There were zero skips
or failures. All 278 archived exits, verdicts and declaration
counts matched, including 150 required acceptances, 98 required
rejections and the 30 cases allowing either verdict. Full Mathlib
accepted with 714,712 checked, four assumed, zero failed and zero
declined. The [cumulative measurements](submission-progress.md)
compare the selected source with the submitted checker on identical
inputs. Full-file retired instructions remain unmeasured.

## Round 11 · V5 at 09309f7

The challenge is to save at least 10% of guest instructions on **each**
of 10k, 25k and arithmetic. Compare integer counts before rounding.
Smaller verified savings remain eligible for V5.
The three inputs, Release V5 build, single worker and warm second
pass with tiering off follow round 10. The fresh control checked
9,541, 24,049 and 9,318 declarations respectively, with three assumed
and no failures or declines on each.

| Guest instructions | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| V5 control | 2,893,006,231 | 10,793,874,987 | 3,205,970,644 |
| 10% target ceiling | 2,603,705,607 | 9,714,487,488 | 2,885,373,579 |

### Compiler experiments

The .NET 11 JIT already specializes the neutral evaluator separately
for frame and register arguments. The first three trials tested the
cost of inlining. Moving all the selected helpers out of line shrank
the optimized x64 code for `InferApp` from 9,557 to 5,846 bytes. It
also increased dynamic instruction counts on all three inputs.

The next two trials used the fact that an expression id occupies one
32-bit word. A register can reuse its input slot after that argument
has been read. The remaining arguments must survive early termination
of the binder loop and partial beta reduction. The last trial used
value-type parameters for checking and inference so the JIT could
remove branches on the checking mode. It generated two versions of
`InferApp`, 9,232 bytes for checking and 5,119 bytes for inference.

| Trial · guest instructions | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Move Eval and EvalRev out of line | 2,953,011,420 (+2.07%) | 11,051,918,855 (+2.39%) | 3,277,482,076 (+2.23%) |
| Move five leaf helpers out of line | 2,966,766,431 (+2.55%) | 11,103,310,255 (+2.87%) | 3,292,646,271 (+2.70%) |
| Both groups, DemandNode and Burn | 3,079,915,655 (+6.46%) | 11,570,536,193 (+7.20%) | 3,425,923,160 (+6.86%) |
| Reuse consumed slots | 2,886,257,836 (−0.23%) | 10,767,017,516 (−0.25%) | 3,198,674,293 (−0.23%) |
| Reuse slots and use inline arrays | 2,893,899,934 (+0.03%) | 10,794,015,861 (+0.0013%) | 3,207,250,764 (+0.04%) |
| Specialize checking and inference | 2,882,813,766 (−0.35%) | 10,756,324,444 (−0.35%) | 3,195,646,423 (−0.32%) |

All six trials matched verdicts, counts and fuel. None hit 10%.
The checking-mode specialization saved the most on each input.

The competition meter cannot show gains that depend on tiered
compilation. In a separate 25k run with the CLI settings, the JIT
compiled `InferApp` and the two forms of `EvalNeutral` at
`Tier0-FullOpts` with no profile data. With inline arrays and slot
reuse, all three reached Tier 1. Two one-worker Cachegrind runs per
build measured the fourth pass over 10k with tiering enabled. The
control used 3,261,078,100 and 3,268,888,094 guest instructions.
The trial used 3,254,975,143 and 3,253,679,551. That is 0.33% less on
the means. The change is close to the variation between controls.
Both code changes and any remaining runtime activity contribute to
the difference. This diagnostic cannot establish a full-file gain.

The slot-reuse and checking-mode entries each passed 2,082 V5 tests
per Lean profile. Seven new cases exercise partial application,
argument order, rejection of wrong arguments and the 32-slot
boundary. Deliberately overwriting the second argument with the
first broke four cases. The other three used the large-spine path
because the two arguments to the polymorphic identity brought
their total above 32.

### Combining the compiler changes

The next trial specializes register reads and environment reads in
the application program. A program has one to eight operands. Read
the first two directly into locals. Short calls go straight to the
one- or two-argument interner. Longer calls accumulate the fingerprint
while reading the remaining arguments. Every argument is still
charged and the interner compares the exact key. The new tests fill
the gaps at arities three through six in the dependent-call suite.

| Trial · guest instructions | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Modes and consumed slots | 2,878,429,323 | 10,739,485,167 | 3,190,249,742 |
| Modes, consumed slots and inline arrays | 2,884,579,831 | 10,763,623,838 | 3,197,800,849 |
| Specialized operands alone | 2,886,907,955 | 10,771,397,875 | 3,200,584,396 |
| Parent entry · modes, consumed slots and specialized operands | 2,872,259,295 | 10,715,398,730 | 3,185,000,720 |

The parent entry used 0.72%, 0.73% and 0.65% fewer instructions.
All four trials preserved fuel and declaration counts. The combined
entry restricts type-only inference to the explicit type-only marker.
The two versions using inline arrays had no advantage on this meter.

The parent build passed 2,086 tests per profile. The earlier build
with only the modes and slot changes passed 2,082 on 4.36.0 and
4.37.0. On 4.37.1 the warm two-argument substitution allocation
test measured 7,072 bytes where it expects zero. That test passed
alone and in two full repeats on the same binary. It has also failed
intermittently in [earlier runs](performance.md).

### Captures, registers and binder domains

* **85** measured 1.34 million out of 1.67 million ordinary
  application misses under conversion in a 25k diagnostic. An
  exact-environment hint and a decoder for mixed spines gave little
  benefit. The final trial packed one to four captured values and
  the substitution where they fit. It saved 38,899 fuel on 25k but
  spent more instructions on all three inputs. The three profiles
  each passed 2,084 tests. Dropping the substitution broke 61.
* **86** counted 1.43 million register application reads on 25k. An
  instrumented cache predicted 326,016 hits for terms reading one
  or two registers, with zero observed value mismatches. Resuming
  partially checked siblings reduced fuel by 0.92% but raised warm
  CPU by 2.63%. The chosen change widens the existing 256 slots by
  12 bytes each. Cross-call reuse requires the same expression,
  effective level substitution and all the registers it reads.
  The normal within-call collision fallback stays in place. Each
  profile passed 2,084 tests. An earlier fault ignoring the registers
  and substitution broke 135.
* **87** found that 497,799 of 747,148 conversion fuel units on
  arithmetic occurred under equality-headed comparisons. The two
  sides varied widely. That count includes work on their children.
  The trial instead changed closure keys, hashing and evaluator
  cache hits. Up to three small captures fit in 63 bits. Fingerprints
  use CRC32C with exact key comparison. Each profile passed 2,081
  tests. A mutation dropping middle captures and single-capture
  substitutions broke 62.
* **88** checked whether renamed applications could safely share a
  judgment. In a diagnostic, all 26,807 proposed types agreed with
  ordinary checking, but 1,111 parameter sets failed the subset
  condition. The stored visibility and universe conditions remain
  essential. The entry additionally compiled simple binder domains,
  reused argument storage and moved remaining binders out of the
  main inference loop. Each profile passed 2,085 tests. A deliberate
  fault broke 63. Removing only the renamed-application reuse left
  savings of 0.69%, 0.66% and 0.62% and restored the control fuel.

| Individual guest instructions | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 85 · Pack up to four captures | 2,946,173,961 | 10,929,322,882 | 3,262,979,841 |
| 86 · Cross-call register reuse | 2,882,367,577 | 10,753,385,891 | 3,199,471,139 |
| 87 · Triple captures, CRC32C and cache changes | 2,899,092,994 | 10,789,274,441 | 3,213,629,810 |
| 88 · Renamed calls and specialized domains | 2,866,559,778 | 10,716,658,013 | 3,178,350,566 |

The four entries account for 44 new paired screens. The native
screens used 25k for 85 and 86 and arithmetic for 87 and 88. For
the independent guest counts, the meters for 86 and 87 moved to
the sibling hardware threads on the same physical cores during
execution due to contention. No timing claim uses those runs.

Two mechanisms interact. Search 88 compares syntax ids that differ
under renaming. It assumes that a tagged key holds one or two
captured values. Search 87 uses the source expression to distinguish
three encodings, including three packed captures. Comparing just the
words across different expressions would lose that distinction.
I tested a combination with renaming disabled and one requiring the
same one- or two-capture encoding before comparing the syntax.

### Separating the changes in searches 86–88

Each cell gives a percentage change from the fresh V5 control.
Negative numbers mean fewer instructions. All combinations use
one copy of the argument-buffer change shared by 88 and the parent.

| Trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 88 without renamed calls | −0.695% | −0.664% | −0.622% |
| Parent + 88 | −1.278% | −1.102% | −1.197% |
| Parent + 88 without renamed calls + 87 | −0.875% | −1.095% | −0.701% |
| Parent + 88 with matching capture layouts + 87 | −0.995% | −1.068% | −0.844% |
| Parent + 88 + 86 | −1.516% | −1.372% | −1.273% |
| 87 evaluator and helper changes alone | −0.043% | +0.037% | +0.044% |
| Parent + 88 + 86 + 87 evaluator and helpers | −1.556% | −1.325% | −1.215% |
| 87 value-store CRC32C alone | −0.371% | −0.405% | −0.391% |
| Parent + 88 + 86 + 87 value-store CRC32C | −1.860% | −1.770% | −1.663% |

The guarded combination saved more fuel on 25k than the last row
(72,611 against 50,820) yet cost about 76 million more instructions.
Only the value-store fingerprint changes from 87 improved all three
counts in the combination. The final row retains the original
one- and two-capture representation. A new test interns two unequal
natural numbers with the same fingerprint. Ignoring the two key
words broke that test.

The last row used 2,839,186,919, 10,602,812,111 and 3,152,664,171
guest instructions. Fresh builds of submission `79909545` used
5,227,173,814, 20,094,055,566 and 6,900,994,723. These are sample
savings of 45.68%, 47.23% and 54.32% since submission for this
candidate. They do not determine the full Mathlib score.

The first combined candidate passed 2,106 V5 and 1,999 default tests
on each of 4.36.0, 4.37.0 and 4.37.1. All 278 hash-verified Arena
inputs matched the archived exits, verdicts and declaration counts,
including the 98 required rejections. Mathlib accepted with 714,712
checked, four assumed and zero failures or declines.

Two preliminary native pairs used the same full export. The current
V5 control and candidate ran concurrently with eight workers and a
16 GiB limit per process. The second pair swapped CPU groups.

| CPU group | Control CPU s | Candidate CPU s | Control elapsed s | Candidate elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 0–7 | 269.37 | 257.35 | 59.22 | 57.70 |
| 24–31 | 239.81 | 224.49 | 53.54 | 48.12 |

The means fell 5.37% for CPU and 6.15% for elapsed time. Each
group ran each build once under changing host load. The faster
concurrent run followed the CPU group in both pairs. Treat this as
preliminary timing evidence. The same-group differences span 1.52
to 5.42 elapsed seconds. These pairs do not measure retired
instructions or establish an Arena ranking.

### Search 83 · skip clearing arrays before overwriting them

The arithmetic screen added 18 paired records. Fourteen instrumented
runs sampled phase times, calls, conversion, closure probes and
allocations. One earlier build lacked the diagnostic class and a
second indexed past the end of its phase table. Both failed attempts
are excluded from the paired data. The successful probes found that
checking allocated about 105 MB per pass, including 20.8 MB for
closure growth and 16.6 MB for nodes and memos. Quadrupling the
session budget cut fuel 2.30% and raised allocations 26.01% in a
cold run. Neither the first trial of uninitialized arrays (+0.23%
CPU) nor the final one (−0.16%) moved as far as comparing the same
binary with itself (−0.37%).

The arena trial copied complete blocks into a new array before
publishing it. The store trial copied just the live prefix of each
growing pool and relied on the next allocation to write every field
of the new slot. Hash tables still need empty slots initialized to
zero. The submitted patch passed 2,082 V5 tests on each Lean profile.
A deliberate half-copy fault failed 70 tests.

| Change in warm guest instructions | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Arena only vs V5 control | +0.024% | +0.016% | +0.023% |
| Store only vs V5 control | −0.082% | −0.035% | −0.114% |
| Both vs V5 control | −0.081% | −0.024% | −0.111% |
| Add both to the first combined candidate | −0.104% | −0.049% | −0.128% |
| Same comparison outside libc copy and fill functions | −0.019% | −0.006% | −0.013% |

All four builds preserved the fuel and counts of their respective
controls. The last row recomputes the percentages after subtracting
guest instructions attributed to libc memory copy, move and fill
functions from both sides. Cachegrind can count individual iterations
of repeated string instructions. Removing entire functions is a
sensitivity check and cannot recover a hardware instruction count.

On 25k, adding 83 saved 5,171,395 guest instructions, with 4,575,976
of the difference in those functions. The first combined
candidate saved 191,062,876 against the V5 control even as those
functions cost 3,450,656 more. The earlier compiler and evaluator
savings survive this check on every sample.

Two full Mathlib pairs compared the first combination with and
without 83. All four runs accepted 714,712 checked and four assumed.
On CPUs 0–7 the addition reduced CPU time from 225.04 to 213.05 s
and elapsed time from 51.53 to 47.61 s. On CPUs 24–31 it raised CPU
time from 197.49 to 200.36 s and elapsed time from 43.01 to 43.58 s.
Mean CPU and elapsed time fell 2.16% and 3.54%. Each build ran once
per group and the groups disagreed on direction. The full-file
timing effect remains unresolved.

### Search 82 · choosing how to reduce closed Booleans

The 28 new 25k pairs include two identical-build calibrations. One
further profiler failed to compile because its conversion counters
were missing. The sampler, which also took a snapshot at 10k, put
conversion at roughly a third of checking time. Charging each call
to a stopwatch distorted the profile. A diagnostic also ran the
classic machine before ordinary reduction on closed values, including
non-Booleans. That comparison included readback and covered a broader
workload than the proposed change.

Increasing the default session budget had no effect because the CLI
supplies its own. Bypassing the graph memo for closed environments
cost 1.76% more fuel. Three diagnostic builds removed built-in
invalidation, a stack guard or exception cleanup. The ledger marks
them as invalid checkers. No guard removal enters a candidate.

Entry 82 kept closed Boolean reductions in the value store after
the existing fast paths. Warm CPU on 25k fell 0.69%, within the
1.40% difference between identical builds. Fuel fell 1.66% and
allocation rose 1.93%. The submitted change passed 2,086 V5 tests
per Lean profile. Returning true unconditionally failed six tests,
including three new cases.

The first combination here includes the compiler changes and
parts of 86–88. All rows use the same round 11 V5 control.

| Change in warm guest instructions | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Entry 82 alone | −0.332% | −1.423% | −2.334% |
| First combination with 82 | −2.240% | −3.225% | −4.009% |
| First combination with 82 and 83 | −2.323% | −3.258% | −4.120% |
| First combination with two unary operands | −1.878% | −2.145% | −3.339% |
| First combination with constant first argument | −1.882% | −2.146% | −3.381% |
| First combination preserving lazy decisions | −1.914% | −2.462% | −3.871% |

The last three rows are separate alternatives to 82. They keep the
existing evaluator during speculative conversion. Outside speculation
they extend the V3 rule for closed calls in three different ways.

- Use value reduction when the last two operands are applications
  of one argument each.
- Use it for calls with at least three arguments, the first a
  constant and the last an application.
- Use it for applications except those headed by the reserved
  decision operator. For those, keep V3's existing choice, which
  generally uses the lazy closure machine. The name selects an
  evaluation strategy. The kernel still reduces the actual definition
  and checks the result against the requested Boolean.

The unrestricted change lost badly on two list cases. Recording
heads at the point of dispatch on the first combination's V5 base
identified the same operator, `Decidable.decide`, in both expensive
calls on the n21 list samples. On the arithmetic sample, 27,405
steps went to 29 `BEq.beq` calls and 8,298 to 57 decision calls.
The value store can share repeated data computations. Eager evaluation
can also retain proofs the lazy machine never needs.

The table gives a single elapsed time in seconds and peak RSS in
KiB, with eight workers pinned to CPUs 28–31. All 12 selected Arena
inputs matched the archived exits, counts and verdicts for both the
first combination and the unrestricted version. The guarded trials
rechecked the two listed cases and the invalid branch and loop
inputs. All three accepted both list cases and rejected both faults.

| Variant | Deep list n36 · s / KiB | Paired list n21 · s / KiB |
| --- | ---: | ---: |
| First combination | 4.06 / 218,108 | 6.25 / 466,836 |
| Add unrestricted 82 | 21.08 / 648,280 | 15.39 / 3,003,104 |
| Two unary operands | 4.23 / 222,544 | 6.39 / 428,544 |
| Constant first argument | 4.06 / 211,824 | 6.55 / 429,112 |
| Preserve lazy decisions | 4.27 / 225,492 | 6.42 / 418,232 |

Deep list fuel rose from 17.27 million to 81.29 million with
unrestricted 82. All three guarded variants used about 17.27 million.
The last variant used the fewest guest instructions of the three on
all samples. It passed 15 certificate cases on Lean 4.36.0. A fault
that accepted the selected calls unconditionally broke five cases,
including two new ones where wrapped operands have opposite results.

I compared the first combination directly with the version preserving
lazy decisions. Two concurrent full Mathlib pairs swapped CPU groups,
with eight workers and 16 GiB per process. All four accepted with
714,712 checked and four assumed.

| CPU group | First CPU s | Guarded CPU s | First elapsed s | Guarded elapsed s |
| --- | ---: | ---: | ---: | ---: |
| 0–7 | 207.64 | 205.18 | 45.59 | 45.42 |
| 24–31 | 203.12 | 202.30 | 44.26 | 43.67 |

The guarded build used 0.80% less CPU and 0.85% less elapsed time
on the means. Fuel fell from 309.3 million to 306.0 million, while
total allocation rose from 11.3 to 11.5 GB. The timing advantage on
each CPU group was small and each ran each build just once.
The faster process in each concurrent pair ran on CPUs 24–31.
Treat these as preliminary timings. Hardware counts are unavailable.
The guarded version is a candidate for the final combination.

### Search 81 · repeated walks over shared terms

The 25k diagnostics attributed roughly 12 MB of allocation to
structural comparison, 11 MB to the axiom report and 4 MB to checking
for nested occurrences. Closure reuse depended on where a value
originated. About 10% of closures created during reduction were reused
compared with 48% during inference. Avoiding creation during reduction
saved 2.99% allocation but cost 2.03% more fuel. Quadrupling the
session budget cut fuel 7.47% and raised allocation 23.50%.

The ledger adds 31 paired trials, including one identical-build
calibration. The stack-guard removal is marked invalid. Four builds
failed before measurement because of missing diagnostic counters,
a timing conversion, an unassigned flag and an analyzer requiring
a static method.

The candidate remembers pairs of compound nodes in thread-local
tables with a fresh stamp for each comparison. Leaf comparisons
check all relevant fields directly. The axiom report shares its set
of visited terms across the declarations reached from one root.
The nested occurrence check shares one work stack across its calls.
The V5 trial assigns height zero to inductives, constructors and
recursors. This can change the inferred height of a definition that
references them if its caller supplies no height. The export supplies
regular definition heights explicitly.

The structural comparison change alone saved 3.32% allocation. The
final bundle saved 7.22% allocation with unchanged fuel. CPU fell
1.18% on the medians of three warm runs. An earlier bundle showed a
5.14% drop on five repeats with individual differences in both directions.
The first suite exposed an ill-typed axiom-closure fixture. After the
fix all 2,082 tests passed on each of three V5 profiles.

The first fault build combined four mutations. It detected one
failure and passed 332 cases before I stopped the test host, which
was still consuming a CPU core after roughly 15 minutes. I then
isolated each mutation in a separate build of the combined candidate
and ran its specific test on 4.36.0. Reusing a stale stamp and
ignoring binder annotations each failed one comparison test.
Skipping definition bodies failed the axiom-closure test. Reinstating
computed family heights failed both height cases. These tests
pin the intended V5 behavior.

Entry 81 alone used 2,842,533,227, 10,528,521,944 and 3,175,690,593
guest instructions, down 1.745%, 2.458% and 0.945% from the V5 control.
These changes preserved fuel on all three samples. I checked the clean
patch used in these combinations against both the native screen and
the three test runs. The first row includes the guarded
Boolean change from search 82. The other rows add to that same row.
All percentages are measured against the original round 11 control.

| Combination | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Guarded Boolean evaluation | 2,837,634,839 (−1.914%) | 10,528,116,226 (−2.462%) | 3,081,854,081 (−3.871%) |
| Add 83 | 2,835,214,701 (−1.998%) | 10,523,919,844 (−2.501%) | 3,078,247,042 (−3.984%) |
| Add 81 alone | 2,786,744,300 (−3.673%) | 10,272,715,240 (−4.828%) | 3,052,994,844 (−4.772%) |
| Add 81 and 83 | 2,784,810,074 (−3.740%) | 10,266,698,346 (−4.884%) | 3,049,682,068 (−4.875%) |

A separate negative test for the program cache in search 84 reuses
a function type's expression id after an arena rollback. A call
that used to take an argument of type T now requires U. The clean
cache invalidation rejected the old argument. A version ignoring the
arena epoch accepted it. This focused test detected a fault missed
by the original suite. Both trials used only the program-cache change
on the round 11 base.

### Search 84 · reuse syntax across sessions

The arithmetic diagnostics counted 44 resets clearing about 92 MB per
pass. The trial logged occupied buckets so a small session could clear
only those entries. It also kept decoded programs for the same arena
and epoch, grew append-only pools without zeroing their tails and
formatted names directly into the result string. The pool change
overlapped with 83. Diagnostic builds included instrumentation costs.
The ledger adds 26 paired screens including one calibration, bringing
the total to 1,345. Four diagnostic builds failed before measurement
(`diag3`, `diag4`, `prof1`, `prof1b`).

The first suite exposed a filter reset bug in both open-prefix
collision cases. A filter bit can be set without allocating a
closure. The candidate fell back to a full clear in that case.
All 2,081 cases then passed on each V5 profile. Skipping one logged
value slot, skipping one binding bucket and keeping a stale recent
closure produced 82, 90 and 7 failures respectively. The value and
recent-closure runs were stopped after detecting failures. Ignoring
the arena epoch passed the original suite. The additional rollback
case in the previous section caught it.

The three-repeat native arithmetic screen used 0.11% less CPU,
0.25% less elapsed time and 1.42% fewer allocated bytes with
unchanged fuel. The guest counts tell a different story. The first
row below compares the independent entry to the round control.
The remaining rows extend the combination through 81 and 83.
All percentages refer to the same control.

| Trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 84 alone | −0.926% | −1.956% | −0.831% |
| Through 81 and 83 | −3.740% | −4.884% | −4.875% |
| Add name formatting | −3.977% | −4.865% | −5.053% |
| Add program retention | −3.928% | −5.088% | −5.055% |
| Add both | −4.162% | −5.072% | −5.233% |
| Full 84 variant including selective clears | −4.642% | −5.479% | −5.556% |

The final variant used 0.50%, 0.43% and 0.34% fewer guest instructions
than adding both changes. Excluding libc copy and fill functions
reversed all three signs to +0.15%, +0.16% and +0.27%. Cachegrind
counts repeated string instructions per iteration. This breakdown is
a sensitivity check, not an estimate of the hardware count. The full
variant also used 84's growth and formatting implementations. I left
out the bucket logs, kept the growth implementation from 83 and used
checked length arithmetic and culture-aware negative numbers in the
formatter.

### Combining caches with different lifetimes

Three initial combinations (`join11`, `program11`, `sparse11`) failed
on both Mathlib prefixes. All three reached an exception at declaration
9,171, `Lean.Grind.NatModule.one_nsmul`. Arithmetic alone passed.
Retaining syntax programs skipped the reset of the new register
memo from 86. The same register ids in a new store can refer to
unrelated values even if the syntax has stayed the same.

A focused test used the same arena and swapped the values assigned
to the first two ids after reset. Three of five cases failed before
the repair. Moving the value-dependent reset out of the syntax
cache cleared both the register memo and the renamed-application
index unconditionally. All five cases then passed. Only corrected
builds appear in the combined rows above.

### Formatter correction and repeatability

The first corrected combination passed 2,139 V5 and 2,022 default
tests on each of the three Lean profiles and matched all 278 archived
inputs. In a preliminary six-round run it used 232.94 CPU seconds
and 52.68 elapsed seconds against the control's 238.60 and 53.84.
Later rounds overlapped the next build, meters and tests. These
timings are excluded from the progress tracker.

The trusted core prohibits culture-sensitive APIs. The first
combination explicitly used the current culture for negative
components to match the previous diagnostic output. A test setting
the negative sign to `minus` produced `n.minus42` for the number −42.
The revised V5 formatter measures and writes all numbers with the
invariant culture. It prints `n.-42` under the same test. This affects
diagnostics only. Name identity still uses the interned components.

### Round 11 selection

The eight searches contributed 147 paired records to the ledger,
including 138 screens, five calibrations and four invalid checker
trials. The tables above cover separate compiler experiments,
combinations and diagnostic runs.

Search 81 had the largest independent instruction reduction on 10k
and 25k. Search 82 led on arithmetic but made deep list checking
much slower. The selected V5 combination keeps its guarded version,
81's shared walks and height changes, 83's pool and arena growth,
84's syntax retention and revised formatting, 86's register memo,
87's value-store fingerprints, 88's binder and renaming changes,
and the parent compiler and operand changes. It keeps the original
capture encoding and shares the argument buffer once.

| Final V5 | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Guest instructions | 2,772,635,924 | 10,246,353,130 | 3,038,233,100 |
| Fuel | 1,226,762 | 5,389,154 | 1,506,436 |
| Instructions vs round control | −4.16% | −5.07% | −5.23% |
| Excluding libc copy and fill from both builds | −3.74% | −4.74% | −4.88% |
| Instructions vs submission | −46.96% | −49.01% | −55.97% |

No individual or combined entry reached 10% on all three inputs.
The strongest result came from combining changes that avoid
different work. More aggressive reuse can add hashing and storage
costs even when fuel drops. A change to the lifetime of one cache
can also invalidate an assumption in another. The two prefix failures
and the rollback fault are reasons to keep both kinds of id reuse
in the test suite.

All three profiles (4.36.0, 4.37.0 and 4.37.1) passed 2,140 V5
and 2,022 default tests each with no skips. The final V5 replay
matched all 278 archived exit statuses, verdicts and declaration
counts, including the 98 required rejections. The [progress
tracker](submission-progress.md) compares full Mathlib to both
the submission and the round control. The new kernel remains opt-in.

## Opus 5.5 and Astra in rounds 10 and 11

Each model supplied four entries per round. For each entry, divide
each of its three standalone instruction counts by that input's
round control and take the mean percentage saved. The table gives
equal weight to the entries. A negative saving means more work.
The parent and combined patches are excluded. See the individual
counts and method in [round 10](#round-10--v5-at-ef73ac0) and
[round 11](#round-11--v5-at-09309f7).

| Round | Model | Entries | Mean saving | Median saving | Improved all three |
| --- | --- | --- | ---: | ---: | ---: |
| 10 | Opus | 73–76 | 2.07% | 2.23% | 4/4 |
| 10 | Astra | 77–80 | 0.71% | 0.77% | 4/4 |
| 11 | Opus | 81–84 | 1.10% | 1.30% | 4/4 |
| 11 | Astra | 85–88 | −0.15% | 0.09% | 2/4 |
| Both | Opus | 8 entries | 1.58% | 1.46% | 8/8 |
| Both | Astra | 8 entries | 0.28% | 0.45% | 6/8 |

Opus supplied the best standalone entry on each input in both
rounds. Removing each model's worst entry leaves mean savings of
1.80% for Opus and 0.55% for Astra. Opus 75 saved the most across
its three inputs on average (3.34%). Astra 79 led its group (0.98%).
The best single-input saving was 5.71% from Opus 73 on 25k.

How often did a typical Opus entry beat an Astra entry? Comparing
each of the four entries with all four opponents in the same round,
Opus won 13 of 16 comparisons in round 10 and 14 of 16 in round 11
by mean saving. The 27 wins in 32 comparisons reuse the same 16
patches, so they are descriptive rather than independent trials.

The strongest Opus ideas skipped intermediate work in case reduction
and inductive admission. The four round 10 Astra entries converged on
binding reads and closure construction, with overlapping savings.
In round 11, Astra 85 spent more instructions on wider capture keys
than it saved. Astra 87 regressed on two samples, yet its value-store
hash alone improved all three. Opus 82 needed a guard for two expensive
list workloads. Both examples favor testing individual mechanisms
outside the original patch.

The following are *incremental* savings relative to the preceding
build in each round. The parent went in first, followed by selected
Astra changes, then selected Opus changes and integration repairs.
These figures depend on order and include interactions.

| Round | Addition | 10k | 25k | Arithmetic |
| --- | --- | ---: | ---: | ---: |
| 10 | Astra selections on parent | 2.05% | 2.05% | 2.45% |
| 10 | Opus selections and repairs on those | 5.68% | 7.44% | 5.65% |
| 11 | Astra selections on parent | 1.15% | 1.05% | 1.02% |
| 11 | Opus selections and repairs on those | 2.34% | 3.36% | 3.63% |

These are two small, self-directed competitions on overlapping
samples. The result describes these patches. It cannot establish a
general model ranking or attribute full Mathlib speedups to either
model in isolation.

## Round 12 · V5 at 2dda0b0

### Parent experiment with deferred result types

Can we check a proof once and compare its result directly with each
consumer's expected type? The [earlier trial](performance.md#checking-a-result-type-before-building-it)
lost sharing when it skipped the result. This time a checked closure
kept a reference to the result description. When a structural match
failed, the checker built and cached the ordinary type for conversion.
The prototypes used this representation only outside scratch stores.

The table shows warm second-pass Cachegrind instructions with one
worker and tiering disabled. Positive changes cost more. All builds
agreed on both passes on verdicts and declaration counts.

| Trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| V5 control | 2,772,622,069 | 10,246,634,938 | 3,038,252,695 |
| Defer constant applications with register operands | +0.29% | +0.25% | +0.31% |
| Include compound operands, evaluated up front | +0.23% | −0.25% | +0.29% |
| Capture syntax, universes and registers, defer operands too | +1.58% | +1.18% | +1.41% |

A separate one-worker diagnostic counted how often the second
prototype needed to turn a description into a value. Each description
can serve several consumers, so matches can outnumber descriptions.

| Input | Descriptions | Built as values | Never built | Structural matches |
| --- | ---: | ---: | ---: | ---: |
| 10k | 94,003 | 37,194 | 56,809 | 101,887 |
| 25k | 340,203 | 128,510 | 211,693 | 350,045 |
| Arithmetic | 88,305 | 39,277 | 49,028 | 86,595 |

On 25k the checker avoided building 62.2% of these results, yet saved
only 25,677,292 instructions overall. A 10% gain from these cases
alone would need about 4,840 net instructions saved per avoided result.
The measured net change divided by that count was about 121. This
ratio includes all overhead and changes elsewhere in the checker.
It does not measure the cost of a single construction.

Five focused tests passed on Lean 4.36.0 for the control and the last
two variants. One proof of `R x y` was used twice, with the second
consumer expecting either `R x y` or `R y x`. A deliberately broken
comparison that ignored register identity failed only the swapped
case. None of the three prototypes advanced to full validation.

### Search 94 · Which conversions carry over to full Mathlib?

The search returned diagnostics only. The ledger includes one
identical-build control, nine instrumented runs and a budget probe.
The method sampler recorded the last method entered. That biases it
toward small helpers, so its counts cannot establish their share of
CPU time. Two more probes failed to build, one after inserting a
counter into an accessor and one with the diagnostic class missing.
Multiplying the caller's session budget by 16 saved 7.60% of fuel on
25k but cost 24.21% more allocation. The 0.79% increase in median
CPU time was within the spread of three warm runs. The probe ignored
the configured budget and was ineligible for adoption.

The parent independently instrumented the call to `IsDefEqBody`
after identity and cache hits. On entry, record the two heads in
order, the open flags of the operands and fuel burned so far.
On return, subtract fuel burned by nested conversions. Group a
constant and applications of that constant by name, ignoring universe
arguments. For other heads use the value kind and distinguish an
application from its head. Sum per-thread counts after checking.

On 25k the new probe reproduced the original 11,873 head pairs and
1,175 outermost pairs, including their call and fuel counts. Across
all inputs the sum of exclusive fuel matched the fuel of outermost
calls. One full run on the archived Mathlib export accepted 714,712
checked and four assumed with no failures or declines. It recorded
36,216,055 calls and 171,762,455 conversion steps out of 305,900,833
total steps.

The percentages below are shares of exclusive conversion fuel.
The list column combines `Lean.Omega.tidyCoeffs` against `List.cons`
and an applied projection against `List.cons`, in that order of
operands. The next two columns require at least one operand with
the store's open bit set. Columns can overlap.

| Input | Workers | Two list pairs | Same constant, open | Different constants, open | Both closed |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 1 | 3.89% | 16.72% | 37.52% | 20.56% |
| 25k | 1 | 17.93% | 10.64% | 26.60% | 49.01% |
| 25k | 8 | 17.45% | 9.37% | 25.14% | 53.14% |
| Arithmetic | 1 | 1.93% | 9.74% | 35.02% | 31.98% |
| Full Mathlib | 8 | 2.17% | 22.44% | 30.69% | 29.66% |

Counting nested work against its caller also changes the conclusion.
On full Mathlib, outermost `Eq` against `Eq` accounted for 43.14% of
conversion fuel including all children. Across all depths, those pairs
used just 2.46% after subtracting nested comparisons.

The ten largest pairs on 25k covered 37.79% of that sample and only
13.64% of full conversion fuel. The ten largest on 10k covered
19.51% on full Mathlib. For comparison, the ten largest on the full
file itself covered 21.37%. Keep both prefixes for screening. Before
building a specialized evaluator, check the target on the full export.
Open comparisons with a constant on both sides warrant particular
attention. Fuel alone cannot establish instruction savings.

### Open constant comparisons · parent entry

The previous profile put 53.13% of conversion fuel in comparisons
with a constant on each side and at least one open operand. That
fraction includes arguments, unfolding, proof irrelevance, projections
and other work performed before a nested comparison. It says little
about how much a single comparison rule can save.

A second eight-worker run on the same full Mathlib export attributed
fuel to stages of each comparison, again excluding nested calls. It
accepted the usual counts with 305,923,891 total fuel. Of 171,782,390
conversion steps, 91,243,833 belonged to this group. "Same head" here
means the exact interned head including universes and equal argument
count. The last row covers the remaining same-name pairs.

| Open operands with constant heads | Calls | Exclusive steps | Steps in lazy delta |
| --- | ---: | ---: | ---: |
| Different names | 3,985,563 | 52,704,423 | 32,541,110 |
| Same head and arity | 17,267,952 | 26,192,265 | 4,545,638 |
| Same name, other cases | 1,415,078 | 12,347,145 | 5,305,571 |

The high call count and the high fuel cost come from different cases.
Of the 17.27 million same-head calls, 3.62 million succeeded on known
argument equalities, 4.81 million on rigid families and 7.57 million
on early argument comparison. The different-name pairs entered lazy
delta 3.79 million times. Once delta selects a definition, it has
already resolved its visibility, body and universe arity. Pass that
declaration directly to the evaluator. Keep the value after a single
unfold separate from the result of subsequent reduction.

The table reports the percentage change in warm guest instructions
against the same V5 control as the deferred type experiment. Negative
means fewer instructions. Rows are separate trials and can overlap.

| Trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Compare visible argument slices directly | −0.126% | −0.158% | −0.109% |
| Use the definition selected by lazy delta | −0.114% | −0.079% | −0.129% |
| Both | −0.245% | −0.231% | −0.217% |
| Both, skipping equal argument prefixes | −0.247% | −0.240% | −0.239% |
| Both, bypass impossible quick decisions | −0.381% | −0.414% | −0.380% |
| Recognize ordinary applications before core reduction | −0.143% | −0.173% | −0.144% |
| Combine the preceding two rows | −0.527% | −0.589% | −0.526% |
| Evaluate unfolded open definitions from argument registers | −0.125% | −0.101% | +0.248% |
| Evaluate selected fields from registers | −0.027% | −0.016% | −0.014% |
| Both register trials | −0.201% | −0.155% | +0.204% |

The register trials changed sharing and fuel. The field-only
difference was small enough that it did not justify changing how
closures survive repeated demands. Skipping equal prefixes also
added complexity for little change. The remaining mechanisms kept
fuel identical to the control on all three samples.

A new test varies each of three arguments under two open binders.
The disagreement matters to a family and to a wrapper that uses
all three arguments. Unfolding a definition that discards just the
changed argument must still succeed. Three separate faulty builds
ignored one argument each in the new comparison loop. Each failed
exactly its corresponding case in the focused test.

#### Focused counts and validation

For the final candidate, two diagnostic builds toggled Callgrind
collection around `IsDefEqBody` on the second pass, after identity and
cache hits. Collect only when both sides have constant heads and at
least one is open. A nested call switches collection to its own scope
and restores the parent state on return. The paired builds had the
same number of transitions and identical declaration counts and fuel.
The counters include probe overhead and altered JIT code. The last
column instead uses the ordinary whole-checker Cachegrind runs with
the probes removed.

| Input | Transitions | Focused V5 | Focused candidate | Focused change | Whole checker change |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 89,662 | 266,159,616 | 254,080,433 | −4.54% | −0.50% |
| 25k | 373,038 | 1,093,341,020 | 1,047,297,080 | −4.21% | −0.56% |
| Arithmetic | 92,726 | 391,147,108 | 378,806,545 | −3.15% | −0.49% |

The focused change and whole-checker change agree in direction.
The 53% figure describes fuel within conversion on the full file.
Using that percentage to predict whole-checker instruction savings
would overstate the reach of the change.

The Release suites passed 2,143 V5 and 2,025 default tests each on
4.36.0, 4.37.0 and 4.37.1, with no skips. The V3 CLI also built
with zero warnings. The V5 candidate matched all 278 published exit
statuses, verdicts and declaration counts after input hash checks.
All 98 required rejections held. The [progress tracker](submission-progress.md)
records full runs against the original submission and this round's
control. V5 remains opt-in.

### Search 89 · sharing delayed arguments

An independent reducer delayed arguments, reused work within a call
and remembered weak head results with at most two captured values
across calls. Search 89 screened on 25k, where ordinary unfolding
and weak head reduction created 47.7% of the values. The first
prototype lost trailing arguments in a stuck branch. Three attempted
builds including two diagnostics failed. A version with direct lambda
checks saved 10.22% warm CPU. It was withdrawn over sharing concerns.
The final version kept ordinary inference, separated full reduction
from one unfolding, checked visibility on reuse and cleared cached
value ids on scratch-store transitions.

The final native screen saved 7.87% CPU and 9.08% fuel. All 2,145
tests passed on each Lean version. A fault build without the order
guard failed the visibility test. One eight-worker Mathlib run
accepted with 294.64 million fuel. One worker accepted `con-leche`
with 43.32 million fuel. Instructions fell on 25k and rose on
both other samples.

The parent test built 16 Boolean definitions. Each level tests the
previous function on x and, if true, calls it on (fun z => z) x.
The two arguments become the same after beta reduction. Both builds
returned the correct answers without a ceiling. Setting the next
declaration's fuel alone did not limit a direct query. After calling
`ResetFuel(50_000)`, the round's accepted checker finished both
queries and search 89 exhausted the budget. Keep the test and leave
this version out. The risk is losing shared work on equivalent calls.

### Search 91 · reduction by need

On arithmetic, the diagnostic attributed about half the closure
allocations to conversion and reduction. Over half of the lambdas
built there were never applied. The trial represented unapplied
arguments with delayed computations and evaluated the head first.
It kept stacks of arguments, environments and pending projections
in reusable arrays. A repeated demand for an argument reused the
result of its first evaluation.

The first working call-by-name trial raised fuel 91.77% and allocation
280.57%. Sharing forced values, dispatching on one declaration lookup
and combining reductions across abbreviations reversed the allocation
cost. The final screen saved 11.49% of allocation and 8.29% of CPU.
Expanding the domain matcher or skipping graph entries for expressions
with one parent each lost some of the native timing benefit.

Three prototypes failed to build. Two more failed during checking
when a failed head step overwrote its inputs and when a stuck
projection dropped outer arguments. The log excludes the early
abbreviation trial from comparisons because it failed three tests
covering stuck projections, unfolding order and open arithmetic.
The revised build passed 2,156 tests on each Lean profile. Moving
the projection stop after pushing the field onto the evaluation
stack failed one of the new tests.

Full Mathlib accepted 714,712 checked and four assumed in one
eight-worker run. Fuel rose to 332.70 million, against about 306
million at the start of the round. On one worker the worst
`con-leche` declaration fell to 18.53 million traversal steps while
the file's fuel rose from 46.73 to 63.89 million. Whole-checker
guest instructions increased on all three samples. Leave out this
version. It also stores a reduced result in the cache for a single
unfolding, which needs separate validation before reuse.

### Search 93 · saving closed conversions at reset

The 25k prefix built 1.92 million values. Of 50 resets, 13 followed
the value budget and 24 followed built-in validation. Eight times
the budget saved 7.60% of fuel with 24.21% more allocation. A second
profile saw 1.05 million open checks on 894 thousand expressions,
but 1.90 million open evaluations on 339 thousand expressions. A
repeated expression can have different arguments at each use.

The trial copied expensive successful closed comparisons into the
next store at budget resets. The first version used a dictionary.
The second used indexed arrays, a reusable temporary store and a
decreasing priority for older pairs. Most of the reuse came from
comparisons costing 8–128 steps. The final native screen saved 2.87%
of fuel, increased allocation by 1.70% and used 0.21% more CPU.
An identical-build repeat moved CPU by 0.34%.

All 2,146 V5 tests passed on each of the three Lean versions.
A combined fault that also dropped the success guard failed one test.
After making the inner comparison open, copying a lambda with an
empty environment failed the new capture test. The tests did not
isolate a failed comparison inside a successful declaration. The
candidate also changed how declaration runs were counted.

### Search 95 · counting uses before creating closures

The loader recorded whether another node referred to an expression
more than once and whether it served as a binder body. Evaluation
skipped the closure graph for single-use open expressions reading
the innermost binding. Binder bodies entered the graph after a
second demand. A bit collision caused an earlier insertion. Repeating
this policy for inference increased fuel by 0.6–3.2%.

On arithmetic, graph insertions fell from about 847 thousand to
629 thousand. The last trial saved 7.65% of allocation. Fuel rose
by 187 steps. All 2,158 tests passed on each Lean profile. Failing
to record a second use broke eight tests. After strengthening the
tests, never caching a body broke two and skipping terms independent
of the newest binder broke one. Two diagnostic runs and one combined
fault build yielded no usable measurement. Two exploratory builds
that skipped memo entries without protecting shared inputs are marked
invalid in the ledger.

The patch used spare bits of the binder byte. This changed the
public V5 `Node.Binder` field to a property and required a rebuild.
The comparison below includes the extra work during loading.

### Search 96 · checking lambdas and recognizing arrows

On arithmetic, direct checks of lambda arguments and let values
against their expected type avoided 91% of lambda inferences and
58% of function-type comparisons. A separate structural matcher
recognized references to earlier registers under nondependent
arrows, literals and multiple compound children. Diagnostic argument
conversions fell from 91,154 to 63,550. The initial matcher expanded
a shared type as a tree and failed the sharing test. The revised
version fell back to evaluation after 16 nested visits.

The final native screen saved 1.34% of fuel and 0.16% of allocation.
CPU fell 1.05% against a 0.90% decrease between identical builds.
All 2,158 V5 tests passed on each of the three Lean versions.
Three simultaneous faults broke 16 tests. Treating an exhausted
matcher as success broke two sharpened width tests on its own.
One diagnostic and the first fault build failed to compile.

### Independent instruction checks

The table gives the change in guest instructions against V5 at
`2dda0b0`. Every row used the same three inputs and one worker,
tiering disabled, on the warm second pass. A negative number means
a saving. Each measured build matched the control's verdict and
declaration counts on both passes.

| Trial | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 89 · delayed arguments | +1.715% | −2.431% | +1.938% |
| 91 · head reduction | +2.622% | +6.317% | +0.371% |
| 93 · carry closed conversions | +0.347% | +0.127% | +0.247% |
| 95 · closure graph filtering | +0.152% | −0.125% | +0.019% |
| 96 · direct checking and extended matcher | −1.454% | −2.089% | −1.432% |
| 96 · extended matcher alone | −0.360% | −0.247% | −0.389% |
| 96 · direct checking alone | −1.087% | −1.825% | −1.029% |
| Arrow codomain register alone | −0.527% | −0.465% | −0.515% |
| Accepted open comparisons | −0.497% | −0.558% | −0.494% |
| Open comparisons and 96 | −1.956% | −2.647% | −1.933% |
| Open comparisons, direct checks and arrow register | −2.027% | −2.782% | −1.951% |
| Open comparisons and arrow register | −1.011% | −1.016% | −0.996% |
| Add open lambda checks at all three sites | −2.058% | −2.781% | −2.013% |
| Restrict to constant calls reading the newest binder | −1.677% | −2.575% | −1.665% |
| Restrict to constant calls with open lambdas | −2.137% | −2.860% | −2.073% |
| Use 95 to identify single-use lambdas instead | −1.818% | −2.539% | −1.837% |
| Also filter closure graph entries as in 95 | −2.311% | −2.691% | −2.239% |

### Checking open lambda arguments

The two changes that survived the first screen are small. For a
nondependent arrow whose result is a variable, match the value
directly against its register, accounting for one binder. A variable
naming that binder must fall back. This retains the original
single-path traversal of shared types. When a constant consumes an
open lambda, check the lambda against its expected type inside the
short telescope loop. Keep inferring a closed lambda once regardless
of the number of environments from which it is reached.

The reason to distinguish closed and open lambdas came from a
repeat of [the earlier sharing case](#when-a-cheaper-lambda-check-loses-sharing).
Every one-worker run below accepted `con-leche` with 36,275 checked
and three assumed. The worst declaration was again
`ConLeche.Cached.reduceNatI._mutual.eq_def`. Its traversal count
and the whole file's fuel are separate metrics.

| Trial | Worst traversal | File fuel |
| --- | ---: | ---: |
| Accepted open comparisons | 21,996,575 | 46,732,891 |
| With all of 96 | 42,831,155 | 50,373,254 |
| 96 direct checks alone on round control | 42,832,225 | 50,367,754 |
| 96 matcher alone on round control | 21,959,564 | 46,742,504 |
| Check closed lambdas only | 41,839,892 | 49,704,087 |
| Check open lambdas only | 22,694,407 | 47,349,609 |
| Infer after seeing the same lambda again | 24,256,421 | 47,118,657 |
| Open comparisons and arrow register | 21,968,340 | 46,739,890 |
| Add direct checks for all open lambdas | 22,691,234 | 47,348,689 |
| Only constant calls reading the newest binding | 22,358,017 | 46,879,700 |
| Only constant calls with open lambdas | 22,681,390 | 47,229,080 |
| Use counts for lambda selection | 22,085,338 | 46,349,883 |
| Use counts for selection and graph filtering | 22,445,250 | 46,264,663 |

On this file, the constant-call version increased fuel 1.06% and
the worst traversal 3.11% relative to the accepted open comparisons.
On all three instruction samples it improved the whole checker.
Counting uses helped on 10k and arithmetic, but also changed the
public binder field and added work on 25k relative to this version.
Prefer checking open lambda arguments at constant calls. Minor fuel
increases alone do not disqualify an instruction saving.

Five more entries added 103 paired records since search 94, for
1,459 total. The ledger includes diagnostic builds, identical-build
calibrations and trials excluded from performance comparisons.

V5 adopted the constant-call restriction and arrow register in
`89bc57c`. Against `63ef557` their combined guest instruction savings
were 1.65% on 10k, 2.31% on 25k and 1.59% on arithmetic. In the
[three full rotations](submission-progress.md#round-12--open-lambda-arguments)
the new version used less CPU in two rounds and finished sooner in
two. The shared host makes the size of the timing change uncertain.

Each of Lean 4.36.0, 4.37.0 and 4.37.1 passed 2,146 V5 tests and
2,028 default tests. New cases exercise wrong domains and bodies,
the register offset and a 16-layer shared Boolean reduction. All
278 archived exports matched their verdict and count requirements,
including the 98 required rejections.

### Revisiting earlier candidates

A search of the 1,345 paired rows before round 12 found 39 screens
from 13 searches with at least two warm repeats, lower CPU time and
higher fuel. Including the round 12 rows available at the time
brought the count to 48. A second filter found 71 earlier rows in 28 searches
with lower CPU, higher allocation and flat or lower fuel. These
include already adopted work such as case wrappers from 73.
A screen can be noisy, overlap another variant or contain a diagnostic
shortcut. I used these rows to find ideas and included
other previously measured gains with unresolved tradeoffs.

The first retest used V5 at `63ef557` and changed one thing at a time.
The entries are changes in warm guest instructions, with one worker,
tiering disabled and the first pass excluded. All three samples matched
the control's counts and verdicts. Several meters moved to less busy
CPUs during a run. Only instruction counts are compared here.

| Retest | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| 30 · delay the first scratch switch to 8,192 steps | −0.147% | −0.484% | −0.096% |
| 33 · read simple recursive rules from syntax | −0.256% | −0.571% | −1.342% |
| 44 · compare paired function types directly | −0.490% | −0.655% | −0.231% |
| 46 · share closed recursor domains | −0.681% | −0.582% | −0.470% |
| 57 · call shallow lambdas from argument slices | +0.038% | −0.008% | +0.668% |
| 65 · retain closed judgments across resets | +0.589% | −2.536% | −0.069% |
| 82 · skip the closure memo under closed environments | +0.406% | +0.537% | +0.643% |
| Double default retention | −0.099% | −2.966% | +0.639% |
| Quadruple default retention | −0.094% | −4.559% | +0.544% |
| Eight times default retention | −0.095% | −4.562% | +0.539% |

A full Mathlib screen of the four retention settings used eight
workers and 16 GiB per build. All accepted. In increasing budget
order the runs burned 305.83, 299.70, 294.00 and 288.54 million
fuel units and peaked at 5.78, 5.92, 6.06 and 7.09 GiB. The last
doubling added about 1 GiB for very little extra benefit on these
instruction samples. Retaining judgments across resets still had a
mixed result and the [earlier full-file CPU cost](#does-retaining-closed-judgments-pay-on-full-mathlib).
Longer sessions keep all existing invalidation checks.

The remaining candidates had different issues.

- Searches 16 and 81 removed sharing. Search 95 already tested
  selective closure reuse in this round. Searches 38 and 45 lost
  sharing on repeated applications, including the 14-layer cases.
- Search 37 had only a 0.02% warm CPU signal with conflicting cold
  results. The earlier-register case of 40 is in `89bc57c`.
- The recursive rules in 42 supplied the checker-local alternative to 33.
  The broader branch selectors have separate issues. Search 51's
  recursive cost walk can revisit shared terms and mutate a shared
  sentinel. Search 60 lacked a completed differential check.
- Search 66 increased guest instructions on all three samples.

#### Which changes still work together?

The second comparison starts at `89bc57c`, including the open lambda
checks. The first combination adapts 30, 44 and 46. It charges each
step of the function-type walk and keeps a fixed prefix of abstracted
domains for one recursor family. The rule decoder uses the checker-local
storage from 42, charges syntax visits and uses pooled space for long
argument lists. No branch selector is included.

| Change vs `89bc57c` | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Scratch switch, function types and recursor domains | −1.214% | −1.194% | −1.512% |
| Same three plus fourfold retention | −1.190% | −4.573% | −2.603% |
| Checker-local recursive rules alone | −0.245% | −0.570% | −1.123% |
| All five together | −1.429% | −4.961% | −3.778% |

The rule decoder increased fuel 0.12%, 0.31% and 1.14% respectively
while saving instructions on every sample. In a separate eight-worker
Mathlib run it increased fuel from 302.58 to 303.61 million. All five
changes together reduced fuel on each sample. The arithmetic result
also reversed the loss from longer sessions alone. This is why each
combination needs a fresh measurement.

All four builds accepted `con-leche` on one worker. The prior V5 and
the combined build used 47,229,080 and 43,409,444 fuel units. The
worst declaration took 22,681,390 and 22,688,733 traversal steps.
A fault build omitted the environment comparison for a shared suffix
and selected the preceding minor premise. Four of five new cases failed,
including both recursor cases and captures at depths 32 and 65. The
first decoder port failed to compile with CS1519. A duplicated test
hunk prevented the first suite setup. Both were corrected before testing.

The [three full rotations](submission-progress.md#round-12--recovered-optimizations)
all accepted the same 714,712 checked declarations and four assumptions.
The combined version used less CPU and elapsed time than the prior V5
in only one round out of three. The averages depend on that round.
Its peak memory increased in all three, averaging 3.79% higher.

The CLI default and explicit `DIESIS_RUN_TERMS=4194304` each burned
4,922,404 fuel on a native one-worker 25k run. Explicit 1,048,576
and zero used 5,327,261 and 9,015,480 respectively. All four accepted.

V5 adopted the five changes in `f4d1441`. Each Lean profile
(4.36.0, 4.37.0 and 4.37.1) passed 2,151 V5 and 2,033 default
tests without skips. All 278 replays matched the archived exit
and report, including all 98 required rejections. The 14 new
instruction comparisons above are separate from the paired native
screens in the CSV ledger.

### Binding and value tables

Longer sessions changed the tradeoff between cache capacity and the
cost of a miss. These are whole-checker guest instruction changes from
`f4d1441` with one worker and tiering disabled. Each sample ran twice
and the count covers the second pass. Three invalid builds are excluded
from the table. These counts and the later retests are separate from the
paired native screens in the CSV ledger.

Search 9's hint became a permanent first child on each parent. A hit
requires the same value and a sibling still uses both parent and value
as its key. The initial packed version, the wider node and the packed
version with a half-full sibling table each rejected 290 valid
declarations on 25k, starting at `Filter.generate` (14,555). The
sibling table could be empty while old binding reads survived. The
existing test without a closure failed on both reset paths before the
fix. Both passed after invalidating reads independently of that table.

Search 30 suggested growing the probe tables earlier. Search 87's CRC32C
work suggested trying the same primitive on pairs. The first 22 rows
are small trials, followed by four combinations and four full Release
publishes. The constant group covers constant values and types, constant
evaluation, substitutions and level lists. The targeted session cache changes
keep the scratch cache sizes unchanged.

| Change | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Linked binding chains | −0.175% | −0.309% | −0.375% |
| Binding index at 50% | +0.093% | +0.040% | −0.199% |
| 4× binding reads and agreement entries | −0.003% | −0.056% | +0.003% |
| 4× recent closure slots | +0.066% | −0.309% | +0.073% |
| 4× binder and reverse memo slots | +0.033% | −0.104% | +0.075% |
| 4× main session caches | −0.035% | −0.943% | +0.896% |
| 4× conversion slots | −0.057% | −0.122% | −0.094% |
| Halve main session caches | +1.335% | +0.317% | +0.221% |
| First child in a 16-byte node | −0.468% | −0.706% | −0.641% |
| Pack first child into spare bits | −0.234% | −0.479% | −0.335% |
| 16-byte node and half-full sibling table | −0.526% | −0.684% | −0.622% |
| Value table at 50% | −0.474% | −0.202% | −0.467% |
| Value and related tables at 50% | −0.518% | −0.319% | −0.518% |
| Value table at 40% | −0.506% | −0.915% | +1.278% |
| First child and 4× conversion slots | −0.494% | −0.822% | +0.091% |
| Also grow the value table at 50% | −0.967% | −1.046% | −0.358% |
| Hash both words as one 64-bit input | −0.054% | +0.220% | −0.054% |
| Rotate the first word before CRC32C | −0.392% | −0.416% | −0.394% |
| 4× constant group | −0.239% | −0.182% | −0.166% |
| 4× judgment group | +0.035% | +0.085% | −0.027% |
| 4× lambda checks only | −0.045% | −0.046% | +0.014% |
| 4× checked expressions only | −0.027% | −0.052% | −0.047% |
| First child, rotated hash and 4× constant group | −1.015% | −1.263% | −0.287% |
| Also 4× conversions and earlier growth throughout | −1.610% | −1.754% | −0.825% |
| First combination plus earlier value growth only | −1.505% | −1.487% | −0.744% |
| Previous row without rotated hash | −1.199% | −1.139% | −0.443% |
| Release with earlier value growth only | −1.502% | −1.484% | −0.744% |
| Also 4× conversions | −1.564% | −1.624% | −0.780% |
| Also earlier growth of related tables | −1.593% | −1.754% | −0.818% |
| Use the existing multiplicative seed instead of rotation, value growth only | −1.562% | −1.556% | −0.808% |

The first child costs four bytes per environment. A lower load factor
can increase peak memory. Four single full-file screens with eight
workers accepted with the same declaration counts. The control, first
combination, combination with wider conversions and earlier growth, and
combination with earlier value growth alone used 291.31, 291.40, 290.01
and 291.46 million fuel units.

V5 adopted the Release build with wider conversions and earlier growth
in `a2a581e`. [Campaign 20261219k](submission-progress.md#round-12--binding-and-value-tables)
measured 1.59% less mean CPU time and 2.45% more peak memory than
`f4d1441`. The original eviction test used keys that now hit three
different buckets. All three V5 suites caught this. New V5 keys collide
in bucket 13,007 and retain every eviction assertion. The final
4.36.0, 4.37.0 and 4.37.1 runs each passed 2,154 V5 and 2,033 default
tests. All 278 archived reports and exits matched, including 98 required
rejections.

### Names and abstraction

Search 90 bundled a new name index, earlier abstraction memoization and
changes to the evaluator. Isolating the first two worked on top of
`a2a581e`. The rows below use that commit as the control.

| Change | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Original name index | −1.296% | −1.353% | −1.149% |
| Memoize after 32 visits when abstracting multiple variables | −0.176% | −0.331% | −0.110% |
| Bulk arena and level-list changes | −0.011% | +0.070% | +0.002% |
| Single dictionary probe with CollectionsMarshal | −0.349% | −0.244% | −0.319% |
| Index ids with a multiplicative hash | −1.235% | −1.822% | −1.093% |
| Index ids with CRC32C | −1.231% | −1.820% | −1.092% |
| CRC32C index and earlier abstraction memoization | −1.400% | −1.904% | −1.193% |

The original index stopped growing at its largest power of two even
though the entry array could keep growing. A full index could then
probe forever. The adopted version keeps the existing list and stores
only ids in the index. It scales the hash into the actual array length,
including the last partial doubling. Numeric components use all 64
bits. An intentional hash-only comparison failed the new collision
test. The two hashing variants gave similar counts. CRC32C avoids
folding numeric components to the XOR of their halves.

V5 adopted the combination in `35902fb`. All three profiles passed
2,155 V5 and 2,034 default tests each. All 278 archived reports and
exits matched, including the 98 required rejections.
[Campaign 20261219l](submission-progress.md#round-12--names-and-abstraction)
measured 2.50% less mean CPU time, 0.15% more elapsed time and 1.55%
less peak memory than `a2a581e`. On the three instruction samples the
two commits together saved 2.97%, 3.62% and 2.00% against `f4d1441`.

### Retesting the double-digit CPU savings from searches 89–92

Searches 90 and 92 added 19 and 22 paired measurements, bringing
the ledger to 1,500. These include one calibration and six newly
identified invalid checker results. The remaining 34 include diagnostic
builds. The ledger preserves the timings of invalid versions to
explain their exclusion.

Nine Neon screens reported at least 10% lower warm CPU time.
Search 90's `clean1` and `final` had identical production diffs and
the same original Core assembly hash. That leaves eight distinct
versions. I reapplied each production patch to `2dda0b0` and built
the Release CLI with V5 enabled.

For each row, the original control, rebuilt trial and current V5
(`35902fb`) shared one logical CPU. Each used its own CLI defaults.
Two launches in opposite start orders each warmed up once and ran
three measured passes. The new CPU result is the median of six
observations per build. Fuel matched the original native screens.
Host load and the number of concurrent builds differed from the
original comparisons. Guest instructions are from a separate warm
second pass with the same assemblies. Both measurements used one
worker with tiering disabled. Percentages use the round control.
The sample for 89 and 90 is 25k. The sample for 91 and 92 is arithmetic.

| Search and version | Original CPU | Retest CPU | Guest instructions | Result on other inputs |
| --- | ---: | ---: | ---: | --- |
| 89 lazy4 | −10.22% | −7.73% | −4.47% | Accepted 10k and arithmetic, sharing concerns remain |
| 90 cbn2 | −11.55% | −9.16% | +5.11% | 77 failures on arithmetic |
| 90 graph2 | −12.14% | −10.93% | −2.34% | 77 failures on arithmetic |
| 90 indmatch1 | −12.47% | −11.90% | −2.50% | 77 failures on arithmetic |
| 90 lazy8b | −10.25% | −10.16% | −0.21% | 77 failures on arithmetic |
| 90 clean1 / final | −17.43% / −12.41% | −11.68% | −2.98% | 77 failures on arithmetic |
| 91 head4c | −13.39% | −6.96% | +0.37% | Accepted 10k |
| 92 lazy_delta2 | −10.09% | −8.53% | −0.21% | Accepted 10k |

All four double-digit CPU retests rejected valid arithmetic declarations
starting at `Function.Embedding.min_injective` (8,379). None of the
eight versions saved 10% of instructions on its original sample.
The largest instruction saving was 4.47% in 89. Even removing
the counts attributed to libc memory copies, moves and fills in
both arms left that result at 4.31%.

#### Where the failures came from

I replaced parts of 90's final build with their original implementations,
one at a time. Reverting inference, core reduction or multi-step delta
unfolding left the same 77 failures. Restoring ordinary full weak-head
reduction made the arithmetic sample pass. Restoring all three reduction
paths also passed it. Their 25k CPU savings fell to 5.40% and 6.43%.
Current V5 saved 5.15% and 6.57% respectively in the same comparisons.

The first repair passed 2,150 tests on each of the three Lean profiles,
all 270 small replays, `cedar` and `con-leche`. It then rejected 7,303
declarations on `cslib`. Independently, the first full Mathlib rotation
retried on one thread, reported the first failure at `SSet.boundary._proof_1`
(129,460) and exited 70 at declaration 423,860 with an index exception
in `ReduceLazy` during projection. Both campaigns ended on these errors.
No full timing result for this patch is valid.

The second repair restored full and core weak-head reduction and
ordinary delta unfolding. It kept lazy evaluation for closed Boolean
comparisons. With eight workers it checked 397,608 declarations on
`cslib` and 714,712 on Mathlib. Each run assumed four axioms and had
zero failures. These were single correctness runs. This version still
uses the original name index with the growth limit described above.

| Guest instruction change from `2dda0b0` | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Search 90 with ordinary full weak-head reduction, excluded | −4.60% | −5.17% | −2.88% |
| Search 90 with all three reduction paths restored | −5.93% | −6.73% | −4.77% |
| Accepted V5 at `35902fb` | −6.40% | −11.03% | −7.66% |

The second repair used 2,608,114,610, 9,557,097,287 and 2,893,417,802
guest instructions. That is 0.50%, 4.83% and 3.13% more work than
accepted V5. It did not advance to a complete replay.

The current build already checks open lambda arguments directly and
shares recursor domains. I separately tried avoiding local values for
unused binders on top of `35902fb`. The domain checks stayed in place.

| Additional change | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Skip unused local values in forall and telescope checking | +0.038% | +0.079% | +0.021% |
| Extend that to matching declaration binders | +0.071% | +0.101% | +0.049% |
| Extend both to lambda and let checking | +0.066% | +0.258% | +0.003% |

#### Search 92's final build

The initial test source had a missing helper. The revised test log
ended without a verdict. I ran its saved patch separately on all
three profiles. All three sampled test hosts were processing
`Different_literal_tails_on_an_opaque_sum_are_unequal` with repeated
calls through `LazyWhnfCore` and `ForceWhnfSlot`. The 25k guest run
had reached about 4 GiB resident and one proof alone had used
2,888,709 steps. I stopped these four diagnostic processes after
identifying the regression. The completed checks accepted 10k
and arithmetic. Against the round control, arithmetic used 2.76%
fewer instructions and 10k used 4.19% fewer. The first-child binding
idea from this search was independently recovered in `a2a581e`.

### Neon and Fable in round 12

I used the [rounds 10 and 11 scoring method](#opus-55-and-astra-in-rounds-10-and-11).
For each original final patch, average the percentage of guest
instructions saved against `2dda0b0` on 10k, 25k and arithmetic.
Positive scores mean savings. Each team mean gives equal weight to
each final patch that completed all three samples with matching
verdicts and counts. The [standalone measurements](#independent-instruction-checks)
precede the repairs and combinations. A score does not imply that
the patch passed the subsequent sharing and full-library checks.

| Team | Paired screens | Scored finals | Mean saving | Median saving | Improved all three |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fable 5.2 | 88 | 3/4 | +0.47% | −0.02% | 1/4 |
| Neon | 67 | 2/4 | −1.76% | −1.76% | 0/4 |

| Search | Team | Mean saving | What carried forward |
| --- | --- | ---: | --- |
| 96 | Fable | +1.66% | Direct checks for open lambda arguments and a narrower arrow matcher |
| 95 | Fable | −0.02% | Measuring uses helped identify sharing costs |
| 93 | Fable | −0.24% | Carrying closed comparisons across resets cost instructions on all samples |
| 89 | Neon | −0.41% | Best single sample at +2.43% on 25k, lost sharing in the budget test |
| 91 | Neon | −3.10% | Fewer allocations accompanied more instructions on all samples |
| 90 | Neon | Unscored | 77 false rejections, recovered name indexing and earlier abstraction memoization separately |
| 92 | Neon | Unscored | Incomplete 25k and test runs, first-child binding independently recovered |
| 94 | Fable | Unscored | Conversion and retention diagnostics only |

Fable won all six pairwise comparisons of scored finals. Its lead
depended on 96, the only original final to save instructions on all
three inputs. The sample is small, and the inputs overlap.

After integration, the changes adapted from 96 in `89bc57c` saved
1.85% on average against their immediate predecessor. The changes
adapted from 90 in `35902fb` saved 1.50% by the same measure.
These increments include integration work on different baselines.
The first-child binding in `a2a581e` also appears in search 9 and
the earlier V4 trials, so it receives no exclusive team credit.
The combined round result includes independent work and older ideas.

## Round 13 · V5 at 8b11835

### Reusing captures when evaluating an application

The graph lookup already reads the first and last bound variables
when an expression depends on one or two small indices. I tried
reading operands for unary and binary constant applications and
unary neutral variable applications directly from that entry. I
kept traversal charges, fallback on lambda heads, spine flattening
and the independent type judgment. All three one-worker samples
matched the control's verdict, declaration counts and fuel on both
passes. The warm pass with tiering off cost more guest instructions
in every case.

| Input | Control | Reuse | Change | Direct cases / application evaluations after cache misses |
| --- | ---: | ---: | ---: | ---: |
| 10k | 2,595,182,908 | 2,604,003,166 | +0.34% | 16,560 / 353,116 |
| 25k | 9,116,750,237 | 9,154,758,124 | +0.42% | 68,543 / 1,417,514 |
| Arithmetic | 2,805,399,017 | 2,816,682,007 | +0.40% | 25,678 / 443,718 |

The last column comes from a separate instrumented native run of
the ordinary evaluator. It excludes the reverse evaluator and
applications already forced in inference. On 25k the new path
inspected 339,243 tagged entries, yet only 20.2% qualified. The
same argument ids become cheap to read after the initial graph
lookup primes the binding cache. Drop this version before full
validation. A broader design would need to eliminate source walks
or graph operations as well.

### Search 97 · recursor rules and occurrences

The original entry changed four parts of inductive admission.

1. Check a stated recursor rule against the derived syntax while
   ignoring binder annotations. Every node kind, domain, body and
   leaf must agree. Different spellings of a domain still go through
   the existing conversion check. Reduction uses only derived rules.
2. Memoize mentions of declared names by expression id, family
   dictionary, number of members and arena rollback epoch. Skip
   subtrees without mentions during uniformity and nesting checks.
3. Before normalizing a constructor field or an opened codomain,
   test whether it mentions any family member. Earlier definitions
   cannot introduce the fresh names when unfolded. Still check
   positivity on the reduced form whenever a member is mentioned.
4. Collect free variables for each domain queried by implicit binder
   inference in place of one occurrence walk per pair of binders.

The 25k screen counted 948 inductive admissions. Warm timing probes
placed this phase near 13% of CPU time. The final two paired screens
used 1.47% and 1.56% more CPU, with 7.56% more allocation and 2.64%
less fuel. The rule check alone increased allocation by 11.02% on
that screen. The cause remains unresolved. The largest 1,000
declarations accounted for about 75% of sampled declaration time.
The timing probes include their own overhead.

The 59 recorded runs cover the individual changes, combinations,
paired controls, JIT warmup, GC, per-declaration and per-method
timers, built-in checks and session reuse. Quadrupling lossy caches
barely changed fuel. Growing the syntax tables to 65,536 slots and
preallocating the store increased CPU time. Disabling the stack
probe invalidated one diagnostic. Seven further attempts had no
usable pair. One set the repeat count to zero, five failed to compile
the instrumentation and a change to the instrumented method
signature broke the benchmark caller.

The first test run was interrupted. Later attempts caught an analyzer
error and two failures in a new fixture. After repair, each profile
passed 2,160 tests. Ignoring expression kinds broke one test on
shared syntax. Removing the set identity check initially went
undetected. Adding a check for structure eta caught that fault
in both kernels.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| Check rule annotations separately | +0.011% | −2.216% | −1.560% | −1.255% |
| Memoize family mentions | −0.981% | −0.017% | −0.355% | −0.451% |
| Check for a mention before reduction | −0.073% | −0.052% | −0.063% | −0.063% |
| One free variable set per domain | +0.101% | −0.126% | +0.096% | +0.024% |
| Original entry | −0.961% | −3.342% | −1.892% | −2.065% |

### Search 98 · stack checks, table resets and inductive scans

The 25k probe counted 4.84 million calls to `Burn` per pass. The
control asks the runtime about remaining stack space on every call.
The entrant also estimated 284 MB of value index clears and 142 MB
of closure index clears. The original entry combined three ideas.

- Delay the next runtime stack check until the stack grows another
  16 KiB beyond a successful check.
- Tag value and closure ids with a three-bit session counter so a
  reset only clears the index when the counter wraps.
- Reuse the visited set, memo and pending nodes across inductive
  occurrence checks. Nested scans use separate storage.

The original entry saved 1.76% warm CPU and 4.84% allocation on 25k.
It passed 2,176 tests on each of Lean 4.36.0, 4.37.0 and 4.37.1.
The stack change can defer a decline past the runtime's safety
threshold. Exclude that entry from scoring and integration. The ledger
adds 29 paired screens, including two identical-binary controls and
17 runs marked invalid because they used that delayed check.

The guest instruction estimate of 6% on 25k counted each byte cleared
as an instruction. The current control spent 144,567,160 guest
instructions in functions named for `memset` across the entire pass.
Epoch tags saved 24,724,352 of those instructions. Work elsewhere
increased by 63,470,232 instructions, leaving a net cost of 38,745,880.
The extra work includes decoding entries during lookups. Discard the
index changes. Counts for bulk memory operations can differ between
Cachegrind and hardware.

I tried caching only the deepest stack position already approved by
the runtime. The runtime check and address marker share a non-inlined
frame. Every new low address requires a successful runtime check
before updating the saved position. Both session entry points reset
it. This assumes a downward-growing, fixed thread stack, as on the
Linux x64 host used here.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| Original entry with delayed stack checks, excluded | −2.142% | −1.484% | −1.577% | −1.734% |
| Epochs in both indexes | +0.402% | +0.425% | +0.455% | +0.428% |
| Reuse inductive walk storage | −1.293% | −0.430% | −0.591% | −0.772% |
| Probe at each new stack depth | −0.715% | −0.893% | −0.845% | −0.818% |
| Storage reuse and checks at each new depth | −2.001% | −1.324% | −1.427% | −1.584% |
| Previous combination from 99, 100 and 102 | −0.426% | −0.330% | −0.350% | −0.369% |
| Previous combination plus both changes | −2.008% | −1.652% | −1.784% | −1.815% |

All six new builds matched the control's verdicts and declaration
counts on both passes. The two retained changes saved 1.452% on
average against the previous combination. Fuel stayed identical to
that combination on all three inputs. The result needs full-file
validation. The checker processed 456 inductives in the first 10,000
declarations and 7,162 in the full 721,845.

Of the original seven stack tests, the three acceptance, rejection
and recovery tests passed on the revised guard. Four tests expected
the delayed check's call counts. The revised guard made two or three
runtime calls on shallow terms and 2,001 on a chain of 2,000 nested
applications. New tests require reuse at shallow depths, a fresh check
per session, a check on a different thread and checks as depth grows.
Removing session resets broke two tests. Reintroducing the delay
reduced 2,001 calls to 201 and failed the deep chain test.

The combined trial passed 312 focused tests on Lean 4.36.0. A separate
diagnostic checked every reused answer against the runtime. It passed
286 focused tests and all three sample files with baseline fuel.
No reused answer contradicted the runtime on these runs.

The entrant's fault builds also caught missing session resets and
unconditional runtime calls. A stale-entry fault failed to build
with CA1822. Its replacement combined three faults and failed five
epoch tests before the run was stopped. Skipping the clear on wrap
failed two randomized differential tests before that run was stopped.
Neither interrupted run established a final failure count.

Other attempts included dropping a forced collection, retaining
dictionary capacity, reserving larger initial arrays and asking the
runtime to postpone collections. The first reservation run failed
at declaration 17. The revision increased working set from about
304 to 534 MB. The collection experiment covered only a fixed
allocation window. Two other probes failed to compile with CS1503
and CS0133. Instrumenting the checker with detailed timers added
54.96% CPU, so use those profiles only to locate work.

### Search 99 · inlining and exception handling

The arithmetic screen added 22 paired records, including a calibration.
One profiler build failed CA1822. Instrumentation suggested that about
half of sampled constant-headed evaluation misses came from reduction.
Fewer than 1% of arguments evaluated in the inference probe occupied
proof positions. Those observations concern this arithmetic workload.
The timings include instrumentation overhead.

Five experiments removed or replaced the runtime stack check. They are
marked invalid for performance comparisons. Removing the depth cleanup
in the evaluator also failed to improve the native screen. Neither
change appears in the final entry.

The session experiment changed a library default that the CLI overrides.
I reran the control with explicit `DIESIS_RUN_TERMS` settings. At
1,048,576, 4,194,304 and 16,777,216 terms, the one-worker arithmetic
runs used 1,498,018, 1,463,352 and 1,463,352 fuel respectively. The
current setting already captures the saving here.

The final entry removed two exception handlers that only updated a
local and split out cache misses in `TypeOf` and the general universe
set comparison. The production patch and assembly hash matched the
earlier `inl1` screen. Native CPU time moved from −0.65% to +0.51%
between those comparisons. I rebuilt the two changes separately.
Each variant matched declaration counts and fuel on both passes.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Original final entry | −0.180% | −0.161% | −0.160% |
| Remove exception handlers alone | +0.131% | +0.126% | +0.117% |
| Inline frequent cases alone | −0.297% | −0.283% | −0.268% |

The original final entry passed 2,159 tests on each of Lean 4.36.0,
4.37.0 and 4.37.1. Allowing reuse under any other nonempty universe
parameter set broke three new tests and one existing test. Keep the
inlining change alone for combination trials.

### Search 100 · peeling successors from natural number sums

Arithmetic profiling traced several costly conversions through
structural recursion, including `Nat.add` and projections from the
recursion result. The log adds 21 paired screens, including one
calibration. Two diagnostic builds and the first attempt to replace
checked array access failed to compile. The second array trial used
unchecked indexing and is excluded from performance comparisons.

The candidate uses the equations checked when admitting `Nat.add`.
When comparing `Nat.add x (k + 1)` with a successor it compares
`Nat.add x k` with the predecessor. At offset one the left side of
the new comparison is just `x`. The first trial ran ahead of eager
arithmetic and exhausted the step budget in an existing test. A new
test using an offset above 2⁶⁴ exhausted the stack budget. The
revised version lets ordinary numeric reduction run first and applies
the shortcut to positive small literals up to 64 or a successor.
The final large-offset test uses 500 and exercises the fallback.
It does not establish behavior above 2⁶⁴.

The final version passed 2,159 tests on each of Lean 4.36.0, 4.37.0
and 4.37.1. Using `x` as the predecessor at every literal offset
broke a new successor test and an existing randomized differential
test. The arithmetic screen saved 3,244 fuel units out of 1,463,352.
The two native screens with the same production binary differed in
CPU savings, 0.74% and 0.08%.

I also tried recognizing addition after looking up the two declarations
for unfolding. This limits the new check to cases with one visible
definition and leaves projection comparisons alone.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Original final entry | +0.096% | +0.184% | +0.172% |
| Reuse the declaration lookup | −0.076% | −0.034% | −0.031% |

Both versions saved exactly 3,177, 6,443 and 3,244 fuel units on
these inputs. Both matched the control's declaration counts and
verdicts on both passes. Moving the check changed how often the
engine paid to recognize a sum. The instruction advantage is small
and needs confirmation in combination.
The narrower version passed all 57 tests in the natural successor,
lazy delta and randomized differential groups on Lean 4.36.0.

### Search 101 · one limit per step and fewer helper calls

A warm 25k pass made 4,835,957 calls to `Burn`, created 2,515,855
closure nodes and requested 2.74 million application interns. Of
921,864 open application verification misses, about 85% were first
visits to a proof node. A probe that evaluated rigid terms before
verification found only 111,000 possible judgment hits. The final
entry targeted work paid on first visits as well as on cache hits.

- Compare the running step count to the nearer of the caller's
  allowance and the speculative reduction deadline. Saturate the
  upper bound for an unlimited allowance. An installed resource
  budget still receives every step. The closed machine borrows the
  remaining allowance and returns it even on failure.
- Inline closure, application and constant helpers, including the
  two memo checks from search 99. The JIT declined to inline the
  generic neutral evaluator.
- Grow the two syntax tables from 4,096 to 16,384 slots. The original
  tables recompiled 256,000 binder and 193,000 application entries.
- Try the closed case one call earlier in the reverse evaluator.

The 24 rows include a cold dump, an identical control, event counters,
timing probes and a sampler. Probes covered conversion heads, repeated
environments, resource checks, table misses and inductive admission.
The inductive timing probe missed some phases. The first equality
probe failed definite assignment and two sampler builds mishandled
conditional compilation and generic constraints. Five JIT listings
interfered with the timing parser. The final binary averaged 0.36%
less warm CPU across 55 pairs, with a 0.27 percentage point standard
error. The 25k instruction count gives a clearer signal.

All 2,160 tests passed on each profile. Three faults in the allowance,
resource callback and speculative deadline failed 3, 3 and 13 tests.
A new test exposed a separate error. When the resource callback
throws on the first step, the control counts one attempt and returns
all 10 units to the caller. The original entry returned 9. Seven
affected screens are marked invalid. The repair moves the starting
count forward one step on this exception path before rethrowing.
The test passed on the control, failed on the proposed code and
passed with the fix. The corrected combination passed 364 focused
tests including this case.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| Combined step limit, original | −0.392% | −0.478% | −0.481% | −0.450% |
| Inline helpers | −1.085% | −1.134% | −1.034% | −1.084% |
| Larger tables | −0.289% | +0.185% | −0.359% | −0.154% |
| Earlier closed case | +0.083% | +0.082% | +0.066% | +0.077% |
| All four, original entry, excluded | −1.668% | −1.287% | −1.760% | −1.572% |
| All four with budget fix | −1.660% | −1.284% | −1.752% | −1.565% |
| Previous combination from 98–100 and 102 | −2.008% | −1.652% | −1.784% | −1.815% |
| Combined with original entry, excluded | −3.291% | −3.293% | −3.267% | −3.284% |
| Combined with budget fix | −3.291% | −3.292% | −3.271% | −3.285% |
| Also drop the earlier closed case | −3.388% | −3.412% | −3.349% | −3.383% |
| Also restore the original tables | −3.616% | −2.966% | −3.014% | −3.199% |

All measurements matched the reference verdicts and declaration
counts in both passes. The standalone changes kept fuel unchanged.
All combinations retained the fuel counts from the previous
combination. Keep the corrected limit, inlining and larger tables.
They lowered instructions another 1.597% over the combination
from searches 98–100 and 102. The early closed case lost on every
input, both alone and with the other changes. Restoring the original
tables helped 10k but cost more on both other samples.

### Search 102 · comparing lambda bodies before evaluation

On 25k the diagnostic walk succeeded for 34,178 of 47,606 lambda
comparisons. Caching by the two syntax ids alone would be unsafe.
In a separate diagnostic, 3,918 of 28,700 successful walks and 3,269
of 23,119 unsuccessful walks repeated an earlier pair of ids on the
first pass. The same ids gave a different answer on 52 occasions.

The final entry opens matching lambda binders as usual, then compares
the remaining bodies if their syntax differs and at least one needs
evaluation. The walk checks captures, nested binders and universe
instances. A table tracks pairs already seen at the same binder depth
during this walk. At 1,024 visits ordinary conversion takes over.
An earlier version tried both lambdas and function types with 256
visits. That version and the first lambda-only trial both cost about
0.2% more warm CPU. The final entry used 1.56% less in another run.

Instrumented runs of the control and final mechanism on 25k showed
that 18,198 of 27,879 walks succeeded. The walk made 1,009,536 visits
to avoid 69,036 evaluation misses, or 14.6 visits per miss. Conversion
calls fell from 561,082 to 530,164 but traversal steps rose from
19,078,020 to 19,665,801. A declaration near its traversal ceiling
could therefore run out of budget sooner.

I also tested a single path through applications. Each operand must
be identical under its captures, resolve to the same variable value,
or be the one application argument left to visit next. Both versions
require the same universe substitution. The second checks whether
both bodies can already be evaluated from leaves or cached values
before attempting the walk.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| Original final entry | +0.143% | +0.060% | +0.084% | +0.096% |
| Single path | −0.035% | −0.024% | −0.005% | −0.022% |
| Single path after checking both caches | +0.047% | +0.102% | +0.059% | +0.069% |
| Inlining and addition from 99 and 100 | −0.387% | −0.300% | −0.315% | −0.334% |
| Single path with inlining and addition | −0.426% | −0.330% | −0.350% | −0.369% |

Both single-path variants saved the same 718, 452 and 618 fuel units
relative to the control. Looking in the cache first cost more than
it saved. Adding just the single path to the combination from 99 and
100 saved a further 0.035% on average. These small differences are
from single guest instruction counts. Keep the single path for the
combined trial. All four new builds matched the control's verdicts
and declaration counts on both passes.

The combination passed 108 focused tests on Lean 4.36.0. The new
cases check shifted captures at application depths 1, 3 and 2,000
and a shared body with two compound arguments at each of 18 levels.
Ignoring the difference between two variable values broke all three
wrong-capture cases on single paths and two randomized differential
tests. The shared case still fell back to ordinary conversion.

The original entry passed 2,166 tests on each of Lean 4.36.0, 4.37.0
and 4.37.1. Ignoring capture identity broke four tests initially.
A declaration test used identical syntax on both sides and missed
the new path. Changing it to use two syntax ids exposed two more
failures. The large case still used the ordinary fallback.

The log adds 24 paired measurements including two identical-binary
controls. Only alpha256, alphapeek, c1build and final measured
uninstrumented candidates. JIT disassembly interrupted parsing of
the first listing, and the third JIT diagnostic produced no inlining
listing. The proof probe itself raised fuel by 14.76% because it
inferred arguments in advance. It identified 8,844 proofs among
710,287 compound arguments whose values were needed. The reset probe
found 238,000 live values across 37 session starts, compared with
about 2.1 million values created during a pass. Neither measurement
supports a large saving on this input.

### Search 103 · a second walk over argument types

The arithmetic log adds 26 paired measurements including two
calibrations. The duplicate diagnostic name in prof5 prevented a
build. Profiling a name from the wrong table in prof7 aborted the
run at declaration 118. The detailed timers themselves increased
CPU time by as much as 102%. Their region timings are approximate.

The checker could often have used a result it already knew. Of
68,603 binder matches that failed, evaluating the expected type
produced an identical value in 12,823 cases and a known equal pair
in 38,085. A second walk over the general patterns tried to establish
agreement directly. It could visit multiple compound children and
compare function bodies under binders, checking each capture and
universe substitution. After 64 visits it fell back to ordinary
evaluation and conversion.

On arithmetic, requiring identical leaves resolved 11,081 cases.
Allowing a previously successful conversion at a leaf raised this to
30,524 of 55,379 attempts. Fuel fell from 1,463,352 to 1,457,905 but
traversal steps rose from 6,743,017 to 6,903,716. The warm CPU change
of −0.48% was smaller than the −1.00% identical-build calibration.

I tried consulting the positive conversion cache in the original walk
when a register value differed. A second variant also treated a closed
compound argument as a leaf if the store already had its evaluated
value for the current universe substitution.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Original final entry | +0.394% | +0.486% | +0.238% |
| Register comparisons in the first walk | +0.007% | +0.014% | +0.041% |
| Also reuse closed operands | −0.003% | +0.015% | −0.006% |

All three versions matched verdicts and declaration counts on both
passes. None reduced mean instructions. The final entry passed 2,169
tests on each of Lean 4.36.0, 4.37.0 and 4.37.1. Ignoring capture
identity broke six tests. Treating a failed comparison as evidence
of equality initially passed because the positive control had already
cached a judgment. Running the two cases separately caught that fault.

Two other trials explored retention. Increasing the session budget
eightfold left fuel and allocation unchanged. Replacing exact sharing
inside reductions with a direct-mapped cache cost 0.57% more fuel and
0.23% more CPU. Exclude it from consideration because eviction could
cause repeated evaluation of shared terms.

### Search 104 · matching closures at different binder depths

The arithmetic input contributed 18 paired measurements including
two identical-build calibrations. An earlier calibration produced no
measurement. Two profiling builds failed with CS0246 and CS0106.
The five-repeat calibration moved CPU time by −1.60%, larger than
the final candidate's −0.26%. The eightfold retention trial left
fuel and allocation unchanged on this input.

One diagnostic found 26,568 of 72,084 outermost binder comparisons
had matching syntax after accounting for different capture indices.
These comparisons used 424,564 of 2,274,604 traversal steps in the
binder comparisons. This includes 21,372 lambda pairs and 5,196 pairs
of function types. A bound variable can move to another index under
additional binders while still referring to the same value.

The shortcut first requires the same universe substitution and, for
dependent function types, identical domains. It walks both expressions
together, matching terms that read no captures by id and checking each
capture by value. Projection names and field indices must agree. A
mismatch, unsupported form or exhausted allowance leaves the question
to ordinary conversion. Each visit counts against the traversal budget.

On arithmetic, allowances of 48, 128, 256, 512 and 4,096 visits saved
3,403, 5,066, 6,318, 6,378 and 6,420 fuel units. The final entry used
256. It also read bound operands directly in neutral applications and
removed four exception handlers that only updated local variables.
Two of those handlers also appeared in search 99.

I measured each part separately and then tried the closure comparison
only on lambdas with nonempty environments, different syntax and
identical universe substitutions. Both narrower trials used 64 visits.
One visited the function first at each application. The other checked
the argument first and then continued down the function spine.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic |
| --- | ---: | ---: | ---: |
| Original final entry | +0.531% | +0.916% | +0.452% |
| Closure comparison alone | −0.023% | +0.253% | −0.217% |
| Bound operand reads alone | +0.445% | +0.552% | +0.578% |
| Remove four exception handlers alone | +0.132% | +0.136% | +0.125% |
| Captured lambdas only, function first | −0.045% | +0.170% | −0.069% |
| Captured lambdas only, argument first | −0.045% | +0.159% | −0.074% |

The original final entry passed 2,179 tests on each of Lean 4.36.0,
4.37.0 and 4.37.1. Ten initial tests used placeholder traversal counts.
Running the revised tests against the control confirmed all four
operand charge counts and failed six closure shortcut counts as
expected. The large fallback case used 3,920 traversal steps against
3,664 on the control, exactly 256 extra. Ignoring capture identity
broke five tests. Ignoring the universe substitution and projection
index together broke three.

All six builds matched the control's verdicts and declaration counts
on both passes. On 25k the closure walk alone saved 23,692 fuel
units and cost 23,092,737 extra instructions. Restricting the walk
reduced this penalty but also reduced the saving on arithmetic.
None of the six versions reduced mean instructions across the three
samples. Leave them out of the combination.

### Where argument conversion spends fuel across Mathlib

Search 103 found a small number of slow argument comparisons on
arithmetic. To check how well this generalizes, I measured fuel inside
the two calls to `ConvertArgument` in the V5 binder loop at `8b11835`.
This includes recursive conversion work and excludes evaluation of
the expected type before the call. No call contained another. The first
build failed CA2211. The next two builds grouped results by head and
then by differing operands. Their totals agreed for every head, cost
range and open or closed pair on all three samples.

The table gives each group’s percentage of total checker fuel on one
worker. Groups overlap. A comparison qualifies for the last two columns
when the types have the same `Eq` head and universe instance, identical
type argument and one identical endpoint by value id. The other
endpoint differs. The pair is open if either differing value carries
the store’s open flag. A closed pair can occur inside an open type.

| Input | All argument conversions | Calls burning ≥32 | Both headed by the same `Eq` | One open pair | One closed pair |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 27.58% | 18.49% | 16.13% | 11.19% | 1.61% |
| 25k | 37.64% | 30.45% | 26.48% | 20.91% | 3.14% |
| Arithmetic | 38.96% | 31.22% | 29.44% | 11.36% | 9.79% |
| Full Mathlib | 43.52% | 31.85% | 19.58% | 7.64% | 6.57% |

Full Mathlib accepted with 714,712 checked, 4 assumed and no failures
or budget declines. Of 22,532,470 argument conversions, 733,096 burned at
least 32 fuel units. They used 90,328,054 of 123,437,714 argument conversion
fuel units and 419,247,922 of 534,127,126 traversal steps within those calls.
The full checker burned 283,624,857 fuel units.

Grouping calls that burn at least 32 units selects 3.25% of the calls,
which account for 73.18% of fuel within argument conversion. On
arithmetic, comparisons between applications of the same `Eq` constant
used 386,174 of 456,839 fuel units in this bin and above (84.53%).
The share fell to 53.28% on full Mathlib. Of the 90,328,054 units,

- 48,127,473 went to pairs with the same `Eq` head,
- 23,865,445 to other pairs with a common constant head, and
- 18,335,136 to the remaining comparisons.

That makes the cost of reductions shared across different heads
worth measuring. The 6.57% in the last column
includes the entire enclosing comparison. Fuel measures checker
steps and gives no direct estimate of retired instruction savings.

### Combining searches 99 and 100

I kept the inlining changes from 99 and narrowed 100 to a single
equation. Once lazy delta selects the visible, admitted `Nat.add`
on one side and the other side has a predecessor, `Nat.add x 1`
can be compared as `Nat.succ x`. This removes the trial's cutoff of 64
and leaves all other offsets to ordinary unfolding. The shortcut
runs after eager arithmetic and stays out of projection comparisons.

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| Inlining alone | −0.297% | −0.283% | −0.268% | −0.283% |
| Also recognize literal one | −0.268% | −0.247% | −0.226% | −0.247% |
| Inlining plus reduction before testing for one | −0.387% | −0.300% | −0.315% | −0.334% |

Both combinations matched counts and verdicts on both passes and
passed the same 93 focused tests on Lean 4.36.0. Checking only for
a literal saved 109, 134 and 14 fuel units. Reducing the operand to
weak head normal form saved 2,289, 4,249 and 2,383. That version
saved 0.051% more instructions on average than inlining alone.

I added a case with a computed one and a computed two. Both directions
must accept the former and reject the latter. All 95 focused tests
passed. A fault that treated every positive 32-bit numeral as one
broke five tests, including the new case. Keep the version that reduces
the operand for integration trials. These are local sample measurements.
The full Mathlib diagnostic above ran on the control.

### Combined V5 changes at 14cfc44

The combined build reuses inductive walk storage, checks the runtime
at each new stack depth, compares step limits together, inlines common
helpers and keeps larger syntax tables. It compares a single path in
lambda bodies and treats addition of a computed one as successor.
The two helpers from search 99 occur only once in the build.

Compared with the round control, the warm instruction counts fell
3.388%, 3.412% and 3.349% on 10k, 25k and arithmetic. Adding the
standalone percentages would count overlap twice. The
[full-file comparison](submission-progress.md#round-13--step-checks-inductive-scans-and-conversion)
could not resolve a timing gain over prior V5.

On Lean 4.36.0, 4.37.0 and 4.37.1, each Release V5 suite passed
2,195 tests and each default suite passed 2,048. All 278 input hashes,
exit statuses, verdicts and declaration counts matched the archived
results. These include 150 required acceptances, 98 required rejections
and 30 cases allowing either verdict.

### Sonnet and Fable in round 13

Each entrant started at `8b11835`. Positive scores mean fewer warm
Cachegrind instructions, averaged over the three unrounded percentage
savings. All eight entrants delivered tested patches. One original
per team failed a correctness check. Repairs are credited separately
to avoid scoring work on different baselines.

| Team | Paired screens | Scored finals | Mean saving | Median saving | Improved all three |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sonnet 5.5 | 131 | 3/4 | +0.694% | +0.167% | 2/4 |
| Fable 5.2 | 92 | 3/4 | −0.367% | −0.373% | 0/4 |

| Search | Team | Mean saving | Main finding |
| --- | --- | ---: | --- |
| 97 | Sonnet | +2.065% | A structural comparison can settle recursor rules that differ only in binder annotations |
| 99 | Sonnet | +0.167% | Inline the common memo hits |
| 102 | Fable | −0.096% | Following just one application path recovered a small gain |
| 100 | Sonnet | −0.151% | Restrict the sum shortcut to addition of one |
| 103 | Fable | −0.373% | A second structural walk duplicated evaluation work |
| 104 | Fable | −0.633% | The shifted closure comparison and five variants lost |
| 98 | Sonnet | Excluded | A delayed stack probe left a gap of 16 KiB |
| 101 | Fable | Excluded | A throwing resource callback incorrectly consumed one unit of fuel |

Sonnet won eight of the nine pairwise comparisons of eligible finals.
The sample is small, the inputs overlap and admission of inductive
types takes a larger share on these prefixes than on full Mathlib.

The repairs matter to the integrated result. The revised stack probe
and reused scans from 98 saved another 1.452% over the first
combination of 99, 100 and 102. The repaired counter, inlining and
syntax tables from 101 then saved another 1.597%. Search 99 and
search 101 shared two changes. The combined benchmark counts them
once.

### Integrating search 97

I kept the rule comparison internal to V5 and tested the field
shortcut separately. I also replaced the per-domain sets in the
implicit binder trial with one backward walk. A later domain
contributes its free variables when its binder is explicit or
reaches an explicit binder. One visited set handles the telescope.
All 236 focused tests matched the old binder algorithm. A fault
that ignored reachability broke two recursor tests. The backward
walk lost on two samples, so I left it out.

| Guest instruction change from `14cfc44` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| One backward walk | +0.080% | −0.060% | +0.073% | +0.031% |
| Backward walk and rule check | +0.103% | −2.311% | −1.375% | −1.194% |
| Add the field shortcut | +0.042% | −2.362% | −1.445% | −1.255% |
| Rule check only | +0.007% | −2.252% | −1.446% | −1.230% |
| Rule check and field shortcut | −0.038% | −2.304% | −1.513% | −1.285% |
| Add a memo for field occurrences | −0.064% | −2.313% | −1.531% | −1.302% |

| Guest instruction change from `8b11835` | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| Earlier combination | −3.388% | −3.412% | −3.349% | −3.383% |
| Rule check and field shortcut | −3.424% | −5.637% | −4.811% | −4.624% |
| Also memoize field occurrences | −3.449% | −5.645% | −4.829% | −4.641% |

The rule and field checks in `b14f020` passed 2,200 V5 tests
and 2,052 default tests on each supported profile. All 278 archived
exits and counts matched. The rule comparison saves the most on
25k. The much smaller change in full-file fuel is consistent with
how infrequently recursors occur in later declarations.

For the last row I reused the occurrence walk from search 98 and
memoized its answer per expression for the same family, member count
and arena epoch. The first comparison against `b14f020` saved 0.026%,
0.009% and 0.018%. Repeating both binaries on different cores saved
0.024%, 0.011% and 0.009%. The cache makes a small difference even
on inputs rich in inductive declarations.

I kept the occurrence memo in `40b71b8` for the repeatable guest
instruction savings. Removing the family identity check caused the
stale-family regression test to fail on both kernel routes. The
restored build passed 2,200 V5 and 2,052 default tests on each
of Lean 4.36.0, 4.37.0 and 4.37.1. All 278 archived results and
counts matched, including all 98 required rejections.

The final build used 4.641% fewer guest instructions than the
round control on the equal-weight sample mean. In the last
[full Mathlib campaign](submission-progress.md#round-13--reusing-occurrence-results)
the memo build used 0.88% more CPU and took 4.60% longer than its
predecessor. The warm guest result does not establish a full-file
instruction saving or a leaderboard position.

## Round 14 · V5 at cac2cb0

Eight Opus 5.5 entrants tackled different sources of work. The challenge
was to save over 1% of warm guest instructions, averaged across 10k, 25k
and arithmetic. Each score uses the unrounded percentage on each input,
weighted equally. The parent rebuilt each measured trial and checked
verdict and declaration counts on both passes. The 4.36.0 control used
2,505,867,716, 8,602,946,062 and 2,670,218,692 instructions respectively.

The [full 4.38.0-rc1 baseline](arena-438/README.md) remains a separate
hardware measurement. A new 25k prefix of that export has SHA-256
`3ecc466b27e2b18099b0aa843a0f99409475f4a71c8d1bf184c413adfd4e67a2`.
It checked 24,379 declarations, assumed three and had zero failures
or declines. This sample gives an independent check on the new rules.

### Comparing powers against numerals

On 4.38, the enormous-power shortcut can only apply if one side is an
application and the other a literal or `Nat.zero`. Checking these shapes
before choosing an orientation cut the new prefix from 9,572,819,939 to
9,536,196,986 guest instructions (−0.383%). Fuel stayed at 4,844,221.
Both builds rejected `bugs/nat-pow-huge` and `other/nested-index-type-param`.
All 49 focused arithmetic tests passed with the change, including both
orientations against small and large numerals and the zero constructor.
This experiment sits outside the competition score.

### Search 109 · Reusing environments

The agent withdrew both trials after the native screen. I rebuilt the
saved patches to check whether timing had obscured an instruction win.
The following are experimental measurements. Neither trial completed
the two required test suites.

| Change in guest instructions | 10k | 25k | Arithmetic | Mean |
| --- | ---: | ---: | ---: | ---: |
| subcap1 · exact key for one capture under universe substitution | +0.158% | +0.176% | +0.156% | +0.163% |
| leafcall1 · bypass the closure graph for simple constant calls | +0.781% | +0.660% | +0.707% | +0.716% |

Both cost more on every input despite small fuel savings. The 25k
native screens each allocated about 32 MiB extra. Separate .NET
GC allocation traces showed each trial growing both the value and
memo arrays, with a 16,777,248-byte allocation for each array.
The control avoided that growth. The smaller samples also regressed,
so the 25k allocation alone cannot explain the results.

The nine instrumented trials in the ledger (`diag1` through `diag9`)
are for event counts only. On 25k, `diag9` found 351,473 memo hits
and 355,538 misses for the simple calls. Skipping the memo restored
almost as many computations as there were misses. A counter in
`diag8` shared a timer slot, so use `diag9` for these counts.
Growing the binding cache eightfold removed only about 4% of misses.
A new layout for these paths would need to make hits cheaper while
retaining reuse.

### Backlog retests during round 14

I filtered the 1,734 paired screens through 109 for at least two warm
repeats, a CPU saving of at least 0.7% and lower elapsed time. The 188
matches include adopted changes, overlapping variants and timing noise.
The new trials below use the round 14 guest instruction protocol.
They are separate from the paired native screens in the CSV ledger.

| Guest instruction change | 10k | 25k | Arithmetic | Mean | 4.38 holdout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Multiplicative seed for pair fingerprints | −0.072% | −0.062% | −0.073% | −0.069% | −0.061% |
| Four times as many checked expression slots | +0.010% | −0.073% | −0.016% | −0.026% | |
| Mask single ids directly | −0.060% | −0.082% | −0.055% | −0.066% | |
| Select a direct recursor branch during comparison | −0.159% | −0.125% | −0.476% | −0.253% | |
| Also skip known ineligible definitions | −0.290% | −0.272% | −0.639% | −0.401% | −0.176% |
| Filtered selection, seed, direct ids and power guard | −0.394% | −0.410% | −0.754% | −0.519% | −0.659% |
| Also widen the checked expression table | −1.689% | −0.490% | −0.752% | −0.977% | −0.687% |

The seed and table size came from the earlier binding experiments.
The seed cost one extra fuel unit on 25k. The single-id trial kept
the xor on inference ids. The combinations omit it on V5 because it
only permutes the slots. Epoch, full key, visibility and universe checks
still apply. The pair eviction test uses three keys in bucket 7,811.
The new single-id tests use distinct keys 65,536 apart and exercise
both reset paths.

The 10k change from widening the table repeated on the same core.
The two combinations took 2,496,225,838 and 2,463,563,836 instructions
on the repeat. In the original comparison, the difference outside
named libc copy and clear routines was 32,511,676 instructions.
This effect varied sharply by input. The holdout saved only another
2,618,555 instructions from widening. A wider session table costs
49,152 additional entries per worker. Scratch tables stay unchanged.

Search 89 found cases applications on the comparison path. V5 can
select a branch when one unfolding exposes the recursor directly.
A wrapper calling another definition still unfolds normally. A negative
cache entry only skips the attempt for the same declaration object.
Neither the selected value nor its weak head result goes into the
single-step delta slot. Two tests check that distinction with an open
alternative and a wrapper. The filtered trial saved 6,217, 22,206 and
12,633 fuel units on the three samples, identical to unfiltered selection.

The smaller combination passed 2,227 V5 tests on each of 4.36.0 and
4.38.0-rc1. All 457 non-library Arena reports matched, including exits
and counts. The first seed-only test assembly was outside the source
tree, preventing five tests from finding the measurement script. All
2,223 passed when I ran that assembly inside its source tree. An initial
combination patch had an incorrect hunk length and failed before building.

### Searches 105, 107, 108 and 111

| Guest instruction change | 10k | 25k | Arithmetic | Mean | V5 tests per profile |
| --- | ---: | ---: | ---: | ---: | ---: |
| 105 · compare closures across binder layouts | −0.095% | +0.477% | −0.472% | −0.030% | 2,237 |
| 107 · extend spines without staging the prefix | −0.189% | −0.260% | −0.322% | −0.257% | 2,242 |
| 108 · select a branch from an unfolded body | +0.037% | −0.362% | −0.370% | −0.232% | 2,228 |
| 111 · move cold paths out of hot methods | −1.611% | −1.550% | −1.588% | −1.583% | 2,228 |

The four searches add 61 native records. Each final patch passed its
tests on both 4.36.0 and 4.38.0-rc1. The scoring builds were independent
Release publishes. All matched the verdicts and declaration counts.

- **105** extended search 104 to compare constants and sorts under
  different substitutions. Ignoring escaping variables, universes or
  bound indices broke 10, two and six tests respectively. On 25k the
  final patch saved 32,137 fuel units but added 41,029,186 instructions.
  An early diagnostic found that one session crossed 524,288 values
  even as the total number of values fell. This is the same allocation
  effect as in 109.
- **107** compared the existing prefix and new arguments separately,
  copying only on insertion. The native CPU screen moved by +0.091%.
  A first test missed a fault that skipped the prefix comparison. A
  collision confined to the prefix exposed it. Split-point tests
  compare against flat applications through 40 arguments.
- **108** delayed evaluation of case arguments during full reduction.
  Reversing the order of extra arguments broke the new test. A swapped
  binder initially failed 49 existing tests. The revised suite also
  caught it with a dedicated test. Native CPU rose 2.586% and 0.602%
  on two screens despite lower allocation and fuel.
- **111** moved growth, stack buffers and exception paths out of common
  calls, encouraged inlining and cached the recursor major position.
  A traversal countdown and an inline array did not help. The second
  final build failed definite assignment. The third passed both suites
  and saved over 1% on every input without changing fuel.

### Combining the first four finalists with the backlog

Two edits overlapped. I kept 111's separate stack buffer for the
extension path and routed it to the split-spine lookup from 107.
The cases code from 108 now takes the one-step restriction when
comparison calls it. Full reduction can still consume the complete
wrapper chain. The first attempt to apply the spine changes stopped
at a patch conflict before any build.

| Candidate | 10k | 25k | Arithmetic | Mean | 4.38 holdout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Wider table combination plus 107, 108 and 111 | −3.410% | −2.546% | −2.917% | −2.958% | −2.395% |
| Also 105 | −3.500% | −2.265% | −3.313% | −3.026% | −1.319% |

Both combinations returned the expected counts on all four inputs.
On 4.38 the first took 9,343,551,469 guest instructions. Adding 105
saved another 20,031 fuel units but cost 102,987,723 instructions,
of which the change outside named libc copy and clear routines was
+106,107,713. Prefer the first combination for the new Arena.
The first combination passed all 2,256 V5 tests on each of 4.36.0
and 4.38.0-rc1. These prefix measurements do not estimate a
full-file hardware instruction count.

### Search 112 · reading more export records directly

The arithmetic sample sent roughly one line in 150 to the general JSON
reader. Sampling attributed about 24% of reader time to that path.
It scans a line for the record kind before decoding the payload.
The new readers recognize the writer's exact layout for lets, levels,
non-ASCII name components, string and number literals, opaque hints
and inductives. The inductive reader records the fields before
resolving references in the general reader's order. A layout mismatch
falls back before defining any table entry. The Lean profile and export
header jointly select the inductive layout.

The ledger adds three paired screens. The last two saved 1.454% and
1.477% in warm CPU time. Batching application lines and reducing buffer
sizes did not improve the reader bench. The final patch passed 2,347
V5 tests on both profiles, including comparisons with the general
reader on malformed lines, sparse indices and invalid UTF-8. After
replacing a fault that made no change, 13 injected faults each failed
at least one test. The feature-order fault required the 4.38 profile.

| Guest instruction change from cac2cb0 | 10k | 25k | Arithmetic | Mean | 4.38 holdout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reader alone | −2.210% | −1.612% | −3.270% | −2.364% | −1.148% |
| Add reader to the wider combination with 107, 108 and 111 | −5.612% | −4.156% | −6.212% | −5.327% | −3.541% |

Adding the reader kept fuel and declaration counts unchanged on
all four samples. The new holdout used 9,233,828,646 guest instructions.
The combined 4.36 counts were 2,365,247,576, 8,245,380,424 and
2,504,340,747. Against the previous submission's warm sample counts
these are savings of 54.75%, 58.97% and 63.71%, respectively.

The combined builds passed all 2,380 V5 tests on each profile.
I ran the draft checker recipe through the Arena build function at
`b9da16e8` using a local copy of this candidate. The SDK archive
matched the published SHA-512. The build and the benchmark used
different output paths. Their assembly files differed, including
the embedded symbol paths. The method-body hashes matched in all
four assemblies for each profile. Running the recipe on all 457
non-library inputs matched the recorded exits and report counts.
These are preliminary results before the full submission replay.

### Search 106 · checked argument types and recent closures

The 33 paired runs include instrumentation of the binder loop and
conversion. Treat the diagnostic timings as instrumentation costs.
The candidate filled an empty type memo with the inferred type of a
checked argument when evaluation materialized it. It also grew the
recent closure table to half the graph capacity. A hit still required
agreement on the expression, substitution and captured bindings.

The 25k native screen saved 1.201% of fuel but cost 1.983% in warm CPU
and 9.663% in allocations. Profiling attributed most of the allocation
increase to the backing value arrays crossing a growth threshold.
The patch passed all 2,230 V5 tests on both endpoint profiles. Existing
tests caught incorrect type writes. The new tests detected reuse with
a mismatched captured binding after growth.

| Guest instruction change from cac2cb0 | 10k | 25k | Arithmetic | Mean | 4.38 holdout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Record checked types | +0.196% | +0.277% | +0.222% | +0.232% | — |
| Grow recent closures | +0.263% | −0.245% | +0.202% | +0.073% | — |
| Both | +0.450% | +0.018% | +0.391% | +0.287% | +0.108% |
| Leading combination plus both | −3.758% | −4.136% | −5.654% | −4.516% | −3.178% |
| Leading combination plus closure growth alone | −4.103% | −4.507% | −5.990% | −4.866% | −3.506% |

On the combined build, growing the table alone saved 30,146,466 guest
instructions at 25k but added 37,805,985 at 10k, 5,944,273 on arithmetic
and 3,396,161 on the holdout. All counts and verdicts still matched.
Keep the preceding combination. Less repeated work can still cost
more overall when it changes which buffers grow.

### Search 110 · generated recursors

The ledger adds 42 paired native screens. The two incomplete diagnostic
builds failed with CS0103 and CS0162. Timing probes attributed 8–10%
of the warm 25k pass to inductive admission. Checking the type of the
generated recursor took 37–54 ms in the original and 15–18 ms when
the checker reused previously checked binder types. The candidate also
shared the family occurrence memo and opened fields directly against
parameter locals. Its whole-pass warm CPU median changed by +0.106%,
close to the +0.101% calibration result. Fuel fell by 847.

The candidate passed 2,245 tests on each endpoint profile. Three
injected errors together failed 14 new cases. An additional test
exposed a different gap. In the generated recursor for `Pair α`,
replace the result sort of the motive with `α` or `Pair α`. Either
replacement is a type. Applying that motive now gives data where a
type is required. The nested telescope check validated the replacement
but kept the original motive local when checking the later domains.
All four corruptions (two replacements in two engine configurations)
passed admission unexpectedly. This used a test hook to simulate faulty
generation. It does not establish a way to produce that error from an
export. The ledger flags variants with that unchecked nested call.

The repair compares the whole instantiated domain with the type of the
local before reusing it. On mismatch the complete ordinary check decides.
A second comparison kept only the shared occurrence scan and direct
opening of fields, leaving generated type checking untouched.

| Guest instruction change from cac2cb0 | 10k | 25k | Arithmetic | Mean | 4.38 holdout |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original 110 alone, failed the new tests | −0.555% | −0.361% | +0.468% | −0.149% | −0.583% |
| Add original 110 to 02d53a2, same defect | −6.117% | −4.488% | −5.484% | −5.363% | −4.018% |
| Add repaired 110 | −5.939% | −4.400% | −5.356% | −5.232% | −3.961% |
| Add only shared scans and field opening | −6.158% | −4.404% | −6.583% | −5.715% | −3.835% |

The repaired version passed 2,406 V5 and 2,084 default tests on each
profile. It cost 22.86 million instructions on arithmetic relative to
`02d53a2`. The smaller variant improved all four measurements relative
to that build and preserved the existing recursor type check. Its
4.38 count was 9,205,692,091. The 25k, arithmetic and 4.38 runs spent
156, 48 and 4 more fuel units respectively. Each saved instructions.
The first attempt to extract the shorter test patch had an incorrect
line count and stopped before building. The final tests cover a
dependent constructor and a bad occurrence in a mutual family.

### Round 14 result

Two of eight entries cleared the 1% challenge on their own. Search
112 saved 2.364% by recognizing more export records and 111 saved
1.583% by moving exceptional paths out of hot code and improving
inlining. The combined version includes those two, 107, 108, the
smaller part of 110 and the parent experiments. All other trials
remain in the ledger or the notes above. See the [direct comparison
with the submission](submission-progress.md).

## Round 15 · V5 at 77386c2

Eight Sonnet entrants ran 173 [paired native screens](experiment-log.csv).
Four were calibrations. The 21 excluded runs cover interrupted comparison
state, skipped recursor checking, reduced stack checks and incomplete
reader validation. The remaining 148 include diagnostic instrumentation.
Five additional diagnostics failed to build (113 diag10, 118 diag1,
diag10 and diag19, 119 diag8). The key dump from 116, counters from 117
and two auxiliary files from 119 were not paired runs.

I rebuilt the finalists against the pinned Round 14 source. The
[72 guest counts](round-15.csv) use Cachegrind on the second check
with one worker and tiering off. Negative changes mean fewer instructions.
The mean gives equal weight to the two 4.36 prefixes and the arithmetic
sample. The 4.38 25k holdout is separate. All runs matched the control's
declaration counts on both passes. Rows marked † are diagnostic only.
The original combination's patch changed after the build. All 61
production files matched across the two build archives and the retained
source. Both final builds used the same verified patch.

| Search or combination | 10k | 25k | Arithmetic | Mean | 4.38 holdout |
| --- | ---: | ---: | ---: | ---: | ---: |
| 113 · compare binder bodies † | +0.217% | +0.207% | −0.159% | +0.088% | +0.565% |
| 114 · wrapper domains and stack check | −0.230% | −0.385% | −0.351% | −0.322% | −0.329% |
| 115 · sparse clearing | −0.482% | −0.022% | −0.406% | −0.303% | −0.015% |
| 116 · cache reduction intermediates | +0.001% | −0.147% | −0.253% | −0.133% | −0.044% |
| 117 · generation tags | +0.221% | +0.220% | +0.230% | +0.224% | +0.180% |
| 118 · inductive parameters and binders | −0.055% | −0.034% | −0.035% | −0.041% | −0.040% |
| 119 · cold paths and stack check, repaired | −0.774% | −0.773% | −0.862% | −0.803% | −0.734% |
| 120 · original reader † | −5.116% | −4.305% | −4.522% | −4.648% | −4.263% |
| 120 · complete prefix check | −5.129% | −4.313% | −4.538% | −4.660% | −4.270% |
| Parent · universe levels | −1.946% | −1.329% | −1.720% | −1.665% | −2.675% |
| Parent · revisit search 45 | +0.833% | +0.795% | +0.885% | +0.838% | +1.575% |
| Parent · first reader extension † | −4.684% | −3.771% | −4.114% | −4.190% | −3.718% |
| Combined with original reader † | −7.744% | −6.419% | −7.269% | −7.144% | −7.508% |
| Add constant runs and flat names † | −8.188% | −6.778% | −7.677% | −7.548% | −7.822% |
| Share level comparison rules † | −7.978% | −6.634% | −7.480% | −7.364% | −7.532% |
| Add identity guard and regression tests † | −7.965% | −6.647% | −7.487% | −7.366% | −7.517% |
| Final with complete prefix check | −7.948% | −6.653% | −7.484% | −7.362% | −7.525% |

### What carried over

* **120 won the round.** The reader consumes consecutive applications
  and binders, checking the next index against its decimal digits.
  It falls back for other layouts, wide indices and resource limits.
  An original comparison skipped bytes 16 and 17 of the forall prefix.
  All 465 published exports passed even with that error. Changing one
  byte at a time exposed it on all four V5 profiles. Comparing the
  complete prefix retained the gain. The final reader also takes runs
  of constants with up to two levels and reads numeric name components.
  An earlier extension was slower than 120 on all four inputs.
* **Parent universe trial.** Dense level ids index normal forms directly.
  Fork-local normalization of parent levels stays private. Small maxima
  use stack storage with a growing fallback. The first prototype duplicated
  the level comparison algorithm. Sharing those rules cost about 0.18
  percentage points on the old samples. Tests cover growth, overlap
  after reuse, invalid ids and maxima of widths 15 through 18.
* **114 and 119 overlap.** Both inlined the stack watermark test. Keep
  that once, with the original runtime checks and tests. The combined
  checker delays error formatting and moves literal handling out of the
  leaf evaluator. It recognizes a transparent definition returning a
  bound argument only after checking visibility, definition identity,
  universe arity and saturation. Failed matches still use conversion.
* **116 and 118.** Keep up to three intermediate weak heads under the
  existing successful-read guard. In inductive admission, skip reduction
  of explicit sorts and function types and reuse identical parameter
  domains opened under the same locals. The recursor check remains intact.

### What to avoid repeating

* Search 113 reduced 25k fuel by 30,981 but used more instructions there
  and on the holdout. Its final trial also lost the guarantee of restoring
  absent-read state on exceptional exit.
* Sparse clearing in 115 looked favorable until removing the contributions
  of libc copy and fill routines from both counts. The rest increased by
  0.23–0.29% on every sample. This sensitivity check matters because
  Cachegrind charges repeated string operations per iteration. The final
  build still saved 8.07%, 6.70%, 7.58% and 7.55% under that adjustment.
  Generation tags in 117 cost instructions even before the adjustment.
* The revisit of search 45 restricted beta memoization to the intended
  arity. Its extra lookups cost more on all four samples.
* Reducing stack probe frequency in 119 also changed a test for deep
  recursion. The repaired experiment kept the original test and probe
  frequency. The final build contains no relaxed stack limit.

### Round 15 result

At `be81747` the default build passed 2,201 tests and V5 passed 2,506
on each of 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1. The [Arena
replay](arena-438/verdicts.tsv) matched all input hashes, exit statuses,
verdicts and declaration counts across 258 required accepts, 196
required rejections and 11 flexible cases. Full Mathlib accepted with
812,809 checked, four assumed, zero failed and zero budget declines.
See [cumulative progress](submission-progress.md) for the direct
comparison against the original submission.

## Round 16 · V5 at 88bdf06

Eight Sonnet entrants and the parent tested changes on the Round 15
checker. The [native log](experiment-log.csv) adds 40 paired screens,
including diagnostic builds. Search 127's first two trials mishandled
a capture at position zero and are marked invalid. Every finalist passed
the 4.36.0 and 4.38.0-rc1 V5 suites before independent measurement.

The [raw counts](round-16.csv) use one worker, tiering off and a warm
second check. Changes below are percentages of guest instructions.
Lower is better. The mean covers the first three samples, with 4.38
as a separate check. Fuel stayed identical in the final combination.

| Trial | 10k | 25k | Arithmetic | Mean | 4.38 25k |
|---|---:|---:|---:|---:|---:|
| s121 | -0.054% | +0.197% | -0.072% | +0.024% | -0.004% |
| s122 | +0.050% | +0.072% | +0.057% | +0.060% | -0.050% |
| s123 | +0.034% | -0.016% | -0.062% | -0.015% | +0.265% |
| s124 | +0.122% | +0.039% | +0.192% | +0.118% | +0.321% |
| s125 | -0.224% | -0.227% | -0.283% | -0.245% | -0.152% |
| s126 | +0.150% | -0.003% | +0.131% | +0.093% | +0.061% |
| s127 | +0.215% | +0.271% | +0.251% | +0.245% | +0.246% |
| s128 | +0.341% | +0.446% | +0.318% | +0.368% | +0.405% |
| lists | -0.190% | -0.090% | -0.146% | -0.142% | -0.327% |
| shorthash | -0.066% | -0.040% | -0.068% | -0.058% | -0.043% |
| bulklist | -0.247% | -0.134% | -0.196% | -0.192% | -0.168% |
| parent | -0.467% | -0.251% | -0.361% | -0.359% | -0.535% |
| mixa | -0.689% | -0.480% | -0.644% | -0.604% | -0.672% |
| digits | -0.582% | -0.463% | -0.502% | -0.516% | -0.465% |
| mixb | -1.224% | -0.937% | -1.133% | -1.098% | -1.134% |

### What carried over

* Search 125 won among complete entries. Keep two arguments in locals,
  three constant-headed arguments in a small inline array, and move
  reverse evaluation misses out of the probe. Preserve the order of
  argument evaluation, beta charges, collision handling and spine keys.
* Search 128 staged batches of reader records. The complete change lost
  on every input. Extracting just its SSSE3 digit conversion won on all
  four. It groups validated digits into pairs and then groups of four,
  with the existing scalar implementation for other CPUs. The final
  version uses a zeroed vector and tests all eight digit widths.
* The parent combined direct universe list access, short-list hashes
  and a bulk-load cache. A hit requires the same arity and level ids.
  Rollback clears entries when a list is withdrawn. The combined version
  also passes the known constant node through linking. Trial mixa joins
  this with 125. Trial mixb adds the digit conversion.

### What did not carry over

* Search 121 saved 17,545 units of conversion fuel on 4.38 but almost
  no instructions. Search 122's recursive domain matching lost on all
  three 4.36 samples. Its earlier sort shortcut increased fuel by 4.3%.
* Search 123 reduced register pressure on first-slot interner hits.
  Its 0.015% mean gain came with a 0.265% loss on 4.38. Tests caught
  skipping the first candidate when the inline comparison was incomplete.
* Search 124 selected projection fields during full reduction. It cost
  more instructions on every sample. Search 126's telescope reuse was
  neutral on 25k and slower elsewhere. Pairing capture reads in 127
  regressed on every sample even after correcting position zero.
* The 124 projection build first missed a caller. The 128 reader tests
  first failed compilation on two casts. Both were repaired before
  measurement. Diagnostic dumps and compiler listings were excluded
  from the paired log.

At `43e22d4` all four profiles passed 2,508 V5 and 2,201 default
tests each. The 40 reader tests also passed on 4.36.0 with hardware
intrinsics disabled. All 465 Arena inputs matched their hashes, exits,
verdicts and declaration counts. The change is local to the performance
branch. See [cumulative progress](submission-progress.md).

## Round 17 · V5 at 26efea1

Four Opus entries (129–132), four Neon entries (133–136) and the
parent competed on the same checker. The [native log](experiment-log.csv)
adds 37 paired screens. The [instruction log](round-17.csv) records 28
builds including the control, the splits and the integrated build.
Cachegrind measured the second check with one worker and tiering off.
Negative changes mean fewer instructions. The mean gives the first
three samples equal weight. The last column is the separate 4.38 sample.

| Trial | 10k | 25k | Arithmetic | Mean | 4.38 25k |
|---|---:|---:|---:|---:|---:|
| base | +0.000% | +0.000% | +0.000% | +0.000% | +0.000% |
| s130 | -0.052% | -0.089% | -0.094% | -0.078% | -0.053% |
| s131 | -0.100% | -0.160% | -0.149% | -0.136% | -0.170% |
| node | -0.095% | -0.091% | -0.108% | -0.098% | -0.103% |
| tail | +0.042% | +0.008% | +0.047% | +0.032% | +0.001% |
| s132 | -0.028% | -0.169% | -0.260% | -0.153% | -0.048% |
| levelcheck | -0.097% | -0.060% | -0.079% | -0.079% | -0.111% |
| leveltree | -0.167% | -0.096% | -0.139% | -0.134% | -0.206% |
| reduct | +0.023% | +0.017% | -0.006% | +0.011% | +0.027% |
| exact | +0.233% | -0.098% | +0.202% | +0.112% | +0.554% |
| narrow | +0.006% | +0.009% | +0.006% | +0.007% | +0.017% |
| pos | -0.002% | +0.000% | -0.011% | -0.004% | -0.010% |
| joint | -0.429% | -0.535% | -0.680% | -0.548% | -0.498% |
| guarded | -0.404% | -0.520% | -0.683% | -0.536% | -0.477% |
| shared | -0.299% | -0.385% | -0.525% | -0.403% | -0.409% |
| s133 | -1.393% | -1.725% | -1.585% | -1.568% | -1.336% |
| s134 | -2.392% | -2.312% | -2.262% | -2.322% | -1.631% |
| s135 | +1.628% | +0.081% | +0.967% | +0.892% | +0.056% |
| arena135 | +2.295% | +0.654% | +1.591% | +1.513% | +0.657% |
| frames135 | +0.965% | +0.969% | +1.017% | +0.984% | +1.016% |
| burn135 | +1.609% | +1.736% | +1.692% | +1.679% | +2.026% |
| s136 | -2.897% | -2.378% | -2.589% | -2.621% | -2.404% |
| bulk136 | -0.534% | -0.468% | -0.507% | -0.503% | -0.475% |
| app136 | -0.788% | -0.637% | -0.708% | -0.711% | -0.682% |
| mix | -3.176% | -2.762% | -3.122% | -3.020% | -2.812% |
| fast | -4.557% | -4.288% | -4.649% | -4.498% | -4.271% |
| plus | -6.863% | -6.542% | -6.908% | -6.771% | -5.934% |
| keptb | -8.253% | -6.391% | -7.442% | -7.362% | -5.513% |

### What worked together

* Neon 136 won on both the mean and 4.38. Packing support masks in
  bulk saved 0.50% on the mean. Adding paired application digits brought
  that to 0.71%. The complete reader, including paired and triple digit
  conversion and a shared cursor for runs of records, saved 2.62%.
  All four fuel counts stayed fixed.
* Neon 134 generated recursors for single inductive families using bound
  variables directly. Open locals remain necessary for hidden indices,
  positivity checks and parameter conversion. The final version uses
  one structural walk and preserves the public direct comparison path.
  Cache hits on a rule prefix require the same recursor, arena epoch
  and pair of domain ids. The derived rule still determines reduction.
* Neon 133 specialized evaluation, including short beta bodies, stack
  checks and capture reads. We kept the gains despite 118 more units
  of fuel on 4.38. The combination omits recursive prefix hints to avoid
  adding recursion on long spines.
* Opus 132 led that group on the mean. It memoized intermediate weak
  head reductions. The integration restores the scratch position even
  on interruption. Opus 131 led that group on 4.38. Extending the last
  spine alone lost, but it helped with the memo beside each value.
  Opus 130 reused demanded application spines while retaining argument
  checks. Its 25k fuel rose by 148.
* The parent combined universe kind, flag and payload reads in
  `leveltree`. Trial `joint` added 130–132. Trial `guarded` added
  restricted unfolding reuse. Trial `shared` also consolidated closed
  checks, restored chain state on exceptions and specialized the lookup
  of successful comparisons. Trial `mix` added the reader, `fast` the
  evaluator, `plus` the original recursor changes and `keptb` the
  corrected recursor implementation. The reader, evaluator and recursor
  changes each helped on top of the previous build.

### Safety failures and losses

* Opus 129 withdrew the transitive conversion cache. The lambda
  counterexample in `Shared_lambda_arguments_do_not_chain_nontransitive_conversions`
  was wrongly accepted on both V5 profiles and again in the independent
  reproduction. The three affected native trials are marked invalid.
  A passing replay of one archived rejection did not expose this bug.
* The replacement reuses only identical results of two actual one-step
  unfolds of visible definitions with matching heads and argument counts,
  after checking universe arity. It never composes arbitrary successful
  comparisons. The first test passed on the unchanged control because
  both values already had the same weak head result. A lower alias
  isolated the intended path. The control then exceeded its budget and
  the repaired build passed. This helps that case despite a small cost
  on the samples. Quadrupling exact cache slots also cost instructions.
* Four new tests for 134 reproduced two overflow and two allocation
  errors when a malformed declaration claimed huge binder counts.
  The final build grows storage as it encounters binders, checks index
  arithmetic and rejects malformed telescopes. It uses a real binder
  to preserve the open context for rule comparisons.
* Neon 135 lost on all four samples. Separating arena access, exception
  frames and budget changes produced three larger losses. The native
  timings alone would have been misleading.
* Incomplete trials included 129's first diagnostic, 133's leaneval
  and eval5, 134's first diagnostic and bvar1, and 135's t2_eh_struct.
  The first integration script for the binder fix matched two lift
  sites and stopped before building. These have no paired scores.
  Initial fixtures needed corrections for 133–136, including a universe
  name, open context, checker construction and a self-referencing name.
  Six layout assertions in 131 now check the exact linear pool size.
  A deliberate erased-argument fault in 130 failed 107 tests and a
  nested scratch overwrite in 132 failed the recursor chain test.

### Verification

At `e8de3fb`, each of the four profiles passed 2,562 V5 and 2,229
default tests. Two more runs of 126 focused tests passed with hardware
intrinsics disabled and with AVX2 disabled. All 465 pinned Arena inputs
matched hashes, exits, verdicts and counts. There were 258 required
acceptances, 196 required rejections and 11 either cases (4 accepted,
7 rejected). Full Mathlib checked 812,809, assumed 4 and failed 0.
The archived `proj-of-subst-prop` case outside that set was rejected at
one and eight workers. Only XML comment placement changed after testing.

The [release comparison](submission-progress.md) uses a separate matched
run of the control on the same cores as Diesis 1.1.0 and the final build.
The samples establish a local instruction reduction. Full Mathlib hardware
counters were unavailable.

## Round 18 · V5 at a70dec9

Eight Neon entrants (137–144) and the parent tested changes against the
Round 17 checker. The [native log](experiment-log.csv) adds 137 complete
paired measurements. The [instruction log](round-18.csv) covers 28 builds
including the control, extracted components and combined build. Cachegrind
3.26.0 counted the second pass with one worker and tiering disabled.
The mean weights the three 4.36 samples equally. Negative changes mean
fewer guest instructions. Each entrant passed both V5 suites on 4.36.0
and 4.38.0-rc1 before screening concluded.

| Entry | Final design | Tests per profile | 4.36 mean | 4.38 25k |
| --- | --- | ---: | ---: | ---: |
| 137 | Fused cases and projections | 2,568 | Failed arithmetic | Excluded |
| 138 | Compiled telescopes and checked prefixes | 2,581 | −3.235% | −2.688% |
| 139 | Split interning tables | 2,575 | +0.707% | +0.240% |
| 140 | Fused weak head reduction | 2,569 | +0.196% | +1.725% |
| 141 | Compiled open terms | 2,574 | +1.216% | +2.353% |
| 142 | Declaration checks | 2,583 | Skipped checks | Excluded |
| 143 | Two tiers of closure caching | 2,569 | +2.156% | +1.482% |
| 144 | Bulk reader and domain tags | 2,593 | −1.462% | −2.123% |
| Combined | Guarded integration at `ebf3e8e` | 2,641 | **−9.054%** | **−6.827%** |

### What combined well

* **138** compiled the sequence of dependent function binders in a
  constant's type. Common domains can be compared directly with supplied
  arguments. Every argument still goes through inference, including
  arguments whose values are erased. Reusing a checked prefix requires
  the right session generation, visibility, universe parameters and
  materialized arguments for the caller's demand. The standalone build
  passed all 465 pinned replays.
* **144** stored UTF-8 names in slabs and decoded batches of export
  records. It also passed 465 replays alone. The combined patch uses
  138's binder representation where they overlap and disables speculative
  preallocation under resource budgets.
* **139** improved native timings with several tables. The final version
  matched `q139t11`, which cost instructions on every sample. The lighter
  `q139t6` reduced the mean by 0.270% and 4.38 by 0.165%. A sparse reset
  helped separately. The isolated three-argument path had mixed results,
  as did the larger `q139t7`. The parent also checked the lengths of
  universe substitution spans once and inspected each level once in
  `instlevel`. It beat the simpler `instshort` on all four samples.
* **142** omitted universe and recursor checks. Restoring those checks
  and dropping the direct comparison changes gave `guard142`. Isolating
  inductive and syntax changes in `ind142` gave mixed results. Combining
  the guarded version with 144 in `checkpair` saved 3.147% and 4.002%.
  Adding lightweight 139, sparse resets and level changes in `triple18`
  saved 3.523% and 4.188% and passed all replays.
* The parent compared a single pass over matching binders (`simplepi`)
  and the declaration portion alone (`justvc`). The final `prefix18`
  shares checked domains only under unrestricted visibility in the same
  session with matching environments and universe parameters. Limited
  checks retain the original traversal. Together with the built-in mask,
  138, the narrowed reader, 139 and level changes, `fuse18` saved 6.609%
  and 6.519%. Adding the repaired 137 produced `mix18`. Only this last
  build enters the [cumulative record](submission-progress.md).

### Why the original 137 failed

The arithmetic sample rejected 77 declarations, starting with argument
four of `Function.Embedding.min_injective`. Splitting the patch into
`case137`, `conv137` and `tree137` localized the error. Disabling projection
or chaining fixed it. Disabling recursive projections, the cases shortcut
or delta memo writes did not. Restricting chaining to full reduction also
failed. A nested reduction could evict the direct-mapped projection slot
before the caller read the number of consumed arguments. Saving that
number first fixed the arithmetic case. The new test
`Recursive_field_reduction_can_replace_the_projection_cache_entry`
failed on the original and passed after the repair.

The repaired `fix137` still failed one of 465 replays. It forced the
divergent major premise of `092_andMajorNoWhnf` even though a constant
minor could return immediately. The control took 370 steps. A bounded
reproduction exhausted 100,000 steps and the original stuck run was
stopped. The guarded reducer defers this case to ordinary reduction,
checks stack availability on nested trees and retains the existing
level tests. The guard and cases probes took 367 steps, the core probe
and combined build 366. Separate conversion, projection and nonrecursor
probes are recorded as `safeconv137`, `proj137` and `core137`. The
projection change alone cost 0.513% on 4.38.

### Other losses and incomplete runs

The last native screen for 140 saved 8.7% CPU time on arithmetic but
increased the instruction mean. The capture-only variant of 141 also
lost, and the smaller allocation footprint of 143 did not pay for the
extra lookups. These are separate metrics. The native log flags 27
trials as invalid for ranking, covering 137's unsafe slot reads, 140's
early variants before the stack, overlay and reduction-order guards,
and 142's missing checks. In the instruction log `s142` and `fix137`
are invalid. The original 137 lacks a valid four-sample score.

The following 26 records lacked a complete control and trial pair.
Three were standalone statistics from 139. The others include build
failures and diagnostic output that could not be validated.

| Entry | Unpaired records |
| --- | --- |
| 137 | diag1, diag4 |
| 138 | diag1, expval1 |
| 139 | diag1_stats, diag2_stats, diag3_stats, t2_env |
| 140 | t2_diag, t2_ruleshape, t3_whnf_fusion, t7_apply_rules, t7_apply_rules2, t8_cases_and_unify |
| 141 | diag1 |
| 142 | ind1b, polish6, prefix3 |
| 143 | combo2, combo6, combo7b, diag3, evalcache2, evalcache3 |
| 144 | contig2, run1 |

An initial parent extraction placed a method inside another method
(`app139`, CS0106). The corrected extraction ran as `app3reg139`.
New fixtures needed corrections to universe names in 137, API use and
type levels in 138, binder shifts in 140, and declaration kinds and
overloads in 144. Results above use the corrected suites.

### Verification at ebf3e8e

All four profiles (4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1) passed
2,641 V5 and 2,288 default tests each. Two focused runs passed 529
tests each with hardware intrinsics disabled and AVX2 disabled
respectively. The 465 pinned Arena inputs matched hashes, exit codes,
verdicts and counts, with 258 required accepts, 196 required rejects and
11 either cases (4 accepted and 7 rejected). Full Mathlib checked
812,809, assumed 4 and failed 0. The measured source and tested source
matched the committed files byte for byte. Full Mathlib retired
instructions remain unmeasured.

## Round 19 · V5 at e119232

Eight entries supplied 138 new [paired native screens](experiment-log.csv).
The [instruction ledger](round-19.csv) records four measurements per
build against fresh controls. As before, a negative change means fewer
instructions. Use the mean of the 4.36 percentages and keep 4.38
separate. Entry 147 led the eligible individual builds on both columns.
The 100k runs in [release progress](submission-progress.md) are additional
checks on the combined kernel.

| Entry | 4.36 mean | 4.38 25k | Decision |
| --- | ---: | ---: | --- |
| 145 | −2.295% | −1.919% | Compile recurring binder domains and return terms |
| 146 | Excluded | Excluded | Wrong verdict on Navier–Stokes–Euler |
| 147 | −4.888% | −2.020% | Compile recursive cases and combine projection and weak-head steps |
| 148 | −1.308% | −0.524% | Isolate interning and lazy tables from conflicting inference changes |
| 149 | −0.475% | −0.237% | Return a graph value already available after verification |
| 150 | −0.512% | −0.307% | Carry the expected type through consecutive proof binders |
| 151 | −0.394% | +0.782% | Recover two buffers for local environments and the variable-first check |
| 152 | −2.605% | −1.663% | Exclude unchecked reader accesses and changes to public binder metadata |

### Which ideas combined

The first eight combinations recovered work from previous rounds.
The complete `pooleight` combination saved 0.982% on the 4.36 mean,
1.583% on 4.38 at 25k and 1.340% at 100k. They include the following
changes.

- Validate a repeated universe list once per declaration scope, preserving
  the constant-specific arity check. Record whether a level is always
  positive when interning it. For `imax` only the right operand can
  establish this property. This avoids walking a shared graph again.
- Index reverse evaluations by expression while checking the full key,
  widen the link and prefix tables and clear only the occupied telescope
  buckets when sparse. Widening all syntax tables together regressed.
  Stamping the application table before widening it avoided repeated
  bulk clears. Cachegrind can overstate the hardware cost of such clears.
- Compare four to eight interned words with two overlapping 128-bit
  loads. Check every lane, including the tail. Factor the cases lookup
  out of the larger fallback and reuse the resolved function on a miss.

The recovered portion of 151 took the combined reduction to 2.018%
and 2.736%. With 145, `joint` saved 3.819% and 4.241%. The integration
also guards stack use, restores scope after speculative checks, clears
plan buffers and tracks the greatest referenced expression on rollback.
The guarded build with 149 saved 3.793% and 4.255%. Adding 147 took
that to 9.177% and 6.073%. A projection lookup copies the selected
record before nested reduction can evict it. Scratch expressions never
enter this cache. Adding the independent portion of 150 yielded
`cursor147` at 9.291% and 6.163%. Its 4.38 fuel rose by 73,781
despite the lower count. The 100k result was 5.748% below Round 18.

### What the failed checks taught us

The first integration of 146 mixed two index functions for the same
classification cache. A new collision check exposed it after both suites
had passed. Returning the actual slot fixed that error. The corrected
build then rejected a valid argument in `Rat.instEncodable` at declaration
30,042 of Navier–Stokes–Euler. The failure reproduced with the original
entry and after removing its binder changes. The binder portion alone
accepted that file but regressed on all four samples over `pair147`.
Exclude `s146`, `join146b` and `fixed146`, including the latter's
100k count. The native ledger excludes the identical production code in
146's t9 and final3, the t10 fuel-accounting failure and the failed
t5 indexer in 152.

The original 151 broke the default configuration. The integration
removed duplicate methods referring to V5 state. For 152, checked
packing was mixed and outlining the bounds check lost on every input.
Appending to the arena tail with public binder information intact cost
0.543% and 0.619% on the two 25k samples. The raw entry and the
`combined` screen are retained as measurements only.

Mutation checks on the parent variants caught a missing universe scope
check, an incorrect `imax` rule, a missing vector tail and stale syntax
and family entries. The first stale-entry mutation failed to compile
(CA1822). The repaired mutation failed both intended tests. An early
merge of 146 also failed to compile. None of the mutations are candidates.

The remaining 33 records lacked a complete native pair. Some were
diagnostic counters or build failures.

| Entry | Unpaired labels |
| --- | --- |
| 146 | diag2, diag7, diag8, t6_fused_lazy_and_spine, t6_fused_lazy_v2 |
| 147 | diag1, s1_cases, s1_cases2, s1_cases3, s3_brecon, s3_brecon2, s4_whnf_dispatch, s8_open_irred, s8_open_irred2 |
| 148 | t7_cap3_reuse |
| 149 | t3_pack_split |
| 150 | diag1, diag1_stats, diag2, diag2_stats, prof1, prof1_stats, prof2_stats, pureval1, pureval3, stack2 |
| 151 | diag1_stats, diag2_stats, diag3_stats, envflat1, nondep1 |
| 152 | t1_reader_arena, t2_contig_and_meta |

### Verification at 776585d

All four supported profiles passed 2,689 V5 and 2,328 default tests
each. Lean 4.36.0 and 4.38.0-rc1 also passed both full V5 suites
with hardware intrinsics disabled. All 465 pinned Arena inputs matched
hashes, exit codes, verdicts and counts. Full Mathlib checked 812,809,
assumed four and failed zero. The [Init experiment](arena-438/init-19.md)
measures the opt-in cold-process configuration separately.


### The late storage change

Entry 148 overlapped the accepted inference, case and evaluation paths
in 14 merge regions. Its storage operations could be measured separately.
The extracted version allocates open caches on first write, specializes
interning for two- and three-word keys, checks the tail before a shared
prefix, and extends application spines directly for one or two arguments.
Only known constant heads skip reading the head's openness. Every
candidate hit still compares the full key.

Against `cursor147`, the extracted `store148` used 0.034%, 0.009% and
0.131% fewer guest instructions on the three 4.36 samples and 0.224%
fewer on 4.38 at 25k. Fuel was unchanged on all four. The small
differences on individual samples are sensitive to code layout.

The 100k follow-up used 37,216,660,464 guest instructions, a
0.123% reduction relative to `cursor147`.
The combined code at `717f474` passed 2,697 V5 and 2,328 default
tests on all four profiles. Both full V5 suites with hardware intrinsics
disabled passed, as did both V5 suites with the latency switch available.
Managed and NativeAOT latency replays each matched 465 inputs.
The final Mathlib runs both checked 812,809 declarations, assumed
four and recorded zero failures or budget stops. The managed run
used 224,907,806 fuel and the latency run used 247,356,561. Neither
is a full-export instruction count.

## Unfold definitions on the application spine

The useful place to remove a temporary lambda and its environment was
the unfolding shared by argument checking and conversion. At this point
the checker has resolved the declaration, checked visibility and level
arity, and already holds the argument values in order. V5 evaluates
the definition body on that slice. The existing evaluator constructs
any result that must escape the call. The [design](design.md) describes
partial calls, extra arguments and fallback.

### What the alternatives cost

Each entry is the percentage change in warm guest instructions from
`148b8d4` on the same input. Negative values save instructions. Each
process checked its input twice with one worker and tiering disabled.
Cachegrind 3.26.0 measured the second pass. Both passes had to agree on
the verdict, counts and fuel. Different builds could spend different
fuel. The 4.36 columns share inputs with previous rounds.

| Trial | Change | 4.36 10k | 4.36 25k | Arithmetic | 4.38 25k |
| --- | --- | ---: | ---: | ---: | ---: |
| `reg` | Use registers for open applications, projections and function types in general lambda application | -0.292% | +0.050% | -0.277% | -1.153% |
| `regfast` | Keep the existing fast paths before reg | -0.277% | +0.075% | -0.249% | -1.115% |
| `nested` | Recurse into rigid children in compiled argument patterns | +0.002% | +0.001% | -0.001% | +0.017% |
| `genapp` | Convert arguments of a matching rigid family before constructing the general domain | +0.067% | +0.084% | +0.050% | +0.138% |
| `frame` | Match flat applications against an environment and reuse verified argument values | +0.001% | +0.010% | +0.001% | +0.013% |
| `tail` | Limit frame matching to remaining arguments | +0.016% | +0.018% | +0.002% | +0.021% |
| `ready` | Return a forced argument from a fresh verification | +0.031% | +0.014% | +0.030% | +0.004% |
| `fuse` | Reuse consumed argument slots in local dependent applications with a shared evaluation epoch | +0.013% | +0.018% | +0.019% | +0.008% |
| `once` | Use the argument directly when instantiating a function type with no captures | -0.016% | -0.012% | -0.011% | -0.004% |
| `direct` | Unfold closed definition bodies on the supplied spine | -0.429% | -0.069% | -0.469% | -1.321% |
| `fast` | Cache the universe substitution and split out variables and closed bodies | -0.468% | -0.108% | -0.511% | -1.398% |
| `joined` | Combine fast with fuse | -0.460% | -0.087% | -0.491% | -1.400% |
| `spine` | Use separate evaluation epochs for the local arguments in joined | -0.468% | -0.096% | -0.497% | -1.395% |
| `simple` | Use the cached substitution and let the evaluator handle variables and closed bodies | -0.489% | -0.124% | -0.533% | -1.415% |
| `delta` | Combine simple with once | -0.472% | -0.122% | -0.518% | -1.416% |

Keep `simple`. It saves instructions on all four samples and keeps the
ordinary closure cache for arbitrary lambdas. Search 38 showed how a
rare cache hit there can prevent exponential work. The direct argument
matchers cost enough extra checks to erase their savings. The small
gain from `once` in isolation disappeared on all three 4.36 samples
when combined with `simple`. On 4.38 that combination saved only
another 68,583 instructions out of 6.84 billion. The 4.36 25k run of
`simple` spent 147 more fuel while saving 7,105,073 instructions.

The initial diagnostic combined `fast` and `frame`. At 100k it reduced
value allocations from 9,697,978 to 9,588,735 and `BindCall` invocations
from 361,219 to 20,072. The flat matcher succeeded 10,937 times. Those
counts motivated checking how much the simpler version saved by itself.

### What disappeared on Mathlib

Two separate diagnostic builds counted entries to `AllocVal`, `MkLam`
and `BindCall`. A nesting counter around `ConvertArgument` identified
work inside argument checks, including recursive calls, counting each
value once. These are counts of kernel operations. The runtime can
store many values in one managed array.

| Lean 4.38.0-rc1, one worker | Previous | Direct | Reduction |
| --- | ---: | ---: | ---: |
| 100k new values | 9,697,978 | 9,588,885 | 1.12% |
| 100k new values inside argument conversion | 1,861,391 | 1,812,250 | 2.64% |
| Full library new values | 98,628,026 | 97,376,989 | 1.27% |
| Full library new values inside argument conversion | 21,768,190 | 21,245,516 | 2.40% |
| Full library lambda constructor calls | 13,906,289 | 13,577,949 | 2.36% |
| Full library calls to `BindCall` | 3,850,376 | 148,206 | 96.15% |

Of 4,550,476 direct calls on the full export, 2,046,592 occurred
during argument conversion. Removing nearly all calls to one frame
builder removes only a small share of all construction. The remaining
97.4 million values include both final results and intermediates.

The uninstrumented build used **1.44% fewer guest instructions** on
the [100k input](submission-progress.md#direct-unfolding-at-37981d8).
The host lacks access to hardware counters. There is no new full-file
retired instruction count or Arena result.

### Full-file timing

Each process checked the pinned Mathlib export on eight workers on
CPUs 0–7 with the normal tiering settings. A is `148b8d4` and B is
`37981d8`. Elapsed and CPU time include startup and reading. The second
sequence reverses the order of the first. Other work ran on this host.

| Run | Elapsed seconds | CPU seconds | Peak RSS GiB |
| --- | ---: | ---: | ---: |
| A1 | 50.28 | 208.94 | 5.41 |
| B1 | 43.83 | 201.54 | 7.17 |
| B2 | 47.15 | 213.05 | 5.34 |
| A2 | 45.59 | 196.19 | 5.34 |
| B3 | 42.48 | 183.32 | 6.45 |
| A3 | 41.56 | 187.21 | 5.48 |
| A4 | 42.81 | 189.93 | 5.43 |
| B4 | 39.28 | 177.94 | 6.39 |

Mean elapsed time fell from 45.06 to 43.19 seconds (4.16%) and CPU
time from 195.57 to 193.96 seconds (0.82%). The ranges overlap, so
the timings alone cannot establish a repeatable full-file speedup.
Mean peak RSS rose from 5.41 to 6.34 GiB (17.06%). Three B runs
exceeded 6 GiB. Both builds reported 11.4–11.5 GB of total managed
allocations. The cause of the higher peaks remains open.

### Regression checks

The six new cases run under both kernels. They cover partial and
surplus arguments, universe substitution, the 1, 32 and 33 binder
cases and a dependent family whose indices are swapped. Reversing
the consumed arguments in a separate V5 build failed three of the
six. Dropping the universe substitution failed the level test.

All four Lean profiles passed 2,709 V5 tests and 2,340 default tests
each. The 4.36.0 and 4.38.0-rc1 V5 suites also passed with hardware
intrinsics disabled. All 465 pinned Arena inputs matched the expected
hashes, exit codes, verdicts and counts. Every full run checked 812,809
declarations, assumed four and recorded zero failures or budget declines.

## Where the 97 million values come from

The full Lean 4.38.0-rc1 Mathlib export produced 97,376,989 interned
values at `38486fd`. Each new node counts once, including scratch
stores. Reusing an existing id adds nothing. These are cumulative
constructions across the run, so the total says neither how many nodes
were live at once nor how many were disposable.

### Which values disappeared

The V5 CLI at `f516add` keeps 917,504 values per worker between
declarations, up from 524,288. With one worker this reduced the
number of runs of declarations from 228 to 150. Fewer resets saved
3,088,827 constructions (3.17%). Applications and constants account
for 83% of the reduction.

| Kind | Previous | Candidate | Saved |
| --- | ---: | ---: | ---: |
| `NeuApp` | 68,817,505 | 67,153,120 | 1,664,385 |
| `NeuConst` | 8,571,977 | 7,666,753 | 905,224 |
| `Lam` | 7,813,559 | 7,695,424 | 118,135 |
| `Forall` | 3,353,016 | 3,266,863 | 86,153 |
| `NeuProj` | 3,299,834 | 3,170,532 | 129,302 |
| `NeuLocal` | 2,722,837 | 2,626,969 | 95,868 |
| `ForallConst` | 1,858,350 | 1,810,335 | 48,015 |
| `ForallLam` | 619,531 | 612,430 | 7,101 |
| `Sort` | 257,115 | 227,074 | 30,041 |
| `LitRef` | 32,253 | 30,830 | 1,423 |
| `LitNatSmall` | 31,012 | 27,832 | 3,180 |
| **Total** | **97,376,989** | **94,288,162** | **3,088,827** |

### Where the applications originate

The census attributes each application to the innermost active method
among the 19 instrumented methods. These groups are disjoint. The first
four account for 87% of all applications in the control.

| Method | Previous | Candidate | Saved |
| --- | ---: | ---: | ---: |
| `EvalNeutral` | 34,097,821 | 33,231,749 | 866,072 |
| `InferAppSpecialized` | 11,678,840 | 11,373,826 | 305,014 |
| `ExecTelePlanCore` | 7,749,898 | 7,705,714 | 44,184 |
| `EvalRev` | 6,291,327 | 6,035,130 | 256,197 |
| `EvalTelescopeReturn` | 2,611,998 | 2,526,641 | 85,357 |
| `ApplyMany` | 1,607,898 | 1,570,816 | 37,082 |
| `UnfoldVisible` | 1,251,826 | 1,240,620 | 11,206 |
| `EvalApp` | 1,021,136 | 1,000,511 | 20,625 |
| `ConvertBinderMiss` | 887,427 | 875,963 | 11,464 |
| Other scopes | 1,619,334 | 1,592,150 | 27,184 |

The largest remaining group is evaluation of constant-headed applications
in `EvalNeutral`. The compiled telescope interpreter changed little.
Both are better targets for a representation change than additional
one-sided comparisons during unfolding.

### What consumes the applications

The diagnostic recorded two events for each of the original 68,817,505
application nodes. A node could appear in the argument slice of a new
application, reach `IsDefEq`, do both, or do neither. The first event
occurred for 41,586,122 nodes and the second for 28,681,490. Of those,
20,138,138 did both. That leaves 18,688,031 with neither event.
They can still serve as results, enter a closure, be looked up by id,
or participate in reduction. The two counters cannot establish liveness.

### Trials against the same build

Warm guest instructions changed as follows. Each measurement used
Cachegrind 3.26.0 on the second check with one worker and tiering
disabled. Negative numbers indicate savings. All first and second
passes agreed on counts, fuel and verdict within each build. Fuel
could differ across builds.

| Trial | Change | 4.36 10k | 4.36 25k | Arithmetic | 4.38 25k |
| --- | --- | ---: | ---: | ---: | ---: |
| `peer` | Match the other side against a definition body before unfolding | +0.051% | +0.095% | +0.058% | +0.102% |
| `rigid` | Extend compiled family argument conversion to constructors and axioms | -0.007% | -0.002% | -0.003% | -0.007% |
| `pair` | Compare targets of matching projection wrappers | +0.005% | +0.023% | -0.006% | +0.049% |
| `mask` | Compare only arguments in the exact support of the same definition body | +0.066% | +0.069% | +0.038% | +0.130% |
| `field` | Select from a definition or cached constructor even without extra arguments | +0.032% | +0.026% | -0.102% | +0.178% |
| `warm` | Use only the already reduced constructor for the new projection path | +0.014% | +0.008% | +0.192% | +0.059% |
| `keep6` | Retain 786,432 values | -0.007% | -0.003% | -0.004% | +0.051% |
| `keep7` | Retain 917,504 values | +0.002% | +0.002% | +0.006% | -0.261% |
| `keep8` | Retain 1,048,576 values | +0.002% | +0.001% | +0.005% | -0.269% |
| `picked` | Combine 917,504 with field selection and keep direct constructor memo writes | +0.089% | +0.095% | +0.132% | -0.0005% |

The `rigid` trial left fuel unchanged and its tiny differences are
comparable to the variation on the 4.36 retention controls. The
projection trials show why the count of any one kind can mislead.
On full Mathlib, the projection part of `picked` alone eliminated
629,165 projections but added 412,088 applications and 82,662 constants.
Total construction fell by only 128,977 values (0.13%). Fuel fell by
1,995,284 while the combination lost on all three 4.36 samples.

### Reproduction

The [trace tool](kernel-tracing.md) checks the sum of the kind counts
against a separate counter in `AllocVal`. It attributes each value to
the innermost of 19 instrumented methods. Run the following on the
4.38.0-rc1 export without checker overrides.

```sh
python3 scripts/trace-kernel.py "$mathlib" --revision 38486fd --save before.json
python3 scripts/trace-kernel.py "$mathlib" --revision f516add --baseline before.json --save after.json
```

The first script prototype missed a conditional method signature and
stopped before compiling. A diagnostic name table field failed CA2211
and became a property. The revised census agreed on every kind with the
original diagnostic for both session sizes. The control also matched all
four application use counts. Use uninstrumented builds for speed claims.

### How much repeated work can retention remove?

With the usual visibility, order, rollback and failure checks in place,
a diagnostic session budget of 134,217,728 values still gave 63 runs
of declarations. That budget exceeds the original count of all constructions.
The diagnostic produced 85,773,689 nodes including 62,391,680 applications.
Its end-of-run working set was 6,282 MB against 3,914 MB for the control.
This experiment saved 11.92% of value constructions. It gives no reason
to expect a 50% instruction reduction from this policy alone.

| Retention per worker | Full-file values | Full-file fuel | 4.38 100k guest instructions | Saved at 100k |
| --- | ---: | ---: | ---: | ---: |
| 524,288 | 97,376,989 | 216,221,099 | 36,688,044,396 | — |
| 786,432 | Unmeasured | Unmeasured | 36,550,065,694 | 0.376% |
| 917,504 | 94,288,162 | 213,523,658 | 36,536,829,927 | 0.412% |
| 1,048,576 | 93,555,420 | 212,912,464 | 36,516,513,315 | 0.468% |
| 134,217,728 | 85,773,689 | 206,651,217 | Unmeasured | — |

These rows use one worker. On eight workers the first native screen
ran the control, 917,504, 1,048,576, 786,432 and the control again.
Peak RSS in GiB was 5.45, 5.80, 6.33, 5.91 and 6.44. Elapsed time was
41.83, 40.98, 48.42, 67.03 and 74.13 seconds. Other work on the host
makes these times inconclusive. Keep 917,504. It leaves headroom before
a declaration crosses the 1,048,576-node array size and forces another
doubling. The larger setting saved only another 0.055 percentage points
at 100k. Explicit term budgets and all session validity checks are unchanged.


The `picked` combination used 36,595,605,890 guest instructions at
100k, 58,775,963 more than retention alone, despite spending 218,691
less fuel. This is another reason to check changes without tracing.

### Full-file timing and checks

A is `38486fd` and B is `f516add`. Eight workers ran on CPUs 0–7 using
normal tiering. The two sequences reverse the starting order. The host
was shared.

| Run | Elapsed seconds | CPU seconds | Peak RSS GiB |
| --- | ---: | ---: | ---: |
| A1 | 50.66 | 234.28 | 6.36 |
| B1 | 47.16 | 216.01 | 5.76 |
| B2 | 46.77 | 205.93 | 5.68 |
| A2 | 44.62 | 205.83 | 6.39 |
| B3 | 45.50 | 208.91 | 5.70 |
| A3 | 44.13 | 198.39 | 5.41 |
| A4 | 40.91 | 179.53 | 6.49 |
| B4 | 41.79 | 192.45 | 7.49 |

Mean elapsed time went from 45.08 to 45.31 seconds and mean CPU time
from 204.51 to 205.83 seconds. Both averaged 6.16 GiB peak RSS, with
one B run reaching 7.49 GiB. These measurements establish no full-file
timing gain. No retired instruction measurement or Arena submission was made.

All four profiles each passed 2,709 V5 tests and 2,340 default tests.
The 4.36.0 and 4.38.0-rc1 V5 suites passed again with hardware intrinsics
disabled. All 465 Arena replays matched hashes, counts, verdicts and exits.
Full Mathlib checked 812,809 declarations, assumed four and declined none.

### Which comparisons reach conversion?

On `38486fd` the head and arity probe counted 21,021,421 distinct-id
comparison requests with identical application heads and arities.
12,644,997 differed in one argument and 8,038,441 differed only in the
last. These totals include cache hits. On the retained version the
[trace](kernel-tracing.md) splits out calls past the cache.

| Full Mathlib at `f516add` | Requests with an application on the left | Entered conversion | Same head and arity | One different argument | Only the last differed |
| --- | ---: | ---: | ---: | ---: | ---: |
| All heads | 31,882,600 | 20,360,824 | 14,821,924 | 8,439,447 | 4,877,357 |
| Eq, arity 3 | 1,808,190 | 1,665,252 | 1,386,099 | 692,113 | 295,546 |
| DFunLike.coe, arity 6 | 1,009,930 | 929,626 | 746,012 | 447,453 | 28,119 |
| Subtype, arity 2 | 1,744,380 | 564,668 | 522,998 | 502,890 | 502,577 |

Subtype outranks DFunLike.coe by requests but falls behind after cache
hits. A general path that compares just one different argument would
address 41.45% of the expanded left-application pairs. This is a count
of opportunities. The ordinary comparison already skips identical ids
and a shortcut would have to preserve proof masks, reduction order and
fallback when argument comparison fails.

The tracer also found 233,063,835 traversals under `EvalNeutral` to
`EvalRev` and 177,708,938 under `EvalNeutral` to `Eval`. Those groups
created only 8,585,501 and 2,251,678 values respectively. Many trips
through the evaluator produce no new node. A useful next experiment
would measure the cost of retrieving existing arguments directly.

### Trials on one frozen binary

Each trial checked the 25k prefix against the same control of 1,905,934
values and 3,964,323 fuel. A digest check preceded every run.

| Runtime change | Extra values | Extra fuel |
| --- | ---: | ---: |
| Return to the original retention setting | 59,674 | 52,113 |
| Use closures for direct unfolding | 23,765 | 747 |
| Disable early argument checks | 493,127 | 925,124 |
| Limit early argument checks to 256 steps | 59,289 | 145,511 |
| Allow 4,096 or 16,384 early steps | 0 | 0 |
| Disable the proof argument mask | 248,997 | 347,245 |
| Set run terms to 7,864,320, 12,582,912 or 16,777,216 | 0 | 0 |

The retention switch reproduced the original 25k totals without a
build. The trials took 6.65–7.11 seconds each after a 23.63 second
initial build and control run. The zero deltas describe this input
only. They do not justify lowering the early comparison allowance.

## Reverse evaluation and bundled trials, 20 December 2026

### Reuse across calls at `7ea2653`

On the 4.38 100k sample, neutral evaluation read 8,123,439 bound
variables through the ordinary evaluator and 5,879,950 through the
reverse evaluator. Moving the read up one frame showed why we need
both total and caller-specific counts. On 25k, 184,411 traversals
disappeared from the two selected edges and reappeared elsewhere.
Guest instructions **increased** by 0.361%.

The table records each warm, one-worker Cachegrind screen against
`10aa621` on the 4.38 25k prefix (6,821,870,759 instructions). Negative
changes save instructions. All measurements used Valgrind 3.26.0 with
tiering off. Each run required two accepted checks with matching counts.

| Change | Instruction change |
| --- | ---: |
| Probe the register environment directly | +0.361% |
| Inline the call-local probe and move closed evaluation out of line | −0.251% |
| Gather reverse bindings early | +0.052% |
| Specialize a unary captured value | +0.241% |
| Compare three live registers across calls | +0.038% |
| Three registers with 8,192 slots | +0.082% |
| 8,192 slots alone | +0.033% |
| Move cross-call lookup to the compound path | +0.167% |
| 8,192 slots with an epoch floor | −0.100% |
| Also compare three registers | −0.067% |
| Three registers and floor with 65,536 slots | −0.097% |
| Four registers and floor with 8,192 slots | +0.018% |
| Inline and isolate closed evaluation with three registers | −0.209% |
| Also use 8,192 slots and floor | −0.304% |
| Inline and isolate with 8,192 slots, floor and two registers | −0.330% |
| Inline without isolating closed evaluation | −0.048% |
| Combine the epoch increment paths, incomplete wrap handling | −0.340% |
| Guard against callers returning after wrap, retained | −0.309% |

Three-register reuse removed 65,671 traversals against 41,780 for
the retained combination. The larger key cost more than it saved.
The first combined epoch implementation failed a test that resumes
an old caller after wrap and recycles the same ids in the next store.
The corrected version passes both the wrap and ordinary reset cases.

On full Mathlib, the two targeted traversal counts fell from 233,063,835
to 232,010,029 and from 177,708,938 to 176,356,258. Across all paths,
traversals fell from 962,093,534 to 958,403,486, fuel from 213,523,658 to
213,515,002 and new values from 94,288,162 to 94,288,125. This saves
repeated evaluation with little change in the number of distinct values.

The [five prefix and arithmetic measurements](submission-progress.md)
all improved. The eight-worker native sequences ABBA and BAAB on CPUs
0–7 averaged 46.96 → 46.86 seconds elapsed, 210.06 → 209.92 CPU seconds
and 5.89 → 6.24 GiB peak RSS. The shared host makes the timing difference
inconclusive. The four profiles each passed 2,711 V5 and 2,340 default
tests. V5 also passed without hardware intrinsics on 4.36 and 4.38.
All 465 Arena replays matched hashes, counts, verdicts and exit codes.

### Parallel screens against the retained build

The [batch tool](kernel-tracing.md#test-bundles-and-locate-regressions)
ran four frozen settings in 31.35 and 28.06 seconds serially versus
8.03 and 11.41 seconds with four workers. The ratio of the means is
3.06×. Pinning to busy CPUs 12–15 gave 168.94 and 126.83 versus 57.80
and 25.80 seconds. The counts agreed across all eight batches. Reusing
seven successful source traces took 1.63 seconds against 64.48 seconds
to build and run them. A mixed batch reused two and ran one new patch.
A malformed patch failed in isolation. The first diagnostic for open
prefixes failed to compile and was corrected before counting.

* The combined runtime settings used 8,388,608 run terms, 4,096 early
  steps, proof masks and direct unfolding. All four omissions and the
  full combination were flat on 25k. Reducing run terms to 4,194,304
  separately added 59,674 values. Disabling direct unfolding removed
  469,323 traversals but added 984,322 calls and 23,765 values.
* Reverse tables of 2,048, 4,096, 16,384, 32,768 and 65,536 slots
  changed traversals by +19,974, +8,449, −6,234, −11,211 and −15,216.
  The two largest saved 0.049% and 0.053% of 25k instructions.
  Splitting the ordinary closed path cost 0.007%. Population count
  saved 0.004% with the single-register branch and 0.015% without it.
* Widening checked expressions, conversions, all shared tables or
  closed prefixes alone removed 690, 3,609, 4,303 or 654 traversals.
  The measurements below test related combinations.
* Of 3,244,239 arguments in the open-prefix diagnostic, 274,478
  repeated with identical environments. Ignoring environments counted
  666,272, an invalid reuse rule. With one or three trailing arguments,
  exact-environment reuse saved 123,689 or 223,152 traversals. Comparing
  the bindings actually referenced saved 215,849 or 379,167. These
  experimental prefixes lacked generation-wrap validation and remain
  outside the kernel.

### Why the best traversal count lost

Bundle A combines the three-argument open-prefix cache, wider syntax
tables (call links, closed prefixes and checked universe lists), doubled
shared tables, 32,768 reverse slots and the branchless two-register
test. The 4.38 control at `7ea2653` took 6,800,770,458 instructions.

| Trial | Traversal change | Warm instructions |
| --- | ---: | ---: |
| A | −392,574 | 6,915,378,736 |
| Omit open prefixes | −13,386 | 6,769,866,544 |
| Omit syntax tables | −392,427 | 6,922,014,033 |
| Omit shared tables | −390,357 | 6,939,703,713 |
| Omit reverse table growth | −381,258 | 6,923,021,547 |
| Omit branchless test | −392,574 | 6,916,388,666 |

Bundle B uses one trailing argument, 65,536 reverse slots, population
count with the single-register branch, and eight times as many conversion
slots. An independent batch measured 6,801,391,827 for its 25k control.

| Trial | Traversal change | Warm instructions |
| --- | ---: | ---: |
| B | −236,488 | 6,824,324,417 |
| Omit open prefixes | −19,004 | 6,729,069,243 |
| Omit reverse table growth | −221,172 | 6,824,441,601 |
| Omit population count | −236,488 | 6,824,590,477 |
| Omit conversion table growth | −231,421 | 6,887,118,458 |

That batch repeated A at 6,915,317,705 and A without open prefixes at
6,770,405,295. On 1k, A, A without open prefixes and B without open
prefixes cost 2.82%, 1.49% and 1.47% more respectively. The small input
is sensitive to setup. A separate 1k smoke test combining doubled shared
tables and 32,768 reverse slots also cost 1.47% more.

### Where instructions moved

Each row uses a separate warm Callgrind pass on the same 25k binaries.
The control used 6,779,590,313 guest instructions. The reporter excluded
inclusive call arcs and checked every exclusive sum against both totals.
Costs of inlined methods appear in the caller. Stripped libraries retain
their object-relative offsets.

| Trial | Saved across cheaper methods | Added across costlier methods | Net |
| --- | ---: | ---: | ---: |
| A | 128,999,382 | 244,611,223 | +115,611,841 |
| A without open prefixes | 33,377,666 | 3,135,227 | −30,242,439 |
| B without open prefixes | 72,922,036 | 1,902,022 | −71,020,014 |

A saved 19,320,018 instructions in `VerifyClosure` and 11,362,021
in `MatchBinderApp`. It added 89,093,107 in `InferAppSpecialized`,
74,278,030 in `ResumeRun`, 35,561,728 in `StoreRun` and 30,447,726
at unmapped addresses. Removing open prefixes saved 144,912,410
instructions in the second Cachegrind batch relative to A.

B without open prefixes saved 55,466,873 instructions in CoreCLR,
8,759,310 in Diesis and 6,833,059 in libc. Its largest runtime saving
was 18,251,439 at `libcoreclr.so+0x49a1b0` on this machine. Increases
included 484,195 in `EvalNeutralSpine` and 214,689 in `EvalRevMiss`.
The control had 69,617,784 unmapped instructions against 68,951,606 in
this trial. The host runtime and sample choice matter for this result.

### Larger samples and the accepted combination

The table gives **changes** in warm guest instructions against `7ea2653`.
Each row is measured as a unit. The two inputs on 4.38 are overlapping
prefixes. No percentages are added.

| V5 change | 4.36 10k | 4.36 25k | Arithmetic | 4.38 25k | 4.38 100k |
| --- | ---: | ---: | ---: | ---: | ---: |
| A without open prefixes | — | — | — | −0.454% | +0.219% |
| Doubled shared tables and 32,768 reverse slots | −0.674% | +0.406% | −0.580% | −0.340% | −0.353% |
| Wider syntax, doubled shared tables, 65,536 reverse slots and population count | −0.669% | +0.300% | −0.626% | −0.461% | −0.407% |
| Eightfold conversion table, 65,536 reverse slots and population count | −0.456% | +0.443% | −0.375% | −1.065% | +0.276% |
| Combined, `50c7f6a` | −0.881% | −0.391% | −0.756% | −0.498% | −0.221% |

Keep the last row. It improves all five samples. It keeps the single
register branch, doubles the shared tables and uses 1,048,576 conversion
slots in the main store. The conversion table alone costs an extra
14 MiB per unshifted store. Scratch sizes, key checks, epoch tests
and visibility rules stay the same. Fuel changed by −499, −5,568,
−480, −12,227 and −77,540 in column order.

The original wider-table trial failed three eviction cases per V5
profile. The old test ids stopped colliding after growth. The revised
ids agree in the additional bucket bit as well. Two more tests force
positive and negative conversions to compete in the same slot in main
and scratch stores. All four profiles on the retained build passed
2,713 V5 and 2,340 default cases each. Both software fallback runs
passed, as did all 465 Arena replays.

Eight workers checked full Mathlib in two ABC-CBA sequences on CPUs
0–7. In the first, control, doubled tables with 32,768 reverse slots,
and the wider syntax combination averaged 61.54, 67.83 and 62.10
seconds elapsed. In the second, control, conversion combination and
retained combination averaged 70.95, 84.88 and 61.28 seconds. CPU
means in the second sequence were 266.07, 284.21 and 257.98 seconds,
with mean peak RSS of 5.90, 5.84 and 5.98 GiB. All runs checked
812,809 declarations with four assumed and no failures or declines.
Concurrent jobs and the spread between repeats preclude a native
speed claim.

The [published snapshot](https://github.com/leanprover/lean-kernel-arena/commit/de6d958a1924e94481f427882831dd4b60ba3512)
at 15:17 UTC lists 509,053,013,031 instructions for Diesis at
`77386c2` and 249,792,264,360 for lean-jl. None of the prefix counts
establish a new Arena score. No submission was made.

### Savings and regressions in the retained combination

The [profiler](kernel-tracing.md#count-instructions-and-explain-both-directions)
reused the measured 4.38 25k binaries. The separate Callgrind run
fell from 6,778,986,369 to 6,746,532,500 guest instructions. Cheaper
methods saved 38,036,178 and costlier ones added 5,582,309, leaving
**32,453,869 fewer**. Diesis accounted for 27,628,000 of the net saving.

| Diesis method | Before | After | Change |
| --- | ---: | ---: | ---: |
| `EvalConstSlow` | 47,577,512 | 43,070,444 | −4,507,068 |
| `InternSimple2` | 52,927,359 | 49,033,393 | −3,893,966 |
| `InstantiateCheckedParams` | 28,491,172 | 26,608,974 | −1,882,198 |
| `EvalNeutralSpine` | 56,431,427 | 56,907,858 | +476,431 |
| `EvalRevMiss` | 186,807,266 | 187,015,911 | +208,645 |
| `UniverseArity` | 8,591,261 | 8,743,296 | +152,035 |

Outside Diesis, libc's `memset` saved 4,503,008. The largest increase
was 1,540,922 at `libcoreclr.so+0x19ecb0`, even though CoreCLR as a
whole saved 37,974. Unmapped instructions rose by 706,387. Attribution
stops at the symbols available on this host.

An offline comparison of A against A without open prefixes isolated
the cost of restoring that member. It saved 97,245,354 but added
243,099,634, a net increase of 145,854,280. `InferAppSpecialized`,
`ResumeRun` and `StoreRun` together added 199,067,211. The traversal
reduction concealed the cost of checking and storing prefixes.

## Mining and replaying past experiments, 20 December 2026

The [offline search](kernel-tracing.md#find-useful-parts-of-past-experiments)
at `8f6d939` reconstructed seven V5 trials measured against `7ea2653` on
the 4.38 25k export. It took 2.11 seconds on this host without running
a compiler or checker. Inside a bundle that cost 0.337% more than its
control, adding the conversion change saved 62,794,041 guest instructions
compared with the same bundle without it. The search combined five edits
from two cheaper bundles, skipping two conflicts.

A fresh Cachegrind pass took 6,801,348,184 instructions for `7ea2653`,
6,766,891,117 for the retained `50c7f6a` source and 6,684,957,910 for
the proposal. Against the retained source, the proposal removed 271
traversals and 1,142 fuel. In V5, combining the cache shifts effectively
doubled the main conversion table to 2,097,152 slots.

A separate warm Callgrind run on these binaries saved 83,234,327
instructions and added 1,608,671. Of the 81,625,656 net saving,
76,642,480 came from CoreCLR and 4,475,731 from libc. Diesis itself
saved 437,342 net. `IsDefEqBody` saved 62,953, while
`EvalNeutralSpine8` and `InternFrame` added 23,906 and 16,165.

### Isolated V5 conversion table change

Starting at `50c7f6a`, change only the main V5 conversion exponent
from 20 to 21. Each row is a warm second check with one worker,
Valgrind 3.26.0, tiering off, matching declaration counts and two
accepted verdicts. The release column uses the Diesis 1.1.0 tools.

| Input | Release | Retained | Larger table | Change vs retained | Fuel change |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 10k | 2,351,512,371 | 1,662,689,687 | 1,661,593,165 | −0.066% | −43 |
| 4.36 25k | 8,224,110,626 | 5,695,889,062 | 5,748,113,579 | +0.917% | −275 |
| 4.36 arithmetic | 2,494,146,241 | 1,677,579,193 | 1,676,402,775 | −0.070% | −29 |
| 4.38 25k | 9,204,421,800 | 6,766,848,653 | 6,684,884,525 | −1.211% | −1,142 |
| 4.38 100k | 48,557,201,527 | 36,352,636,432 | 36,339,791,881 | −0.035% | −6,021 |

Keep the current table. The larger one adds 16 MiB per main store,
regresses on 4.36 25k and shows little benefit on 4.38 100k. The
retained build used 25.13% fewer instructions than 1.1.0 on this
100k repeat. No full-file speed or Arena score follows from this test.

### No-build repeat

An earlier two-patch trial doubled the shared tables and used 32,768
reverse slots. On 1k it increased guest instructions by 1.469%.
On a new 2k sample, the same saved runners decreased them by 2.389%
and 2.364%. Mining both samples withheld the mixed proposal.

The archived runner had a managed digest only. A private copy of its
manifest recorded the native probe digest, checked against the freshly
built probes. The first wrapper let the shell replace itself under
Valgrind and produced no count. The corrected wrapper passed the real
.NET host directly to Valgrind and allowed only the saved meter.
Preparing the 2k sample took 4.97 seconds and the first successful
paired replay took 80.19 seconds on a busy host. No compiler ran.

### Round 20 · fresh comparisons and failed candidates

The V5 builds use the source at `50c7f6a` and the first 25,000
declarations of Lean 4.38.0-rc1 Mathlib. Each run counts the warm
second check on one worker with tiering off under Cachegrind 3.26.0.
The source hashes identify the applied build inputs from the trace tool.
Each batch built and measured its own control.

| First comparison | Source | Guest instructions | Fuel change |
| --- | --- | ---: | ---: |
| Control | `017b8a6d2a91` | 6,771,543,360 | 0 |
| 153 compiled plans, reader and tables | `3a8c7ffbe4d8` | 6,495,864,400 | −2,254 |
| 155 batch 6, first variant | `ebe070398111` | 6,254,226,930 | −9,556 |
| 155 with lazy CLI declaration names from 156 | `ddebab63b931` | 6,212,642,962 | −9,556 |

All accepted this input. The CLI change saved 41,583,968 instructions
relative to the same variant without it. Nine of the ten files from 153
conflicted with 155. Both variants that went through the test suite
failed two tests each. Exclude these results from cumulative gains.

* The larger open-expression filter in 153 made the test keys stop
  colliding. Restore the original filter size and unconditional reset.
* In the combined variant, `SameWords` compared three words for an
  empty key, reading outside its slice. Restore the checked comparison.
  Preallocating a larger environment also stopped the growth test from
  exercising enough doublings. Restore the original environment capacity
  independently of the value table.
* The combined repair also restores the original level-instantiation
  step charges and evaluates the test hook's name at invocation time.
  Neither change altered the sample's fuel or traversal totals.

| Fresh comparison after repairs | Source | Guest instructions | Reduction |
| --- | --- | ---: | ---: |
| Control | `017b8a6d2a91` | 6,766,869,705 | — |
| 153 repaired | `d63c0c1a5f93` | 6,511,711,051 | 3.77% |
| 155 plus 156 CLI repaired | `3e77eefdc3b4` | 6,205,622,028 | 8.29% |

Both repairs passed all 2,713 tests on V5 with Lean 4.38.0-rc1,
then passed all 2,713 again with hardware intrinsics disabled. The test
files matched commit `27fcbff`. The second candidate saved 561,247,677
guest instructions. Its many new unchecked memory accesses still need
review and larger samples before acceptance.

The independent final variant from 156 used 6,344,855,922 against its
own fresh control of 6,766,865,760, a 6.24% reduction with unchanged
fuel. This includes the CLI change. The 157 reader and inference patch
saved 104,765,171 against 6,767,492,197, or 1.55%. Both its files
conflicted with the earlier combination. These are separate experiments.
No change to the 1.1.0 comparison or Arena rank follows from this batch.

### Round 20 · scratch storage and the export reader

On the same Lean 4.38.0-rc1 Mathlib 25k sample, the last 155 submission
screened at 6,183,661,027 instructions against a reused 6,766,826,479
control. It inherited the empty-key read, environment capacity and level
accounting issues above. Its scratch cursors could also stay advanced
when a speculative check caught an exception. Exclude that result.

For the fresh runs below, all variants include the lazy declaration
names from 156. The first four use the repairs above on the 155 core.
Each group has its own fresh control. The measurement is again one warm
pass with tiering off. The source hashes refer to the uninstrumented
inputs. The last column gives the change in fuel.

| Trial | Source | Control | Guest instructions | Saved | Fuel |
| --- | --- | ---: | ---: | ---: | ---: |
| Batch 7 core | `e82cadedc25e` | 6,767,478,880 | 6,177,294,348 | 8.721% | −9,556 |
| Batch 8 with checked slices and cursor restoration in finally | `d80325ef7523` | 6,766,823,773 | 6,168,436,900 | 8.843% | −9,556 |
| Batch 8 with stack storage | `7a083cd474ab` | 6,766,823,773 | 6,175,305,166 | 8.741% | −9,556 |
| Batch 7 with reader from 160 | `7d546758c0b5` | 6,772,943,241 | 6,274,017,653 | 7.366% | −9,556 |
| Reader from 160, successor cache from 155 and lazy names | `d0b3d76ac270` | 6,772,943,241 | 6,620,541,036 | 2.250% | 0 |

The buffer comparison isolates a difference of 6,868,266 instructions
in favor of reuse, about 0.10% of the control. The first attempt to
generate both variants left an extra closing brace. Both failed to
compile and supplied no counts. The corrected versions and batch 7
each passed 2,713 tests on V5, then passed again with hardware
intrinsics disabled.

The alternative reader groups runs of application lines to keep fewer
values live in the inner loop. It retained bounds checks on the input.
Both reader combinations passed 2,720 tests in each mode, including
seven new comparisons with the general reader across index carries,
noncanonical layouts and forward references. The smaller combination
saved 152,402,205 instructions with unchanged traced work. The larger
one still uses unchecked accesses inside the kernel. Its result and
the original batch 7 result came from different runs.

The miner matched all eight measurement directories from 155 and six
from 160 to their trace batches using `--discover`. In particular,
measurement 6 from 155 belongs to trace 10. Trace 6 was an earlier
variant. Each fresh result above was verified against the raw counts,
both verdicts, runner and probe hashes and the reconstructed test and
checker inputs. These are candidates for further review. They do not
change the accepted comparison against Diesis 1.1.0.

### Round 20 · where the reader savings came from

Entrant 160 isolated two changes on the same 4.38.0-rc1 25k sample.
Both checks accepted for each variant and fuel stayed constant. The
source patches for the first and third trials below matched the final
handoff byte for byte.

| Trial | Warm guest instructions | Saved against 6,770,996,409 |
| --- | ---: | ---: |
| Application-line reader loop | 6,669,109,400 | 1.505% |
| SkipLocalsInit on seven checker methods | 6,726,275,638 | 0.660% |
| Both | 6,631,463,591 | 2.061% |

The first loop returned to the general scanner at every tens carry and
cost 0.005% extra. Handling tens carries inside the loop saved 1.156%.
Specializing for the first block with a separate overflow helper saved
only 0.790%. Inlining that helper saved 1.407% in the same batch and
1.505% on the fresh comparison above. The profile of the tens-carry
variant put the old loop at 573.7 million instructions and the two
replacement loops together at 486.4 million. Count both loops when
judging a split. Five garbage collector settings changed total
instructions by less than 0.06% each.

The incremental saving from skipping local initialization on top of
the reader was 37,645,809 instructions. That experiment enabled
`AllowUnsafeBlocks` in the trusted checker. The two reader combinations
above kept that setting off and included the seven new boundary cases.
The reader variants replace the same code, so their savings overlap.

### Round 20 · combining reader, evaluator and inference changes

The first combination to clear 10% paired the kernel and reader from
154 with the CLI change from 156. The CLI defers formatting declaration
names until diagnostics, tracing or test hooks need them. Formatting
was wasted on ordinary successful declarations. The kernel compiles
more reverse evaluations, caches environment comparisons and moves cold
paths out of recursive methods. The reader processes consecutive
application and binder lines, including support overflow, in tight loops.

The next two tables show warm guest instructions on the 4.38.0-rc1 25k
Mathlib prefix under Cachegrind 3.26.0, one worker, tiering off. Each
batch ran its own control. The control input and source match the
earlier round 20 batches. Every measured pass accepted the same 24,379
declarations with three assumptions and no failures or budget declines.

| Batch | Change | Control | Trial | Saved |
| --- | --- | ---: | ---: | ---: |
| 154 final | Kernel and reader alone | 6,770,204,123 | 6,132,240,246 | 9.423% |
| Mix | Add lazy names | 6,767,996,347 | 6,087,658,209 | 10.052% |
| Mix | Also change name storage, level successor cache, environment and expression access | 6,767,996,347 | 6,104,651,789 | 9.801% |
| Mix | Also preallocate graph and value tables | 6,767,996,347 | 6,117,909,589 | 9.605% |
| Mix | Also substitute the 155 reader | 6,767,996,347 | 6,173,960,929 | 8.777% |
| Mix | 155 repaired buffers with the 154 reader instead | 6,767,996,347 | 6,111,281,604 | 9.703% |
| Repeat | Same lazy names binaries, fresh counts | 6,767,536,428 | 6,087,480,122 | 10.049% |

The repeated counts saved 680,338,138 and 680,056,306 instructions.
The name storage, cache and access changes cost 16,993,580 more than
lazy names alone. The graph preallocation cost another 13,257,800.
Adding every change was counterproductive.

The next batches tried parts of the 155 value interner and weak-head
reducer. Fusion starts with the graph variant above. Narrow restores
the original checked-expression and constant evaluation table sizes.
Lean also removes the extra cache, arena and graph changes from Mix.

| Batch | Change | Control | Trial | Saved |
| --- | --- | ---: | ---: | ---: |
| Fusion | Graph and interner | 6,767,682,898 | 6,110,047,942 | 9.717% |
| Fusion | Also split weak-head reduction | 6,767,682,898 | 6,106,483,701 | 9.770% |
| Fusion | Also use cached arities and the 155 reader | 6,767,682,898 | 6,161,844,284 | 8.952% |
| Narrow | Cache and arena changes | 6,767,522,707 | 6,124,413,138 | 9.503% |
| Narrow | Also preallocate graph and values | 6,767,522,707 | 6,132,273,956 | 9.387% |
| Narrow | Also change the interner | 6,767,522,707 | 6,120,775,246 | 9.557% |
| Narrow | Also split weak-head reduction | 6,767,522,707 | 6,124,200,265 | 9.506% |
| Lean | Lazy names and original two table sizes | 6,767,595,918 | 6,104,172,895 | 9.803% |
| Lean | Also change the interner | 6,767,595,918 | 6,094,848,306 | 9.941% |
| Lean | Also split weak-head reduction | 6,767,595,918 | 6,089,934,029 | 10.013% |
| Lean | Split application lookups only on top of lazy names | 6,767,595,918 | 6,119,597,803 | 9.575% |

Widening two tables broke three collision tests in the original Mix
and Fusion suites. The previous key pairs no longer collided. The
Narrow and Lean builds restored those two sizes. The first three Lean builds each passed 2,725
tests both normally and with hardware intrinsics disabled. The wider builds
keep the old key pairs on scratch stores and add pairs that collide on
all 18 low bits in session stores. All hit, miss, eviction and reset
assertions remain in effect.

### Round 20 · two finalists on five inputs

The pair combines 154 and lazy names from 156. The triple adds only
the selected interner and weak-head changes from 155. Both use the
wider tables. The fresh 4.38 25k batch ran both against the same control.
The triple saved a further 7,623,838 instructions, or 0.113 percentage
points of the control. Both saved 84,648 fuel.

At 100k we replayed each 25k binary with its own control and verified
the runner, probe and source hashes. Both saved 537,987 fuel and both
checked 98,117 declarations with three assumptions. The 4.36 samples
use the retained round controls. The last column compares each candidate
directly to the corresponding Diesis 1.1.0 count.

| Input | Build | 1.1.0 | Control | Trial | Saved vs control | Saved vs 1.1.0 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 4.38 25k | Pair | 9,204,421,800 | 6,771,861,504 | 6,092,345,183 | 10.034% | 33.811% |
| 4.38 25k | Triple | 9,204,421,800 | 6,771,861,504 | 6,084,721,345 | 10.147% | 33.893% |
| 4.38 100k | Pair | 48,557,201,527 | 36,463,836,314 | 33,544,357,080 | 8.007% | 30.918% |
| 4.38 100k | Triple | 48,557,201,527 | 36,471,545,600 | 33,443,194,767 | 8.303% | 31.126% |
| 4.36 10k | Pair | 2,351,512,371 | 1,662,689,687 | 1,562,999,620 | 5.996% | 33.532% |
| 4.36 10k | Triple | 2,351,512,371 | 1,662,689,687 | 1,559,538,166 | 6.204% | 33.679% |
| 4.36 25k | Pair | 8,224,110,626 | 5,695,889,062 | 5,198,582,308 | 8.731% | 36.789% |
| 4.36 25k | Triple | 8,224,110,626 | 5,695,889,062 | 5,190,249,283 | 8.877% | 36.890% |
| 4.36 arithmetic | Pair | 2,494,146,241 | 1,677,579,193 | 1,576,640,094 | 6.017% | 36.786% |
| 4.36 arithmetic | Triple | 2,494,146,241 | 1,677,579,193 | 1,576,749,741 | 6.010% | 36.782% |

Only the 4.38 25k sample cleared 10%. On the 4.36 arithmetic sample
the triple cost 109,647 more instructions than the pair. That difference
is small enough to warrant a repeat before choosing by this sample.

Both patches apply to `31a45c6`. The pair has trace source id
`201d0aa09f93` and patch SHA-256 prefix `7c08c597e8f8`. The triple
has source id `6f99305a716d` and patch prefix `904307a3f85e`.
Both passed 2,728 V5 tests on 4.38.0-rc1 in each mode and matched all
465 local Arena cases by verdict, exit status and report digest.
Full Mathlib checked 812,809 declarations, assumed four axioms and
reported zero failures or budget declines for both.

On the triple's 100k binaries the fast and general readers agreed on
13,409,849 node records and support masks and 630,014 nonanonymous
names. A separate check compared the capture cache to the original
binding arrays over 40,000 pairs of environments with 64 bindings
each. Seed 6020 gave 2,430,893 equal and 1,569,107 unequal queries.
Both directions matched for every query in both hardware modes.

Keep these results provisional. The new unchecked array accesses in
the reader and checker still need a bounds review. The full file was
a correctness check. We measured no full-file instruction count or
Arena score. The accepted release comparison remains unchanged.

### Round 21 · measuring additions against the previous winner

All eight entrants start from the provisional Round 20 triple. To test
the new `--base-patch` option, remove either or both of the changes from
155. Every variant below includes the reader and kernel changes from
154 and lazy names from 156. These are warm guest instruction counts
for Lean 4.38.0-rc1 on the 25k Mathlib prefix, one worker, tiering off
under Cachegrind 3.26.0.

| Components retained from 155 | Source | Screen | Fresh replay |
| --- | --- | ---: | ---: |
| Interner and weak-head reduction | `6f99305a716d` | 6,084,721,345 | 6,077,001,027 |
| Neither | `201d0aa09f93` | 6,092,345,183 | 6,087,897,950 |
| Weak-head reduction alone | `2e98cad3d276` | 6,085,579,149 | 6,087,019,226 |
| Interner alone | `824872ffa4e9` | 6,078,875,355 | 6,079,124,047 |

The screen reused the first two rows from Round 20. The fresh replay
remeasured every binary without recompiling. Runner, probe, source and
binary hashes matched across runs. All four candidates accepted both
passes and used 3,867,080 fuel apiece. The pre-round control used
6,771,861,504 instructions in the screen and 6,769,072,511 on replay.

Removing weak-head changes from the triple appeared to save 5,845,990
instructions, then cost 2,123,020 on replay. The interner saved work
in both comparisons with and without the weak-head changes. Keep the
triple as the common starting point. The weak-head result is too small
and inconsistent to credit as a separate gain. No change to the
accepted comparison against Diesis 1.1.0.

### Round 21 · offline recovery of file changes

The archive search found all 17 requested sources in five Round 20
batches (Mix, Lean, the finalists, Narrow and Fusion). Applying the
patches, retrieving the traces and verifying the saved counts took
5.76 seconds with four workers. A separate run with only Git on the
executable search path recovered two hits and reported the deliberate
miss in each step. The Python interpreter was invoked by absolute path.

Searching six original batches separately found 12 pairs where only
one file changed. These included the 56,051,340 instruction difference
between the two readers in Mix and 41,583,968 for lazy names in the
first comparison. The five pooled batches yielded 27 pairs for
screening. That includes comparisons across different runs.

Across the two measurements of the interner and reducer above, the
miner extracted eight directional patches and flagged the two opposite
directions for the same weak-head change. Reapplying all 47 extracted
patches to their respective starting trees reproduced every target
source hash. The sets overlap. These are archived results and add no
new kernel savings.

### Round 21 · searching older losses against the joined build

The timing ledger has 2,398 rows. Exclude the 136 invalid-checker and
34 calibration records. Of the remaining 2,228, 17 have no matching
per-label diff and 30 have empty patches. Deduplicating the others by
file digest left 1,944 patches. Three lacked source edits. A name filter
set aside 814 likely diagnostics. Of the remaining 1,127, 67 passed a
source-only Git application check against the joined candidate. The
other 1,060 need at least some adaptation. A clean application can
still select an inactive branch. For example, the old projection
shortcut from 27 would change the non-V5 path. The current V5 path
already tries to extract the field before building the projection.

The separate round 15–19 tables have 572 instruction measurements,
including 48 marked invalid. The recent batch archive supplied another
65 unambiguous trace and measurement pairs in five groups. The new
inventory took 11.8 seconds to reproduce the original manual pairing,
leaving three ambiguous and four unmatched or unusable measurements.
Mining verified the raw results and isolated 60 one-file comparisons.
These counts overlap earlier reports. They do not count independent
new trials. The miner's suggestions included the existing joined build,
a module-wide change to local initialization requiring unsafe compilation,
a change to definition lookup from 159 and two GC settings. The GC
changes had each moved the original 25k count by less than 0.06%.

The following screens compare additions to the same saved joined build
(`6f99305a716d`, 6,084,721,345 instructions). Each trial checked 24,379
declarations with three assumptions on the Lean 4.38.0-rc1 Mathlib 25k
prefix. We used Cachegrind 3.26.0, one worker, tiering off and a warm
second pass. Positive savings indicate fewer guest instructions.

| Addition | Source | Instructions | Saved | Fuel change |
| --- | --- | ---: | ---: | ---: |
| 141 empty environment with a stack check | `72a816ace91f` | 6,076,072,436 | +8,648,909 | -106 |
| 141 dense environment adaptation | `0ff5537c5f6b` | 6,296,662,297 | -211,940,952 | +8,427 |
| Both single binder changes | `68a40e12a93a` | 6,297,794,951 | -213,073,606 | +8,279 |
| Support masks and 159 | `cc4d04bc8a29` | 6,075,623,085 | +9,098,260 | +0 |
| Support masks and recent closure | `028e634d72f3` | 6,075,200,649 | +9,520,696 | -88 |
| 148 and 151 refresh the recent closure on an exact hit | `b5a208c71dd1` | 6,077,500,271 | +7,221,074 | -88 |
| Both 153 changes | `3258e40591a3` | 6,076,396,179 | +8,325,166 | +0 |
| 153 pack support masks with AVX2 | `df7975429f9a` | 6,072,791,904 | +11,929,441 | +0 |
| 153 inline universe list access | `ba82b1468cba` | 6,081,376,639 | +3,344,706 | +0 |
| 141 multiple arguments and 159 | `9d3c5461f74b` | 6,085,584,925 | -863,580 | +25 |
| 159 reuse visible definition | `cfceedf2ceb9` | 6,074,684,397 | +10,036,948 | +0 |
| 141 reverse evaluation of multiple arguments | `b60c02158e34` | 6,075,117,513 | +9,603,832 | +25 |

Inlining universe list access helped in isolation but cost 3,604,275
instructions on top of vector packing. Likewise the pair of reverse
evaluation and definition reuse cost 863,580 over the saved starting
point despite both screening well individually. The multiple argument
path spent 25 extra fuel. Dense single binder evaluation cut 385,308
calls but added 150,982 traversals and 211,940,952 instructions. Keep
the dense version out. A first attempt to extract the packing change
also took unrelated reader and conversion hunks. Two applications
failed before compilation. The corrected trial uses just the two
relevant hunks from the arena file.

#### Rechecking support packing

Instead of testing the 32 elements of every nonempty group one at a
time, use the four existing AVX2 loads to construct its bitmap. Visit
the set bits in order, copying and clearing the corresponding entries.
The indexed reads and writes keep their bounds checks. The scalar path
is unchanged. This adapts the checked version in 153, separate from
its filter changes. Entry 156 also used a bitmap with unchecked loads.

With no compilation or reused counts, the same runners measured
6,076,323,438 for the joined build and 6,072,835,401 for packing,
a reduction of 3,488,037 (0.0574%). Both used 3,867,080 fuel.
The latter is 34.023% below the retained Diesis 1.1.0 count of
9,204,421,800 for this input.

A separate Callgrind comparison on those binaries located the entire
net saving in Diesis code in `ExprArena.PackSupportBlock`. It fell
from 21,315,612 to 19,170,025, or 2,145,587 fewer instructions.
Including the runtime, savings of 3,110,826 and regressions of 44,382
left a net reduction of 3,066,444. The biggest regression was 24,425
instructions in CoreCLR. The whole-process difference varies more
than the cost of the specific code change.

The packing variant passed 2,729 V5 tests on 4.38.0-rc1 and all 43
fast reader tests with intrinsics off. The additional test checks
each lane, alternating dense and empty words, and reuse of a cleared
block. Its combined source and test patch has SHA-256 prefix
`31a3242e6ef6`. The measured binary used the joined baseline.

The second fresh replay used the same runner hashes for all shared
sources and changed the ranking. The joined build took 6,074,991,719
instructions. Reusing the visible definition cost 82,199 extra, support
packing cost 6,759,054 extra and the pair cost 4,316,298 extra. The
packing result was 33.926% below 1.1.0. Cachegrind grouped 6,761,689
of the extra instructions under an unknown symbol, so this replay
cannot attribute the increase to any specific method. The miner
flagged both reversals. Updating the recent closure on an exact hit,
an edit common to older trials from 148 and 151, also screened worse
on top of packing than packing alone.

Keep the tested bitmap change available for combination with other
reader work. We have evidence of a cheaper method and mixed results
on the entire prefix. None of these 12 trials changes the accepted
comparison to 1.1.0. We did not measure new full Mathlib or Arena
results in this search.

### Round 21 discovery campaigns on the provisional round 20 kernel

The [discovery tools](kernel-tracing.md#search-combinations-in-one-command)
at 31db6b8 screened two groups of three source changes on Lean
4.38.0-rc1. The [trial ledger](round-21-discovery.csv) includes all
14 subsets, matched replays and the comparison with the retained
Diesis 1.1.0 binaries. Positive percentages mean fewer warm second-pass
Cachegrind guest instructions, one worker, tiering off. A screen has
a cached count on at least one side. The source field is the first
12 digits of the source fingerprint. The checkout kernel remains
unchanged. These prototypes still need soundness and integration review.

The first campaign used snapshots of three entrant experiments.
These snapshots are independent of the eventual competition entries.

* **165** kept direct calls separate from the session for declarations
  and avoided preparing an empty constructor list.
* **168** remembered the exact environment of an open closure and
  preserved compiled code below an arena rollback.
* **161** encoded small overflow captures inline and used them in
  demand lookup and reverse evaluation.

Together they removed 197,903,917 instructions in the 25k screen.
Adding their individual savings would overstate this by 48,509,521.
The first two fresh pairs saved 3.017% and 3.008%. A separate confirmation
scheduled six fresh pairs with a one percentage point threshold. All
six exceeded it. Median savings were 3.106%, range 3.075–3.183%, median
absolute deviation 0.026 percentage points. The two-sided sign test
gives 0.03125 under independent signs. The pairs ran concurrently on
one host and share binaries. They test repeatability on this input.
The same candidate saved 3.776% at 100k. Entrant 165 alone saved
0.996% there. No cached count or duplicate search contributed a vote.

The diagnostic probe found 1,423,207 repeated keys among 4,115,384
Eval calls on the joined round 20 kernel. Of these repeats, 839,098
were bound variables. Only 480 of 506,668 ordered conversion bodies
repeated. All 36,392 repeated MkApp1 and MkApp2 keys returned the same
ID. Among 2,881,019 argument slots, 576,903 were erased. A value was
available in 224,104 of those slots. Only 6,571 of those had any
allocation during their processing, including nested work. None of
these counts justifies skipping argument verification.

The second campaign started at the three-change result. The profiler
identified 155,365,411 stack accesses and stores in InferAppSpecialized
on the earlier joined build. Assuming 70% coverage, half the stack
operations removed and a single extra instruction per entry modeled
0.885% overall. That optimistic scenario motivated a smaller edit.

* **register** uses the same register reference for the expression and
  the completed value, hoists the demand flag and drops a redundant
  assignment. An erased slot already implies zero demand.
* **frame** uses entrant 161's fast parent frame lookup and promotes
  an alternate environment on a hit.
* **packing** retries the earlier AVX2 support packing change.

Register and frame together saved 0.612% on the screen and 0.713%
on a fresh pair at 25k, with unchanged fuel. A separate Callgrind
profile showed 35,606,658 fewer instructions in total. The two slow
environment lookup methods fell by 37,872,089 and InferAppSpecialized
by 15,165,185. In the latter, stack accesses fell by 7,247,274 and
stack stores by 4,673,400, while register moves rose by 2,552,391 and
branches by 1,735,711. EvalNeutralSpine8 rose by 5,440,855. These are
exclusive deltas, with inlined work charged to its enclosing method.

Packing raised the count in two contexts and lowered it in two.
On top of register and frame it saved only 509,731 in the 25k
Cachegrind screen. Callgrind again showed exactly 2,145,587 fewer
instructions in PackSupportBlock while the process rose by 4,510,288.
That explains why the small local gain alone is weak evidence.

The three-, five- and six-change test builds each passed 2,735 V5
tests, including the session regressions supplied by entrant 165.
Both passes of each recorded run agreed on the verdict, declaration
counts and kernel report. The local instruction proxy excludes startup
and cannot determine the Arena rank or the full Mathlib result.

Offline validation reproduced the seven first-campaign rankings.
A partial search retained one result and reported four cache misses
and one patch conflict. The history importer found 2,061 distinct
changes across the old CPU ledger and one mined plan. Seventeen
screen records lacked a patch. An overflow query found 336 overlaps,
only five of which applied cleanly. The event importer reproduced
12,810,706 excess checked application inferences on 345,400 matched
late theorems in the historical Diesis db33bf6 and Leck comparison.
This is a historical work count. It says nothing about the relative
speed of the current kernels.

A separate 500-declaration smoke test reused one runner for all three
runtime combinations. Control, proof arguments off, a 1,048,576 term
budget and the combined settings counted 57,445,597, 57,372,323,
57,342,561 and 58,431,951 instructions respectively. The proof setting
added 16 fuel. The sample is for exercising the tool only.

On the second 100k replay the three-change reference took
32,174,129,980 instructions. The five-change candidate took
32,000,923,747, saving another 0.538% at identical fuel. Including
packing took 31,990,800,125. Its 0.032% lead over five is a single
observation. The five-change candidate is the better supported choice
for further review. Its 100k count is 34.096% below the retained Diesis
1.1.0 count of 48,557,201,527, and 4.308% below the first batch's
round 20 count. The latter comparison spans two batches. The original
three-change count moved 0.015% between the two batches. The 25k
fresh pair put five at 36.438% below 1.1.0. No percentage in the
ledger comes from adding the effects of separate changes.

## Round 21 compiler repair and application evaluation

The [trial ledger](round-21-recovery.csv) records the two comparisons
from the same instruction total. Positive savings mean fewer warm
guest instructions than Diesis 1.1.0 on that exact prefix. To estimate
the full score, multiply the candidate-to-release ratio by the
[release's Arena result](https://arena.lean-lang.org/checker/diesis/)
of 509,053,013,031. The further percentage to cut is the difference
between that estimate and 249,792,264,360, divided by the estimate
and floored at zero. That target would tie lean-jl on the December 20
snapshot. The arithmetic assumes the prefix ratio carries through
startup and parallel checking. Actual Arena placement remains unknown.

### The invalid plan

Entrant 164's original compiled return plans accepted the first
25,000 declarations but rejected HasMFDerivWithinAt.comp at 32,546.
The 100k check reported 65 failures. An 18-run comparison ending at
that declaration isolated the plan compiler. The expression
`slots[i] = CompileChild()` selects the destination array before
the recursive call. When the child grows the buffer, the parent
writes to the abandoned array. Saving the return value in a local
and then indexing the current array fixes both compilation paths.

A regression uses four calls to an axiom whose result nests fourteen
eight-argument applications. The faulty compiler rejected the correct
depth and accepted a result of depth one. The depth-thirteen negative
control was rejected as expected. The original and mixed prototypes
each failed two of six tests. The repaired entry and both repaired
combinations passed all six. This defect was in an experimental
patch. The 25k results of affected builds are excluded from scoring.

The old percentage in the entrant report measured the entire stack
of changes against the tool control. It included the entire round 20
starting build. The resize-only trial isolates the repair and still
has the entrant's altered stack probes. The guarded trials restore
the original recursive compiler and universe-level checks. We also
kept those checks in the combined build.

### What transferred

* The first mix split compilation, verification and data access.
  Two trials failed to build without the LoadedNodes accessor.
  The repair batch supplied the dependency. The original plan bug
  still invalidated all variants containing that compiler.
* The graph search tried all seven combinations of a syntax memo,
  an exact lookup during prefix matching and an exact lookup during
  application evaluation. Only the last was useful by itself. It
  reuses a graph node for the same expression and environment with
  an empty effective substitution. The existing demand path still
  handles misses. The other two changes weakened the combination.
* The optimized search tested the repaired plan alone, specialized
  inference alone, their combination with verification and reader
  changes, and that combination without specialization. Splitting
  checked inference on empty substitution and materialization lets
  the JIT remove branches in the common case. The plus batch added
  the graph lookup to both versions. Large and plus100 replayed
  those binaries on the longer sample with fresh reference runs.
* The augment search reused the combined build and tried all seven
  subsets of entrant 163's binder matching and interning changes and
  a version of its AVX2 support packing with checked output writes.
  Its 25k results are exploratory.

The combined source with specialization and graph reuse passed all
2,751 V5 tests on Lean 4.38.0-rc1 both normally and with hardware
intrinsics disabled. The 465 hash-verified local Arena inputs matched
every recorded exit, including 258 required accepts, 196 required
rejects and 11 cases allowing either verdict. Legacy inputs used
the 4.36.0 build. The full Mathlib run checked 812,809 declarations,
assumed four and had zero failures or budget declines. The variant
without graph reuse returned the same full-file verdict and counts.
These checks establish agreement on those inputs. They do not
measure full-file hardware instructions or establish soundness.

### Open prefixes

Entrant 167 found that looking up an already checked open prefix
can force the remaining arguments through a slower path. The late
batch tried removing that lookup, combining the removal with a
direct check of the recorded spine head, and retaining the lookup
after filling the inline argument buffer. All three still check the
arguments. The 25k trial with removal and the direct head check took
5,565,487,116 instructions, saving 39.53% against the release and
leaving 18.85% to cut for hypothetical first. It used 3,795,893 fuel
against 3,773,704 on the same combined source before the change.

This version matched all 465 Arena exits again, including full Mathlib.
All 2,761 tests passed normally and with hardware intrinsics disabled.
The ten extra cases checked open prefixes under both kernels at arities
2, 31, 32, 33 and 65, with invalid arguments at the start, middle and
end. The principal risk is increased work on very long chains where
every prefix is checked separately. A 100k replay also measures the
variant that resumes lookups at the inline buffer boundary.

The ledger identifies source fingerprints, not individual builds.
Repeated measurements share the same fingerprint. A reused reference
is marked separately. Invalid and build-failed trials have no score.
Stack-review rows omit the projection pending restoration of the
original probes. Resize-only rows are diagnostic, retained to isolate
the compiler fix. The guarded rows include the restored probes. Both
guarded variants and the submitted trial binaries from entrants 162, 163,
166, 167 and 168 passed the native 100k check. Only rows with a
measured instruction total on that sample can support a 100k estimate.

### Matched 100k results

| Candidate | Warm guest instructions | Saved vs 1.1.0 | Projected Mathlib | Further cut to first |
| --- | ---: | ---: | ---: | ---: |
| Diesis 1.1.0 | 48,557,201,527 | 0.00% | 509.05B published | 50.93% |
| Five earlier changes | 31,999,692,804 | 34.10% | 335.47B | 25.54% |
| Repaired combination with specialization and graph reuse | 31,034,708,850 | 36.09% | 325.35B | 23.22% |
| Resume lookup at the inline limit and check the head | 30,587,312,498 | 37.01% | 320.66B | 22.10% |
| Skip open prefix lookup and check the head | 30,499,489,741 | 37.19% | 319.74B | 21.88% |

The last three rows are from one fresh replay. The last two used
20,183,541 fuel each, against 20,060,782 for their reference. The
five-change row is from plus100, where the specialized combination
with graph reuse took 31,027,794,336 instructions, saving 36.10%
against the release and leaving 23.21% to cut. Totals are verified
against both Cachegrind outputs. These are research candidates
pending review. No new Arena score or package was published.

## Round 21 final replay

The [finalist ledger](round-21-finalists.csv) records all eight entries,
the joined round 20 build, the original measurement control and the
independent combination. Each entrant's original 25k batch supplied
a saved runner. Two trials required corrections before the replay.
Entrant 163 used the original level and recursive compiler probes again.
Entrant 164 used those probes and the array growth fix described above.
Their corrected builds appear in the table for comparison. The original
164 submission failed the correctness requirement.

All eleven binaries ran in a fresh batch on the same 100k input with
one worker per runner. Selection rechecked the source IDs, DLLs, native
probes, raw counts and verdicts. Each score uses its own input's matched
Diesis 1.1.0 count. The primary comparison for close results is the
longer sample. Each of the eight entries passed its full V5 suite with
the workspace growth and open prefix regressions added. All eight
accepted full Mathlib with 812,809 checked, four assumed, zero failed
and zero budget declines. The full checks measured verdicts only.

The last entry independently removed open prefix probes, encoded
overflow captures inline and sped up environment lookup. Those ideas
were already in the combined build. The [seven additional trials](round-21-recovery.csv)
under lastparts measured its binder matching, constructor extraction
and vectorized support packing with checked output writes. Together,
the three changes took 5,556,591,991 instructions at 25k, 39.63%
below the release with 18.72% left to cut. The previous combination
took 5,565,487,116, 39.53% below release with 18.85% left. Only the
previous combination had full validation. The small difference
needs a fresh longer comparison before integration.

The lowest 100k counts among the entries were 162 and 167 in their
respective groups. They advance. Entry 161 led 162 at 25k but 162
used 31,696,936 fewer instructions at 100k. This is a close result
from a single longer comparison. The [round history](round-progress.md)
compares both reference scores for each round and examines how much
the tools helped.

### Round 22 opening experiments

All entrants start at the validated round 21 combination. A separate
100k replay measured the last two candidates from the
[recovery screen](round-21-recovery.csv) against that same source.
Each checked the sample twice with 20,183,541 fuel per pass. These
are single warm Cachegrind measurements. The
[projections](kernel-tracing.md) assume the ratio transfers to Mathlib.

| 100k build | Guest instructions | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: |
| Round 21 replay | 30,496,164,688 | 37.195% | 21.869% |
| Vector support packing | 30,444,194,903 | 37.302% | 21.735% |
| Packing, binder matching and constructor extraction | 30,441,935,828 | 37.307% | 21.730% |

Packing alone removed 51,969,785 instructions. Both other changes
together removed a further 2,259,075 in this replay. The margin is too
small to attribute to those changes from a single run. All three
builds project to second on the December 20 board and sixth after
adding absent December checkers. The packing variant passed all
2,761 tests with default settings and again with hardware intrinsics
disabled. It remains a candidate for combination. The competition
control is unchanged.

Four independent 25k trials preserved all traced calls, traversals,
values created and fuel totals. Sharing the slow path of open and
closed application evaluation added a call on every miss. Asking the
JIT to inline the application evaluator made things worse. Shifting
wide support masks by whole words with a carry across binder boundaries
saved 506,714 instructions in one screen against a reused control.
That difference needs confirmation before use.

| 25k build | Guest instructions | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: |
| Round 21 | 5,565,487,116 | 39.535% | 18.846% |
| Shared application evaluation | 5,591,688,774 | 39.250% | 19.226% |
| Shared with aggressive inlining | 5,745,385,462 | 37.580% | 21.387% |
| Aggressive inlining alone | 5,750,706,411 | 37.522% | 21.460% |
| Wide support shift | 5,564,980,402 | 39.540% | 18.839% |

### Round 22 recovery from earlier experiments

A fresh paired 100k replay cut 94,862,046 instructions from round 21
(30,496,419,847 to 30,401,557,801, or 0.3111%). Both used 20,183,541
fuel. This changes the projection from 37.20% below Diesis 1.1.0 and
21.87% left for first to **37.39% below 1.1.0 and 21.63% left**. At
318.72 billion projected instructions the estimated position stays
second in the December 20 field and sixth with the absent December
checkers included. This is a single warm Cachegrind pair. The full
Mathlib test below measured correctness only.

The [trial ledger](round-22-recovery.csv) separates reused and fresh
measurements. The history search covered 2,064 distinct patches from
the old CPU ledger and two instruction archives. Seventeen CPU rows
lacked files. Of the patches, 127 applied directly to the combined
source, one applied in reverse and 1,936 conflicted. An applicable
patch can still change an inactive kernel or contain diagnostic code.
We also read the individual round 21 reports for ideas omitted from
the earlier combination.

Three changes to the application compiler worked together.

* Adapt the plan caches in 166 and 167 to the partial rollback code
  from 168. A cache entry records the exact permanent expression id
  and a plan or compilation refusal. Pruning forgets discarded roots
  and includes live entries in the highest id retained. A complete
  reset clears all 16,384 slots. Storage costs 128 KiB per checker.
* Split variable operands out of the larger compiler method. Retain
  the stack probe and nesting check at entry, including on a variable.
  The two writes after recursive descent still use the current arrays.
* Combine the universe subset check from 166 with revalidation from
  168. For the same linked head in the same session, a superset of the
  previously checked universe names suffices. Other scopes recheck
  every written level. Visibility, readable state and the maximum
  order read still apply.

The first test run exposed two stale test preconditions. The combined
compiler waits for four uses. The old fixtures only supplied two or
three distinct calls. Adding distinct arguments reached compilation
without relaxing assertions. The three changes with the test accessors
passed 2,791 tests on 4.38.0-rc1. A stale plan mutation failed the
rollback test. Omitting level revalidation allowed an undeclared
universe and failed an existing lambda test. The measured modern runner
and a legacy build of the same changes matched all 465 local Arena
outcomes, including 812,809 checked, four assumed, zero failures and
zero budget declines on Mathlib.

Other screens illustrate how work counters can overstate a gain.
The revision of 122 matched a second child only through a compiled
application with variable arguments. It saved 32,122 traversals but
only 642,787 instructions against a reused baseline (0.012%). A closed
child memo hit from 35 and reverse evaluation from 141 both saved
fuel but lost instructions. A narrower retry of 147 used an existing
weak head equal to the other side, avoiding any new eager reduction.
It cost 3,243,398 instructions. None of these four entered the trio.

A fresh 25k replay measured the trio with and without the earlier
vector packing change. Together they saved 27,213,118 instructions
(0.489% of round 21), or 39.83% below the release with 18.45% left
to cut. That is 858,231 fewer instructions saved than adding the two
separate savings. The combined screen is pending longer validation.
The 100k projection above includes only the trio.

### Round 22 tool check

The [direct screen](kernel-tracing.md#screen-first-and-trace-the-interesting-cases)
rebuilt the trio plus packing once on the frozen 25k input. Both native
preflight passes and both Cachegrind passes accepted with 3,795,893 fuel.
The new runner counted 5,537,921,127 instructions with a reused reference
of 5,565,487,116. This screen was 39.83% below 1.1.0 with 18.44% left
to hypothetical first. The source matched the earlier paired replay
(`183fe8cfdaea`). The rebuilt runner digest differed, so the screen
does not count as another replay of the same binary.

A separate cache-only search recovered both singles and the pair from
the original fresh archive. Mining reproduced the 858,231 overlap.
Including two 100k transfer archives took 19 seconds locally without
a build or checker execution. The tool matched the trio from slot 002
to 005 and packing from 003 to 004. On 100k they separately saved
37.39% and 37.30% against 1.1.0 with 21.63% and 21.74% left to first.
Neither archive contained a paired result for the combination.

### Round 22 file diagnosis and patch recovery

[File diagnosis](kernel-tracing.md#find-a-regression-in-one-multi-file-diff)
took the two-file combined diff as one input. A cache-only search
against the earlier fresh 25k archive reproduced both omission costs.
Including ExprArena saved 7,667,115 instructions with the compiler edits
present. Including ValueChecker.Program saved 18,687,772 with packing
present. The exported whole patch reproduced source `183fe8cfdaea`
(39.83% below 1.1.0, 18.45% left to first). The frozen control, patched
reference and winning runner all passed both native checks.

A negative case used round 20 slot 159, batch m2. The old summary
lacked probe hashes, so reuse failed. For this offline test only, a
private copy recorded the retained probes after every one matched the
known round 22 probe and the managed runner hashes verified. Omitting
ValueChecker.DefEq from the five-file patch reproduced the archived
improvement of 1,601,862 instructions. The best measured subset matched
source `ace326e9b811` (27.50% below 1.1.0, 32.32% left to first).
The other four omissions were missing. The tool reported those effects
as unknown and exited with partial results. This checks the tool against
past evidence. Neither case adds a new kernel saving.

[Patch recovery](kernel-tracing.md#recover-a-stale-patch-from-another-checkout)
checked 17 distinct patches from search 37 and two current controls
against the round 21 combined source. Three applied directly and 15
conflicted. The original projhop1 patch failed ordinary application.
The recovered patch applied and its Git tree matched the three-way
merge. Its code is conditional on DIESIS_V3 and has no new speed claim.

### Round 22 recovery of identity substitutions

A fresh 25k Cachegrind run on 4.38.0-rc1 saved 154,299,506 guest
instructions against the round 21 combination. The 2.7724% reduction
covers 12.68% of the round's 21.87% target. That target was fixed
from the earlier 100k projection. The 25k result is a screen for
transfer. It does not change the accepted 100k reference.

| Fresh 25k build | Instructions | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: |
| Round 21 | 5,565,504,593 | 39.534% | 18.846% |
| Normalize levels in values (176, repaired) | 5,420,669,699 | 41.108% | 16.678% |
| Identity substitution only | 5,551,092,571 | 39.691% | 18.636% |
| Both | 5,411,205,087 | 41.211% | 16.532% |

The idea came from round 21 searches 166 and 168. Some constants are
instantiated with exactly their own formal universe parameters. On
a checked call eligible for a link, the new path checks the written
levels, visibility and arity as before. When every level in the
evaluated list is the parameter at that same position, the telescope
can use the empty substitution. The caller's arguments still use
their original substitution. A permutation, a repeated parameter or
a successor that changes the level must take the ordinary path.

With normalization already present, identity elimination saved
9,464,612 instructions. The two changes overlapped by 4,947,410
instructions. The [ledger](round-22-recovery.csv) keeps the initial
screen (levels), its fresh replay (paired) and the corrected factorial
run (repaired2) separate. Only the last includes the budget fix.

The original combination passed the 100k and full Mathlib checks but
failed one of 2,776 unit tests. Normalizing the type of Prop spent the
fuel intended for a one-step retry after cancellation. Levels zero and
one are already canonical. Interning those directly preserved the
original test and budget. All 2,776 tests passed after the fix. Ignoring
the final universe parameter in a faulty build failed the new repeated
parameter test. The repaired runner checked 812,809 declarations on
Mathlib with four assumptions, zero failures and zero budget declines.
That run measured verdicts only.

The first attempt to measure the repaired version could not compile
the probe with the system include path. Supplying the header directory
from the pinned Valgrind 3.26.0 installation fixed the build.

### More archive screens

Of 210 distinct older patches selected from conflicts against the
round 21 source, 194 still conflicted, 13 could not be resolved and one
had unsupported paths or modes. Two merged. One wrote diagnostic files
and was excluded. The other, search 82, affected only an older kernel.
The [guard check](kernel-tracing.md#recover-a-stale-patch-from-another-checkout)
flagged it and 11 of the 127 directly applicable archived patches as
having identical selected V5 lines. It distinguished the port to V5
from the inactive original.

* Updating the recent entry on an exact graph hit (148 and 151) saved
  138 fuel units but cost 722,280 instructions against a reused control.
  Skipping the binding comparison in closed environments cost 7,647,149
  instructions. Combining them still cost 5,622,647.
* Search 82's inactive version differed by 21,417 instructions, with
  unchanged fuel. Bypassing graph admission in closed environments in
  V5 cost 22,161,556 instructions. Restricting it to compound terms
  outside applications cost 1,443,455. Restricting it to applications
  with a substitution cost 7,853,146. Keep the existing graph lookups.
* Search 105 compared closures by walking their syntax. The new trials
  used the existing application comparator only with equal universe
  substitutions. For remaining Pi bodies in evaluation mode it saved
  1,514 fuel units but cost 7,260,435 instructions. For lambda and Pi
  domains it saved 489 fuel units but cost 4,124,110 instructions.
  Neither change entered the candidate.

## Round 22 rolling integration

We combined changes as each entrant finished. Each batch compares
complete binaries against the same round 21 source `9fd190548e30`.
The [ledger](round-22-rolling.csv) records source, patch and runner
digests, fuel and second-pass guest instructions. We checked both
verdicts, the declaration counts and the raw Cachegrind totals.
The ledger marks reused measurements.
The percentage of the goal uses the fixed 21.87% reduction needed on
100k at the start of the round. A 25k result is a screen. The projected
Mathlib count scales the published 1.1.0 count of 509,053,013,031 by
the matched prefix ratio. Hypothetical first is 249,792,264,360.

### How the combinations changed

* W1 started with the repaired universe pair, the compiler and support
  packing changes, 169's evaluation and environment changes and 175's
  exact closure lookup. A nested plan can grow the temporary array
  without copying live registers. Retain the original span throughout
  that plan. The raw 169 rewrite could switch to the replacement array
  after recursion. No incorrect verdict was demonstrated. W1 also
  tested 175's intersection of validated parameter sets in place of
  rechecking the written levels, a version with the old two closure
  probes, and omissions of 169 or the independent changes.
* W2 added 174's wider constant, level-list and closure tables and a
  fast rejection when two environments disagree on a used innermost
  binding. On eight workers the W1 and W2 mask variants both accepted
  Mathlib with 812,809 checked, four assumed and no failures or budget
  declines. Peak RSS rose from 7,262,452 to 7,500,728 KiB. These were
  single native runs under load. The timing difference cannot establish
  a speedup.
* W3 replaced the compiler memo and bound-operand handling with 173's.
  Its standalone 5,552,836,934 count was for the version without three
  test accessors. Both W3 binaries include the accessors and the
  compiler tests cover rollback. Four variants trying to share judgments
  across binder depths had already lost despite cutting fuel. Computing
  the new keys and comparing their contents cost more than they saved.
* The W1 all-changes build failed the existing 32,768-binder test once.
  The eager sort normalizer recursed down a long chain assembled by a
  loop. The same test passed on another build without a fix. Starting
  at W4, normalize each suffix while folding a rented array of domains
  so the next step can reuse it. The stack check and test are unchanged.
  The repaired 173 build passed 2,822 tests and 110 scalar tests.
* W4 used 170's reader, then congruence, then a checked name and level
  list key on both fast and slow link lookups. Changing the key cost
  422,600 instructions on top of congruence. The overlap with the
  parameter mask matters. The final W4 build passed 2,807 tests and
  95 with hardware intrinsics disabled.
* W5 kept frame offsets as integers until indexing, avoiding a managed
  reference before the pool on a push followed by a dense frame. The
  first staging script assumed only one frame comparison had the same
  expression and stopped. W5 adjusted the existing one. W6 adjusts
  both. On top of the W5 baseline, 171's reader saved 10,071,060
  instructions. Its binder and unfolding changes together gave back
  463,907. Adding 170's congruence saved 1,870,872. These are successive
  differences within W5.
* W6 paired the two cache sizes on fresh controls. Both use the repaired
  sort and frame paths, 173's plan compiler, 175's parameter mask,
  169's closure probes, 174's binding check, 170's congruence and 171's
  reader and binder changes. W7 investigates 171's wider support and
  unused arguments separately. The latter memo now checks the generation
  and excludes scratch expressions. The combined candidates retain the
  cleanup on exceptional exits from compiled plans.

### Correctness changed the shortlist

The [individual measurements](round-22-entrants.csv) preserve each
entrant's proposed source and paired 25k result, including candidates
that subsequently needed repair. The [combined runs](round-22-rolling.csv)
use different source IDs for those repairs. The two ledgers should never
be added together.

* W8 combined all eight entries. The wider tables in 172 saved
  19,308,951 instructions on 25k against W7 with the argument
  mask, across separate runs. Adding its bulk reader cost 2,549,307. The complete build passed
  all 465 local Arena cases, yet failed 17 of 2,859 V5 tests on 4.38.
  Fifteen failures concerned the allowance for comparing arguments
  before unfolding. The others covered the step ceiling and parallel
  checking. On 4.36 it also failed two tests that used a fixed 4.38
  export header.
* W9 disabled the mask for definitions that ignore all their arguments.
  Fourteen early comparison tests and one step limit test still failed.
  For example, `first x y := x` ignores just one of two operands. The
  checker has to attempt congruence on both before unfolding and account
  for that attempt. Passing a file is insufficient evidence for this
  contract. Exclude the masked versions from W7 through W9 and slots
  003, 006 and 007 in the leaders batch.
* W10 kept the one-word representation for support sets of up to 64
  binders, the reader and binder changes, ordinary argument comparison,
  and 172's sizing changes. W10 passed 2,859 tests with each of the
  4.36 and 4.38 V5 profiles and 147 targeted tests without intrinsics.
  The new export fixtures now use the selected profile's header. The
  default kernel also exposed an assumption in a new normal form test.
  Both builds must preserve level equivalence. Only V5 distributes
  successors over maxima and absorbs bounded imax operands to make
  these particular normalized ids equal. The final tests check the
  semantic result on both builds and additionally require equal ids on V5.
* In the first fresh 100k comparison, the W6 build with smaller tables
  took 29,311,300,686 instructions. The larger version took
  29,331,489,452. The difference was smaller than the variation between
  measurements of round 21. W11 repeated W10 alongside a build that
  changed only three table sizes back to their round 21 values. Both
  retain 174's innermost binding check. The collision test uses keys
  that collide under the mask of the build being tested.

### Init latency

The independent Init patch trades the large tables for compact worker
tables and changes the parallel reader. It needs a separate build. In
particular, a preallocated node array can have an unused tail. The
combined trial uses the live count at the additional spine reads. The
first attempt dropped two sort methods along with the table edits and
failed compilation. The corrected build keeps the methods and uses the
Init table sizes. It combines the Init changes with the W5 binder build.
The Mathlib candidate is measured separately.

[Four rotations](arena-438/init-22.csv) ran on CPUs 24–31 with eight jobs
and a warm file cache, starting a fresh process for every run. All
16 accepted 67,871 declarations with four assumptions and zero failures
or budget declines. The 1.1.0 CLI used the managed runtime, the three
other builds used the [NativeAOT setup](arena-438/init-19.md) including
the launcher. Times and peak memory are arithmetic means.

| Build | Wall s | CPU s | Peak KiB | Wall saved vs 1.1.0 | Scaled wall s |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1.1.0 | 8.863 | 24.483 | 1,398,798 | 0% | 2.126 |
| Round 21 | 5.853 | 16.925 | 1,238,470 | 33.96% | 1.404 |
| Init alone | 3.930 | 12.010 | 663,531 | 55.66% | 0.943 |
| Combined Init | 3.283 | 11.878 | 626,927 | 62.96% | 0.788 |

The combined build beat round 21 four times and the Init-only build
three times. The scaled figure is 14.48% below the snapshot leader's
0.920929 s. It is sensitive to scheduling. The independent six-rotation
series on a more heavily loaded host gave 1.035 s for Init alone,
versus 0.943 s here. Neither series establishes an Arena placement.

### Round 22 selection on 100k

The [eight finalists](round-22-finalists.csv) all passed their V5
suites and accepted full Mathlib with 812,809 checked, four assumed,
no failures and no budget declines. We checked the measured runners
against their recorded digests. The 171 full check used the same
source built for the shorter batch. The unit suite for 173 used its
measured patch. Its extra test accessors and rollback tests were
checked in the combined builds.

Entries 171 and 176 advance, one per family. The repaired 171 used
29,854,350,171 instructions, 38.52% below 1.1.0 with 20.19% left
to first. Despite its label `readerOnly`, this version includes the
binder and one-word support changes. It excludes argument masking.
The repaired 176 used 29,869,655,071, 38.49% below 1.1.0 with 20.23%
left. The difference between those two is smaller than the observed
range of the round 21 control. Their family leads were larger.
The leaders and field100 batches use the saved round 21 reference.
The two combined comparisons below each use a fresh reference.

| 100k batch | Round 21 | W10 joint | Round saving | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: | ---: |
| final100 | 30,496,239,900 | 28,453,455,539 | 6.6985% | 41.4022% | 16.2597% |
| compact100 | 30,569,168,093 | 28,452,422,669 | 6.9244% | 41.4043% | 16.2566% |

Keep W10 as the research baseline. It beat the compact version by
16,931,817 instructions in the same 100k batch, and by 3,085,321 on
25k. The memory trade remains relevant. The primary final100 result
covers 30.63% of the fixed 21.87% round goal. Its projected 298.29
billion instructions would rank second on the December 20 board and
third with earlier entries included. The projections scale warm
guest instructions. Full Mathlib runs established acceptance only.

Both table sizes passed all 2,859 tests on each V5 profile, 147
targeted tests with intrinsics off, and all 465 local Arena cases
with exactly the recorded exits. The two configurations differ only
under V5. All 2,441 default tests passed on 4.38. The joint build is
a research candidate pending review, including its unchecked indexing.

### Where the work moved

A separate 25k Callgrind replay attributed 5,536,898,128 exclusive
instructions to the round 21 run and 5,249,013,614 to W10. Grouping
overloads by declaring type and method counted 440,279,256 removed
and 152,394,742 added. The full process includes native and unmapped
work. Inlining changes where work is counted.

The large drops in ConsumeRun and ConsumeAppRunFast together came
to 96,741,043 instructions. AppendAppOverflow and ConsumeAppLineSlow
appeared with 92,340,540 between them. Across all ExportReader
methods the net saving was only 5,469,692. Across ValueChecker
methods it was 200,683,086. Check the cost of a whole operation
when a change extracts helpers.

## Round 23 diagnostics on the round 22 winner

### Which inference visits can a cache catch?

On the warm 25k Callgrind run above, InferAppSpecialized cost
591,900,575 exclusive instructions and VerifyClosureResolve cost
254,636,022. Together they used 16.128% of the run. This measures
two methods in ValueChecker.Infer.cs, including inlined work.
The 16.26% target comes from the separate 100k projection. The
percentages are on different samples.

We counted entries in a separate one-worker V5 build of W10
(source fingerprint `b9acd37dc496`). At InferAppSpecialized entry
we counted repeated expression ids, then repeated tuples of store,
epoch, expression id, environment id, substitution id and checking
mode. The second counter still ignores visibility, universe parameter
sets, demand and failed lookups. A repeat need not be safe to reuse.
Both runs accepted with three assumptions and zero failures or budget
declines. These source counters include entries missed by call-edge
profiling.

| Counter | 25k | 100k |
| --- | ---: | ---: |
| Exact verified closure hits before resolution | 698,466 | 3,819,311 |
| VerifyClosureResolve entries | 1,127,911 | 5,944,591 |
| Resolved from graph, including renaming | 304,036 | 1,625,608 |
| Of those, newly found through renaming | 90,408 | 446,292 |
| Resolutions entering application inference | 781,462 | 4,108,880 |
| Resolutions checking other forms | 42,413 | 210,103 |
| All application inference entries | 807,498 | 4,300,451 |
| Repeated expression numbers | 70,395 | 573,644 |
| Repeated tuples | 829 | 5,604 |

Only 0.13% of the 100k application inference entries repeated that
tuple after earlier caches. The cost per repeated visit is unknown.
The most common path to target is the first visit from closure
resolution. Preserve the graph hits, the checks of each
argument against its domain and the propagation of visibility and
absent reads. Evaluate a fused path on the whole run because moving
an inlined helper can shift the apparent cost between methods.

Replaying the same two-method query from saved `explain` output took
a median 0.233 s over five new Python processes versus 2.884 s to
parse both raw profiles once on this host. All six outputs matched.

### Three cache edits in one file

Switching all three W10 settings to compact sizes added 3,085,321
instructions on 25k. The separate Callgrind profile recorded 27,822
more calls to EvalConstSlow. Pricing those calls at the W10 mean
suggested 2,208,537 extra instructions in that method. The hypothesis
that keeping the large constant cache alone would help failed the
whole-run test.

The warm 25k campaign used `--diagnose tables.diff --by-edit` on
ValueStore.cs, reusing W10 and compact and measuring three new builds.
Each row restores one large table in the compact build. A positive
number in the last column means shrinking that table helped with the other
two already small.

| Table restored | Small to large exponent | Instructions | Saving from shrinking |
| --- | ---: | ---: | ---: |
| LevelListSubstMask | 17 to 19 | 5,275,580,413 | 665,225 |
| EvalConstMask | 18 to 20 | 5,278,019,064 | 3,103,876 |
| Exact closures | 16 to 18 | 5,271,418,584 | −3,496,604 |

The effects depend on the other settings and cannot be added. Replaying
the campaign with `--cache-only` took 4.75 s and reproduced the same
source fingerprints, instruction counts, diagnoses and winning patch.

Keeping large exact closures and shrinking both other tables saved
0.0078% on the screen and 0.0345% on a fresh pair (5,271,841,506
to 5,270,023,847). The latter is 42.745% below 1.1.0 with 14.296%
still needed for projected first on that sample. Keep this small
effect as a candidate for the larger comparison.

### First combinations

The 25k screen reused the 5,271,829,867 reference. We applied each
checkpoint to W10 and checked its source hash against its measured
build before merging. These are provisional results pending tests
and the 100k comparison.

| Checkpoints | Guest instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| 177 and 178 | 5,191,134,106 | 1.5307% | 43.602% | 12.994% |
| 177, 178 and 179 | 5,182,548,939 | 1.6935% | 43.695% | 12.850% |

### Direct checking of open application arguments

A child whose value the enclosing telescope does not need must still
be type checked. We tried returning the child's inferred type straight
to the parent without inserting a graph node. When the parent needs a
value too, some versions pass back the neutral spine if the child builds
one. Applications with substitutions keep the original path.

To bound repeated work we allowed a direct check only on a clear bit
in the existing checked-expression filter and set that bit before
descending. A collision sends more requests through the normal graph
lookup. A bit alone never authorizes reuse. Direct checks retain the
ordinary burn, stack and cancellation checks, argument comparisons,
and the enclosing visibility and absent-read tracking.

On 100k the unmodified kernel made 7,828,728 open application argument
requests inside the linked telescope loop. A separate diagnostic
tracked the first subsequent verification hit on each returned graph
handle within the same store and epoch. It recorded a handle only if
the filter bit had been clear and the child burned additional fuel.
The rates below divide by all clear-bit requests. They omit other
consumers such as evaluation and later inference without verification.

| Parent request | Clear bit | No additional burn | Later verification hit | Hit / clear bit |
| --- | ---: | ---: | ---: | ---: |
| Type only | 1,017,761 | 157,616 | 92,281 | 9.07% |
| Type and value | 1,437,885 | 339,118 | 469,811 | 32.67% |

The clear bit can also precede a successful reuse under renaming.
This is why a direct check can do extra work even on a first visit.

The warm 25k screens used the same W10 reference as above. Each
candidate ran a native preflight followed by two passes under
Cachegrind. All accepted. Positive savings mean fewer instructions.

| Trial | Source | Instructions | Extra fuel | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| last | 44f57d75c695 | 5,337,334,641 | +124,454 | -1.2425% | 42.013% | 15.377% |
| adjacent | 77f819973723 | 5,326,333,914 | +119,576 | -1.0339% | 42.133% | 15.202% |
| erased | d3b112fbaa19 | 5,295,070,060 | +89,907 | -0.4408% | 42.473% | 14.702% |
| wide | f8b4e5447084 | 5,481,053,499 | +299,320 | -3.9687% | 40.452% | 17.596% |
| table | 55015d85fd0f | 5,264,035,393 | +17,884 | +0.1479% | 42.810% | 14.199% |
| tableAll | 50db6fd4a613 | 5,295,774,267 | +33,155 | -0.4542% | 42.465% | 14.713% |
| skipwide | cc453b3c942e | 5,289,504,726 | +63,751 | -0.3353% | 42.533% | 14.612% |
| endwide | 083a9ac72cc4 | 5,267,241,084 | +22,927 | +0.0870% | 42.775% | 14.251% |

* `last` selects the final argument. `adjacent` selects an expression
  immediately preceding the parent in the arena. `erased` selects
  type-only requests. `wide` selects a population count of at least
  three in the upper twelve flag bits. This is a heuristic because
  the overflow encoding also occupies these bits.
* `skipwide` requires both type-only and wide. `endwide` also requires
  adjacency. Neither stores the result.
* `table` uses the same selection as `skipwide` but remembers the
  verified type in a direct-mapped table indexed by expression id.
  The session table costs 768 KiB per worker. Reuse requires the same
  expression, store epoch, visible constant order, compatible universe
  parameters and identical environment or agreement on all captures.
  Failed or absent reads cannot publish a result. `tableAll` extends
  the same design to requests for values too.

A fresh replay of the two leading binaries and W10 confirmed both
small reductions. Each measurement counts the second pass in a fresh process.

| Trial | Guest instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| W10 | 5,271,835,563 | 0% | 42.725% | 14.326% |
| table | 5,264,019,599 | 0.1483% | 42.810% | 14.198% |
| endwide | 5,266,984,626 | 0.0920% | 42.778% | 14.247% |

The 100k native replay of W10, both variants and the initial four
checkpoints accepted twice with 98,117 checked, three assumed, zero
failures and zero budget declines. W10 used 19,451,779 fuel and table
used 19,566,837. This run did not count instructions.

The table build passed 2,865 Release V5 tests for 4.38.0-rc1. The
six added cases exercise nested spines, an unused ill-typed argument,
a local head and a proof under different bindings. A deliberate
mutation allowing reuse when the environments disagreed accepted
the invalid proof. The last new case caught it. The earlier skipwide
trial passed 89 focused tests.

### Interaction with the first four checkpoints

Adding 180 to the three original checkpoints used 5,178,206,056
instructions on 25k, 43.742% below 1.1.0 with 12.777% left to first.
Both the table and the type-fact memo added members in the same
locations in ValueStore. The automatic merge withheld the table.
After inserting the members separately and verifying both ways of
reconstructing the source, the five-part build used 5,170,497,380,
43.826% below 1.1.0 with 12.647% left. That is a further 0.1489%
saving on the initial four. Keep the type-only table for larger
trials. The direct checks alone did not yield a large reduction.

Replacing the original 178 reader with its second version, keeping
the other three checkpoints and leaving out the type-only table,
used 5,121,037,544 instructions. This is 2.8603% below W10,
44.363% below 1.1.0 and 11.803% short of projected first on 25k.
This combination still needs the larger comparison. Its result
does not include the saving from the type-only table.

## Round 23 · Corrected first lap and contribution of the leading entry

**Qualification update.** The first-lap reader passed the prefix checks
but later failed on full Mathlib. All combinations using it below are
diagnostic until the section on repairing delayed support packing.
The [25k experiment ledger](round-23-screens.csv) records the 54
campaigns, including 104 measurements, 18 cached counts and seven failed
slots. The ledger uses a common W10 reference. A measured row means an
instruction count was obtained. It does not imply a passing full check.
The failed and cached rows carry no separate credit.

The original 180 checkpoint failed six traversal-count cases in
`Mixed_spines_share_the_same_value_across_registers_frames_and_flattening`.
This invalidates the four-checkpoint combinations recorded above,
including the apparent gain from adding the type-only table to them.
Keep those results as diagnostics. The corrected 180 patch changes
the compilation thresholds for telescope returns and unfolded bodies
and leaves application plans alone.

All four individual patches applied to frozen W10 and reproduced the
source fingerprints of their respective fresh 25k measurements. We
replayed the four binaries and W10 together on the pinned 4.38.0-rc1
100k sample, Valgrind 3.26.0, one worker, warm second pass. Each passed
both checks. The rank among the two readers reversed on this input.

| 100k trial | Instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| W10 | 28,459,087,438 | 0.0000% | 41.391% | 16.276% |
| 177 | 27,870,105,649 | 2.0696% | 42.604% | 14.507% |
| 178 | 27,946,272,862 | 1.8019% | 42.447% | 14.740% |
| 179 | 28,411,432,616 | 0.1675% | 41.489% | 16.136% |
| 180 | 28,403,101,153 | 0.1967% | 41.506% | 16.111% |

The combined build used 177's sparse frame and closure verification
changes, 178's reader, 179's type facts and level handling, and 180's
corrected plan thresholds. The two readers overlap. We held the reader
choice fixed to measure what 177 added to the combination. All 2,903
Release V5 tests passed with the four entrants' extra tests on the
combined build, source `0d3602628844`.

| 25k trial | Instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| W10 | 5,271,829,867 | 0% | 42.725% | 14.326% |
| 178, 179 and corrected 180 | 5,138,657,452 | 2.5261% | 44.172% | 12.105% |
| Add both compatible 177 changes | 5,079,942,617 | 3.6399% | 44.810% | 11.089% |

The two changes saved 58,714,835 guest instructions together, 1.1426%
of the build without them and 30.60% of the combined reduction from
W10. This is the marginal contribution at that insertion point. The
release comparison and gap are sample projections using the December
20 snapshot and the published 1.1.0 Mathlib baseline.

On 100k the same combined build used 27,472,017,865 instructions,
3.468% below W10 in the common individual replay. That projects to
43.423% below 1.1.0 with a 13.268% cut to first. The 11.089% figure
above is specific to 25k. Adding the earlier type-only table to
the corrected combination increased the 25k count to 5,085,391,009,
44.751% below 1.1.0 with 11.185% left. We excluded it.

## Round 23 · Checking consecutive arguments together

### Where grouping can apply

On the 4.38.0-rc1 25k sample, a diagnostic run of W10 recorded
768,482 calls to linked constant telescopes with at least one argument
remaining, checking enabled, empty outer substitution and no scratch
store. The probe recorded each argument's syntax, binder domain, operand,
value demand and local binding if any. The added environment lookups make
this a frequency study. Its 3,639,059 fuel matched the original.

Of 2,907,110 arguments, 1,184,811 were direct local variables. Runs of
two or more accounted for 823,692 of them. The first two remaining
arguments were locals in 198,114 calls. These initial runs covered
676,838 arguments. This includes calls resuming after a closed prefix.

An offline simulation of an 8,192-slot cache for mixed arguments found
428,565 matching arguments across 610,612 probes but needed 573,548
writes. Restricting it to groups of at least five in nonempty environments
raised coverage from 0.70 to 1.26 arguments per probe. These figures use
trace entry order. Real hits can skip nested work, and recursive calls
can replace a slot before its caller publishes a result.

### Experiments

The two local loops consumed consecutive variables in order. Direct
moved only the variable case. Pair stored the first two verified local
arguments. The other caches admitted mixed arguments even across
different functions. Each function was linked independently. Reuse
required the same session, environment, universe substitution and
parameter set, matching argument and binder domain expressions, and a
visible maximum constant order. Hits propagated that order. A missing
read prevented publication. The first changed binder or unavailable
value resumed ordinary checking. Erased arguments still had to type
check. The suffix and return type were checked normally.

The first mixed design copied the original argument ids before the
checker wrote register values over them. All8 saved up to eight.
Open6 started at three arguments on open calls, long8 at five.
Apps6 required an application in the first position. Fixed variants
separated the input and output buffers to avoid that initial copy.
Packed variants kept the original buffer and saved the first few
expressions in an inline array. Type6 restricted that to calls where
the whole value was not demanded.

Each screen ran the uninstrumented V5 kernel on the same sample.
The cache supplied W10 at 5,271,829,867 warm guest instructions,
42.725% below 1.1.0 and 14.326% from projected first place. The last
two batches disabled build analyzers for screening. Positive savings
mean fewer instructions. Fuel deltas are candidate minus W10.

| Trial | Instructions | Fuel change | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: | ---: |
| run | 5,306,105,933 | +0 | -0.6502% | 42.353% | 14.879% |
| resume | 5,307,953,310 | +0 | -0.6852% | 42.333% | 14.909% |
| direct | 5,275,620,267 | +0 | -0.0719% | 42.684% | 14.387% |
| pair | 5,317,738,489 | +0 | -0.8708% | 42.226% | 15.065% |
| all8 | 5,360,381,907 | -161,892 | -1.6797% | 41.763% | 15.741% |
| open6 | 5,333,623,423 | -125,550 | -1.1721% | 42.054% | 15.318% |
| long8 | 5,285,227,964 | -97,582 | -0.2541% | 42.579% | 14.543% |
| apps6 | 5,341,093,773 | -81,777 | -1.3138% | 41.973% | 15.437% |
| fixed4 | 5,281,833,577 | -97,785 | -0.1898% | 42.616% | 14.488% |
| fixed6 | 5,272,916,533 | -71,344 | -0.0206% | 42.713% | 14.343% |
| fixed8 | 5,289,983,847 | -16,314 | -0.3444% | 42.528% | 14.620% |
| packed6 | 5,268,089,193 | -71,344 | +0.0710% | 42.766% | 14.265% |
| packed4 | 5,272,400,719 | -97,785 | -0.0108% | 42.719% | 14.335% |
| packed5 | 5,264,378,714 | -90,767 | +0.1413% | 42.806% | 14.204% |
| type6 | 5,276,718,412 | -22,945 | -0.0927% | 42.672% | 14.405% |

### Confirmation

A fresh paired replay reused only the unrelated harness control. It
ran all three numbered trials again. The two packed caches saved
instructions while checking fewer arguments from scratch. Six slots
in the earlier separate buffers and six in the inline record saved the
same 71,344 fuel. Changing the storage and lookup code reversed the
instruction result. Fuel alone could not distinguish those two builds.

| 25k replay | Instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| W10 | 5,272,140,512 | 0% | 42.722% | 14.331% |
| Packed six | 5,267,100,717 | 0.0956% | 42.776% | 14.249% |
| Packed five | 5,264,052,331 | 0.1534% | 42.810% | 14.199% |

W10 and the two packed builds also accepted both passes of a native
100k replay. Packed five reduced fuel from 19,451,779 to 19,012,639.
That replay measured no instructions.

Ten new test cases changed each expected domain individually, checked
dependent arguments in a different order, and required a value after
an erased use. The broad all8 prototype passed 2,869 tests. A mutant
that ignored changed binder domains accepted invalid calls and failed
seven cases at lengths 2, 3, 5, 6, 8, 9 and 32. Length 33 uses the
ordinary large application path.

On top of the corrected combination, packed five reduced the 25k count
from 5,079,942,617 to 5,063,675,368, a further 0.3202% saving.
The result was 3.9484% below W10 and 44.986% below 1.1.0, leaving
10.804% to projected first. The measured combined source was
`d2829efb028e`.

### How much of the saving carries over

The four-entrant build took 27,472,017,865 guest instructions on
100k. Adding the packed group of five brought that to 27,404,435,068.
The extra 67,582,797 instructions saved on this input compare with
16,267,249 on 25k. The longer run therefore saved an additional
51,315,548 instructions. This difference includes changes in cache
behaviour and runtime overhead. The new `prefix-gains.py` command
verified strict byte-prefix containment and matching runners for the
two samples. Both checks accepted on each sample.

| 100k trial | Instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| W10 | 28,459,087,438 | 0% | 41.391% | 16.276% |
| Four entrants | 27,472,017,865 | 3.4684% | 43.423% | 13.268% |
| Add packed five | 27,404,435,068 | 3.7059% | 43.563% | 13.054% |

Packed five passed 2,869 tests alone and 2,913 with the four entrants.
The combined 100k run used 18,936,127 fuel, down from 19,374,692.

## Round 23 · Second lap

Entry 180 gave the direct checker its own smaller memo tables. Forks
and normal sessions keep their existing tables. A new collision test
interleaves 18,000 positive and negative comparisons, then checks that
normal declaration handling still works. The candidate passed 2,860
tests alone and 2,914 with the previous combination. The final table
sizes need checking on workloads with many direct questions.

On 25k the same change saved 4,961,871 instructions alone, 8,538,962
on the four entrants and 24,528,545 after grouping. The change depends
on where it is applied. The savings in these three trials overlap.
Source `8120ba0f5190` is the combination with grouping and the
smaller direct store.

### Init with a separate NativeAOT build

The [three rotations](arena-438/init-23.csv) used the same input on CPUs
24–31, eight jobs and a new process for every arm. All nine runs checked
67,871 declarations with four assumptions, zero failures and zero
budget declines. The input, statuses, time and memory records were checked
against the logs. The comparison uses the same anchors as
[the earlier Init study](arena-438/init-19.md). Scale each wall-time
mean by 2.126470 seconds divided by the local 1.1.0 mean. The target
is 0.920929 seconds.

| Build | Wall s | CPU s | Mean peak KiB | Wall saved vs 1.1.0 | Scaled s | Cut to first |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1.1.0 | 28.830 | 24.907 | 1,259,276 | 0% | 2.126 | 56.69% |
| Round 22 Init rebuilt | 15.283 | 11.683 | 654,607 | 46.99% | 1.127 | 18.31% |
| Round 23 Init | 13.070 | 11.383 | 505,725 | 54.67% | 0.964 | 4.47% |

The new build moves more canonical decoding to reader workers, reuses
fork storage, schedules heavy blocks earlier, and includes compatible
first-lap changes. Its launcher defaults to 524,288 fork terms when
the caller supplies no setting. Concurrent GC, pinning the name array,
sorting all blocks by weight, smaller worker tables and a further cut
to 393,216 terms lost on wall time, CPU or allocation pressure.

Relative to the rebuilt Init baseline this saved 14.48% wall time and
2.57% CPU, at a cost of 5.02% more fuel. CPU improved in every rotation.
Wall time improved in two, with one 0.08 s loss. Load averages of
213–252 make the wall scaling particularly uncertain. The same prior
build had projected below the target in the earlier series. Treat the
two series separately. No Arena placement follows from either series.

The two Lean profiles each passed 2,779 Release V5 tests plus five
measurement tests. Both also built with V5 disabled. Seven negative
CLI cases matched the previous Init build, including the explicit
128 MiB guard. The separate Init configuration contributes no credit
to the Mathlib instruction results.

### Direct-store reversal

The compact store added 74,566,907 instructions on 100k, reversing the
25k saving. The 100k count of 27,479,001,975 was 43.409% below 1.1.0
with 13.290% left to first. Both versions burned 18,936,127 fuel.
Cachegrind charged the compact build 11,533,254 fewer instructions in
`memset` but 85,844,655 more in unattributed code. The extra cost cannot
be assigned to a specific managed method from this run. Prefer the
grouped build on this input and isolate the store again on the next
combination.

### Repairing delayed support packing

The 25k and 100k samples both accepted, as did the first 456 individual
Arena cases. On the full export the sequential reader threw
`IndexOutOfRangeException` in `ExprArena.PackSupportBlock`. In particular
the 25k projection with a 9.601% remaining cut to first and 45.718%
saved versus 1.1.0 was from an ineligible build.

The reader delayed packing for 16 blocks of 262,144 nodes. An ordinary
append crossing a boundary saved the old active count and reset it
without advancing the reader cursor. Reacquiring that cursor could
overwrite the saved count with the next block's count. A sparse block
could then get a packed array too small for its actual masks.

The regression starts a contiguous arena, puts one wide variable in
block zero, crosses the first boundary with ordinary appends and
reacquires the cursor. It fills through the first delayed pack and
checks both support masks. The old combination fails at the same
packing operation in 757 ms. The repair drops the separate counters
from the arena, cursor and reader loops. On packing a dense block, it
counts the zero words in the actual array before clearing or recycling
it. The scalar and AVX2 writers keep the same layout.

### Interpreter and matching

The second lap of 177 represents plan operands as signed offsets into a
single register area. A negative offset addresses an environment entry.
A nonnegative offset addresses a temporary produced by an earlier
instruction. The compiler rejects an unbound local, a variable offset
past 128 entries or more than 64 temporaries. The interpreter first
checks that the environment has enough entries. The small path uses
32 stack words, the large path reserves the whole range in the existing
temporary buffer. An extra compilation change skips unnecessary lookup
work for common return expressions.

Entry 178 also changed plan iteration. We kept 177's version in the
overlapping loop. The second combination adds 178's flat and dense
loops and compares the evaluated universe list after the constant name
has matched. A list index too large for a compact pattern still uses
the original comparison. Entry 179's extra closure hint lost on the
screen. Entry 180's first-lap compilation changes remain included.
Both repaired builds leave the direct store at W10 sizes.

| Repaired 25k build | Instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| Grouping and interpreter, 79bfcaa35eae | 5,017,207,638 | 4.8299% | 45.491% | 9.978% |
| Add compatible 178 changes, 97bbbfb57898 | 5,015,352,327 | 4.8651% | 45.511% | 9.944% |

The two builds burned the same 3,535,081 fuel. The difference of
1,855,311 guest instructions is only 0.037% of the first count.
Use the longer measurement to choose between them.

### Round 23 selection

Both repaired builds matched all 465 pinned Arena cases, including
full Mathlib with 812,809 checked, four assumed, zero failures and
zero budget declines. The measured runner hashes matched the gate
identities. The Release V5 suites passed 2,931 and 2,937 tests
respectively, including the new delayed-packing regression. The
three earlier combinations tested on the full set each matched 464
cases and failed on Mathlib alone.

| 100k build | Instructions | Saved vs W10 | Saved vs 1.1.0 | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| W10 | 28,459,087,438 | 0% | 41.391% | 16.276% |
| Selected, 79bfcaa35eae | 27,116,500,186 | 4.7176% | 44.156% | 12.131% |
| Add compatible 178 changes, 97bbbfb57898 | 27,137,776,092 | 4.6428% | 44.112% | 12.200% |

Use the first repaired combination as the next reference. It saves
1,342,587,252 instructions against W10, meeting 29.01% of the round's
fixed 16.26% reduction goal. Of the saving, 7,316,356 instructions
came from named copy and fill routines, 556,815 from other named
functions and 1,334,714,081 from code Cachegrind could not name.
This is the sum from the two raw counts. We have no method-level
attribution for the unnamed share.

The second build added 21,275,906 guest instructions on 100k despite
a small 25k saving. Both consumed 18,936,127 fuel on 100k. These are
single warm measurements with a shared measured W10 reference. The
small difference between the two builds may be sensitive to layout and
runtime effects. Keep 178's repaired first-lap reader in the selection,
and keep the later loop and matching changes as an alternative.
The first-lap results favour 177 and 180 for advancement in their
respective families.

Scaling the selected 100k ratio to the published 1.1.0 Mathlib score
gives 284.28 billion instructions against the 249.79 billion first-place
target. That projects to second in the December 20 snapshot and third
with the absent entries restored. Only verdicts were checked on the
full file. Diesis 1.2.0 uses this selection. The projection predates
the Arena submission and is independent of its official result.

### Round 23 on the Arena

The [1.2.0 run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652)
used 324,008,579,481 retired instructions on the same Mathlib export as
[1.1.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/50600593269/job/156134830523)
at 509,053,013,031. The measured saving was 36.35%. The warm single-worker
100k comparison overstated it by 7.80 percentage points and underestimated
the full count by 39.73 billion instructions. The Arena measured the whole
process with eight workers. This pair alone cannot tell us how much of
the discrepancy came from the sample, startup, parallelism or the counter.

Diesis placed third of 18 in the [21 December standings](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959).
Matching the live leader at 250,031,607,785 would take a further 22.83%
cut. The frozen target of 249,792,264,360 would take 22.91%. Use the
short runs to select candidates and check the strongest combinations
on the full export before making a leaderboard prediction.

### How much of the miss comes from the measurement setup?

The 25k and 100k screens for the shipped 1.2.0 source at `41071dc`
used 5,017,538,283 and 27,115,936,629 warm guest instructions.
Those savings against 1.1.0 were 45.49% and 44.16%. Increasing the
sample size reduced the apparent saving by 1.33 percentage points.
The 100k comparison still exceeded the full Mathlib saving by 7.81
points. The small difference from the 7.80 above is due to measuring
the released CLI again.

To hold the input fixed, I ran both versions on **all of Init**.
The SHA-256 of the input was
`08ba5bcf28eed731b5861392c6e13b1a35f1ffef94d1f1872230b3f895636883`
in both published snapshots and both local runs. The local runs used
the same meter driver and probe, one worker, tiering off and the second
pass under Cachegrind 3.26.0. Both passes verified 67,871 declarations
and assumed four axioms with zero failures and zero budget declines.

| Init instructions | [1.1.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/50600593269/job/156134830523) | [1.2.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652) | Reduction |
| --- | ---: | ---: | ---: |
| Warm guest, one worker | 25,206,330,550 | 14,416,383,451 | 42.81% |
| Arena retired, eight workers | 35,929,608,102 | 29,804,455,756 | 17.05% |

The 25.76-point gap persists with no sampling. Startup, JIT tiering,
worker count, hardware and counter choice vary together. This comparison
cannot separate them or assign that gap to Mathlib. The
[calibrated estimate](kernel-tracing.md#calibrate-the-prefix-measurements-against-arena)
uses the two Mathlib scores only. Treat extrapolations as hypotheses
until another submission provides an independent measurement.

### Round 24 measurement check on the full Init export

I repeated the full Init comparison above with fresh CLI processes for
both releases, built with V5 for Lean 4.38.0-rc1. I used the same input
digest, the published tiering settings and eight logical processors in
.NET. Valgrind 3.26.0 counted from process startup through exit. For each
release I ran `dotnet diesis.dll --arena-export init.ndjson --jobs N`
once for each worker count. All four runs verified 67,871 declarations
and assumed four axioms with no failures or declines. The eight-worker
runs reported parallel checking and neither retried serially.

| Full Init | 1.1.0 | 1.2.0 | Instructions saved |
| --- | ---: | ---: | ---: |
| Cold guest, one worker | 45,042,453,569 | 51,843,185,278 | −15.10% |
| Cold guest, eight workers | 117,239,616,652 | 63,338,992,433 | 45.97% |
| Arena retired, eight workers | 35,929,608,102 | 29,804,455,756 | 17.05% |

The one-worker runs burned 17,040,384 and 12,826,128 checker steps,
exactly the same as their respective warm runs. With eight workers
they burned 17,917,250 and 13,922,263. Both versions did more checker
work in parallel. The changes in checker work alone do not explain
the reversal in guest instructions.

These are single observations under load. Valgrind schedules guest
threads serially. They can spin while waiting for work, and JIT
compilation can vary with scheduling. This experiment cannot attribute
the gap to a particular cause or establish the repeatability of either
cold result. Matching the worker count and starting from a fresh process
still overstated the official saving by 28.93 percentage points.
Use [cold replay](kernel-tracing.md#check-whether-a-warm-gain-survives-a-cold-start)
to investigate surprises. Never substitute cold guest counts for
hardware counts in the Mathlib model.

## Round 24 on the 1.2.0 baseline

The [paired runs](arena-progress.csv) use the same 4.38.0-rc1 inputs,
one worker and Cachegrind 3.26.0. The [calibration](kernel-tracing.md#calibrate-the-prefix-measurements-against-arena)
keeps the historical leader at 249,792,264,360 retired instructions.
All percentages in the table use 1.2.0 as the denominator. These are
single warm observations. The 100k column reuses the exact runner from
25k, with input, runner, probe, counts and verdicts verified again.

| Entry | Change | 25k saved | 100k saved | 100k guest instructions |
| --- | --- | ---: | ---: | ---: |
| 1.2.0 | Release at `41071dc` | 0% | 0% | 27,115,936,629 |
| 181 | Evaluation and environments | 1.208% | 1.066% | 26,826,857,151 |
| 182 | Unfolding and conversion | 1.391% | 1.297% | 26,764,295,656 |
| 183 | Reader and arena | 0.615% | 0.383% | 27,012,122,069 |
| 184 | Storage and interning | 2.079% | 1.848% | 26,614,780,804 |
| 186 | Reduction dispatch | 0.626% | 0.588% | 26,956,519,104 |
| 187 | Captured application shapes | 1.473% | 1.106% | 26,815,934,092 |
| 188 | Stack guard and cache hits | 1.405% | 0.697% | 26,926,947,035 |
| Joint 15 | Final shape guard, before 182 | 5.544% | 4.630% | 25,860,391,301 |
| Joint 17 | Combined at `9e6beb8` | 6.386% | 5.428% | 25,644,134,095 |

Entry 185's nine group-cache variants lost the short screen. Two
changes in the other entries overlapped on the projection fast path
and on local interning. Keep one implementation of each. An early
shape table could reuse a stale judgment after a rollback followed by
a direct request. The selected version synchronizes with the loaded
array on both entry paths and bounds the work on shared subgraphs.
Its fixed tables add about 19 MB per checker using them. Joint 16
failed to compile because two cache helpers disagreed on writable
references. Joint 17 preserves read-only access throughout the lookup.

The model extrapolates 311.31 billion retired instructions from Joint
17's 100k run, 3.92% below 1.2.0. Reaching historical first would
require a further 19.76% reduction from that estimate.
Full Mathlib checked 812,809 declarations with four axioms and no
failures or budget declines. No hardware count was available for this
build. The [published result](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652)
remains 324.01 billion.

### Rechecking old losses

These reruns changed one feature at a time on Joint 11. Its counts
were 4,753,184,846 and 25,908,395,601. Positive differences mean extra
instructions. Only the first three were replayed at 100k.

| Change from Joint 11 | 25k difference | 100k difference |
| --- | ---: | ---: |
| Remove telescope level-list shortcut | +3,367,085 | +7,191,784 |
| Increase program table from 16 to 18 bits | −3,769,880 | +893,770 |
| Grow environment frames and closed evaluation tables faster | −2,351,915 | +2,856,606 |
| Larger positive equality cache | +38,820,908 | |
| Earlier domain, lambda and reverse dispatch | +335,898 | |
| Same-environment lambda shortcut | +1,118,215 | |
| Compact constant cache | +17,257,011 | |
| Resize inference tables | +1,204,997 | |
| Combine node reads and environment checks | −678,875 | |
| Closed matching and reverse application | −501,927 | |
| Alternate matching fallback | +7,443,116 | |
| Change closure admission | +1,001,362 | |

Keeping the telescope shortcut saved work at both sizes. The program
table and growth changes both reversed direction individually. Adding
both to a later build saved only 5,554,525 instructions at 100k, so the
combined result above retains the existing capacities.

### Diagnosing a failed run without a rebuild

The launcher changed while four processes were reading it in the Joint
13 run. Bash reported syntax errors after the expected verdicts. The
[offline audit](kernel-tracing.md#audit-old-verdicts-and-replay-only-the-failures)
isolated all four contradictory statuses among 488 logs in 0.70 seconds.
Replaying its four-case manifest against the 1.2.0, Joint 13, Joint 15
and Joint 17 binaries took 3.68 seconds with four concurrent inputs.
All 16 checks passed. A second experiment with one wrong expected
verdict and one export from the wrong Lean profile isolated exactly
those two cases. Joint 17 used a fixed launcher for the complete local
suite. All 488 statuses matched, and the audit found zero inconsistencies.
Four local performance fixtures differ from the published suite, and
one case required rejection where the Arena allowed either verdict.
