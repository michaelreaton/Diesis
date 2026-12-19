# Cumulative progress since the Arena submission

The current opt-in V3 build completed full Mathlib **14.36% sooner**
(1.168× elapsed speedup) and used **33.30% less CPU time** than the
submitted code. The current default finished 10.96% sooner and used
27.63% less CPU time. These are direct local comparisons. The Arena
score for the current build remains unknown.

## Full Mathlib on eight workers

Means of four runs per build, including startup, reading and checking.
Every change in the table is relative to the same submission.

| Build | CPU seconds | CPU change | Elapsed seconds | Elapsed change | Peak GiB | Fuel, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Submitted default | 400.295 | — | 66.925 | — | 5.02 | 515.45 |
| Current default | 289.685 | −27.63% | 59.590 | −10.96% | 6.06 | 369.61 |
| Earlier V3 | 272.2775 | −31.98% | 57.240 | −14.47% | 5.96 | 352.40 |
| Current V3 | 267.010 | −33.30% | 57.315 | −14.36% | 5.74 | 321.31 |

In every round current V3 beat the submission on both time measures.
CPU time fell 32.19–34.07% and elapsed time fell 13.10–15.22%.
Mean peak RSS increased 14.46%. Reading took 16.65 seconds on average,
up from 13.625. Mean fuel fell 37.67%. All 16 runs matched the published counts, including
714,712 checked, four assumed, zero failed and zero declined.

The [earlier 9.36% elapsed reduction](experiment-log.md#confirmation-of-the-two-v3-changes)
compared just two V3 builds in two pairs under high load. Rerunning that
comparison within these four rotations gave 1.93% less CPU time and
8.82% less fuel. Elapsed time rose 0.13%, with two wins and two losses.
The incremental elapsed improvement did not repeat.

## Warm guest instructions

Counts in billions with reductions relative to the submitted build.
Each cell uses one measured pass. Neither these counts nor the native
CPU savings establish a change in Arena rank.

| Input | Submitted | Current default | Earlier V3 | Current V3 |
| --- | ---: | ---: | ---: | ---: |
| First 10k | 5.2271 | 3.7631 (−28.01%) | 3.5744 (−31.62%) | 3.4979 (−33.08%) |
| First 25k | 20.0944 | 14.4623 (−28.03%) | 13.8639 (−31.01%) | 13.3991 (−33.32%) |
| Selected arithmetic | 6.9021 | 5.1532 (−25.34%) | 4.9326 (−28.53%) | 3.8485 (−44.24%) |

## What the baseline includes

`79909545` is the exact commit in the [Arena results](https://arena.lean-lang.org/results.json)
at revision `1f5c82b5`. The published full Mathlib run used
1,329,833,224,625 retired instructions. At equal correctness, beating
kefir's 978,198,442,059 takes about 26.44% fewer retired instructions.
Matching lean-jl's 292,585,874,888 requires 78.00% fewer instructions.

Each measurement batch uses a fresh build of the submitted code. Each
later build includes all changes enabled in its configuration.
Comparisons against the original commit already include the earlier
gains, including those from the worker scheduler and export reader.
Adding percentages from individual trials would double count some
work and include effects that did not survive integration.

* **Current default** uses the ordinary Release build at `17b3a53`.
* **Earlier V3** uses `1eb4000` with `-p:DiesisV3=true`. This is
  the baseline for the earlier two-pair [V3 comparison](experiment-log.md#confirmation-of-the-two-v3-changes).
* **Current V3** enables that same flag at `17b3a53`, including
  checked-prefix reuse and closed Boolean reduction. Unmerged trials
  are excluded. V3 remains opt-in.

## Reproducing and extending the tracker

The [raw measurements](submission-progress.csv) retain the full
revision, configuration, input hash, worker count, run, CPU assignment
and verdict counts. Run the following from the repository root.

```sh
python3 -B scripts/submission-progress.py
python3 -B scripts/test_submission_progress.py
```

For a new comparison, give the batch a new campaign id. Add one row
per run for the submitted default and each measured build. Pair rows
by run id within each input, measurement method and worker count.
Use the same SDK, runtime, input bytes and machine within a batch.
Record a new input name if its bytes change. Save raw numbers and
leave unrelated metrics empty. The script rejects changed hashes or
counts, unsuccessful checks, mixed metrics and missing controls.
It accepts an alternative CSV path to validate new rows before adding
them. Run the report after each accepted optimization batch.

For each metric the change is `100 × (mean(current) / mean(submitted) − 1)`.
The ratio is `mean(submitted) / mean(current)`. A negative change and
a ratio above one indicate a lower measurement. Only the elapsed ratio
is the end-to-end speedup. CPU means user plus system time. Peak memory
is the mean of per-process maximum resident sizes. Reader time comes
from the checker's own timer. It is included in elapsed time. Fuel is
a checker work counter whose charges can change across revisions.

### 19 December 2026 protocol

Publish each source tree with SDK 11.0.100 and `dotnet publish
src/Diesis.Cli -c Release -o OUT`, adding the V3 property only where
indicated. The full input hash matched the published 6,326,141,213-byte
Lean 4.36.0 Mathlib export. Use the following native command with
`DOTNET_PROCESSOR_COUNT=8` and the normal tiered runtime configuration.

```sh
/usr/bin/time -f '%U %S %e %M %x' taskset -c "$cpus" dotnet "$out/diesis.dll" --check-export "$mathlib" --jobs 8
```

Each process had 16 GiB and no swap. Four builds ran concurrently in
each round on disjoint physical CPUs. The four sets were even and odd
cores on each of the two NUMA nodes, CPUs 0–15 and 16–31. Each build
ran once on each set. This balances CPU placement. Concurrent jobs
share memory bandwidth and the host was also in use. A small meter
build and sample preparation overlapped part of the second round.
Treat small timing differences cautiously.

For warm guest counts use the [kernel meter](../scripts/measure-kernels.sh)
with one worker and tiering off. This batch used its measurement
sequence with separate processes per build and input, Cachegrind 3.26.0
and `DOTNET_PROCESSOR_COUNT=1`. Each process checked the input, collected
garbage, then counted its second check. The 10k and 25k inputs are the
first 855,711 and 2,622,453 lines of Mathlib respectively. The
[selected arithmetic sample](experiment-log.md#closed-boolean-reduction) includes dependencies
and deliberately overrepresents closed arithmetic. These inputs overlap.
The differences between them are a reason to keep each result separate.

For full-file retired instructions, use `retired_instructions` only
when direct measurements for both builds are available under the same
conditions. The historical [local submission count](performance.md#full-mathlib)
was 1,347.76 billion retired instructions. The later
[direct reader build](performance.md#read-the-writers-common-theorem-and-definition-records-directly)
averaged 1,134.05 billion, a 15.86% reduction. Both measurements
predate V3. This host denied `perf stat -e instructions:u` at
`perf_event_paranoid=4`. The report leaves the current full-file
instruction count unknown.
