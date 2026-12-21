# Round 22 and the effect of the experiment tools

**Round 22 removed 2,042,784,361 warm instructions on 100k, or 6.70%
of the fresh round 21 count.** The combined candidate used 41.40% fewer
instructions than Diesis 1.1.0. Projecting that ratio onto full Mathlib
gives 298.29 billion instructions, with 16.26% left to reach hypothetical
first. That puts the projection second on the December 20 snapshot and
third when adding absent December checkers.

## Comparison on the longer input

| Round | 100k start | 100k finish | Saved this round | Saved vs 1.1.0 | Projected Mathlib | Cut to first |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 18 | 42.728B | 39.521B | 7.51% | 18.61% | 414.32B | 39.71% |
| 19 | 39.535B | 37.217B | 5.86% | 23.36% | 390.15B | 35.98% |
| 20 | 36.463B | 33.437B | 8.30% | 31.14% | 350.54B | 28.74% |
| 21 | 33.437B | 30.496B | 8.79% | 37.20% | 319.71B | 21.87% |
| 22 | 30.496B | 28.453B | 6.70% | 41.40% | 298.29B | 16.26% |

The first two rounds with the tool beat both earlier rounds on
percentage saved. Round 22 fell between rounds 18 and 19. Across
rounds 20–22 the mean saving was 7.93%, compared with 6.69% in rounds
18–19. The mean number of instructions removed fell from 2.76 billion
to 2.67 billion per round as the starting counts fell.

In round 21 the best individual entry, 162, saved 34.19% versus 1.1.0 with 25.43%
left to cut for first. The best entry in the other group, 167, saved
33.90% with 25.77% left. The combined candidate removed 1,457,759,637
more instructions than 162. This accounts for 49.6% of the round's
net saving. The combination includes independent changes and overlapping
ideas. That fraction cannot be attributed to the tool alone.

## Comparison on the shorter input

| Round | Saved this round | Saved vs 1.1.0 | Projected Mathlib | Cut to first |
| --- | ---: | ---: | ---: | ---: |
| 15 | 7.53% | 7.53% | 470.75B | 46.94% |
| 16 | 1.13% | 8.58% | 465.39B | 46.33% |
| 17 | 5.51% | 13.61% | 439.78B | 43.20% |
| 18 | 6.83% | 19.51% | 409.73B | 39.03% |
| 19 | 6.37% | 24.63% | 383.69B | 34.90% |
| 20 | 10.21% | 33.98% | 336.06B | 25.67% |
| 21 | 8.41% | 39.53% | 307.80B | 18.85% |
| 22 | 5.28% | 42.72% | 291.56B | 14.33% |

On 25k the mean rose from 5.47% to 7.97%. The pre-tool median was
6.37%, so the unusually weak round 16 affects the mean. The new
rounds targeted this 4.38 sample directly. Earlier rounds optimized
three 4.36 samples and used the 4.38 sample as a separate check.
The longer input is a better guide to transfer.

## What the tool demonstrably changed

* Seven combinations of three changes from 161 took 324.38 seconds
  from plan creation to final results, including new compilation and
  measurement. Reconstructing the identical ranking from those
  archives took 5.03 seconds. This factor of about 64 applies to
  revisiting measured combinations. New code still needs measuring.
* Across the eight entrant folders in each round, the tool recorded
  119 fresh successful 25k measurements in round 20 and 188 in round
  21. Deduplication by source hash and runtime settings left 114 and
  183 distinct variants. From recorded round start to last qualifying
  summary timestamp, that is about 50 and 84 variants per hour.
  This is team throughput including parallelism and downtime.
  Both rounds used the tool. Teams and available features changed.
* The counts exclude controls, the starting kernel, reused counts,
  errors and the parent's work. We checked raw counts, runner hashes,
  both verdicts and declaration counts. Thirty-seven older records
  predate the stored probe digest. All available probe digests matched.
  Success on 25k alone does not imply correctness. The longer replay
  exposed a false rejection in 164, and a regression test then caught
  an invalid acceptance.
* Earlier ledgers separate native timing screens from instruction
  measurements of finalists. Their row counts cannot establish a
  comparable pre-tool trial rate.

Three tool-assisted rounds are too few to isolate a causal effect. Team
composition, starting kernels, the mix of ideas, and the amount of time
spent changed. A stronger test would randomize access to the newer
search features within each model family, fix the wall-time and worker
budget, and compare valid 100k gains after combining each group's work.
Use the same independent correctness checks for both groups.

## Sources and arithmetic

The [round ledger](round-progress.csv) keeps integer totals. Round
gains use each round's starting count. The release column uses a
direct ratio to the matched 1.1.0 count. The projected score is that
ratio times 509,053,013,031. The last column divides the difference
from 249,792,264,360 by the projected score. That is the share still
to remove to tie lean-jl on the December 20 snapshot. These are warm
single-worker Cachegrind counts. The Arena measures hardware instructions
for a full process. No new Arena score is implied.

* Rounds 15–19 use the 4.38 rows in the individual round ledgers
  and [release progress](release-progress.csv). For 15 and 16 the
  release reference is the round 15 control at 77386c2. Only the CLI
  package version changes under src between it and 0d9cbb2.
* Rounds 20–21 use the [finalist replay](round-21-finalists.csv).
  The 100k counts are from one fresh batch. The 25k rows use retained
  runners' original measurements across batches. Small differences
  from earlier tables reflect repeat runs. The tool control includes
  improvements between rounds 19 and 20, which are excluded from
  the round 20 gain.
* Round 20 and 21 combinations are research candidates pending review.
  The tested combined build matched all 465 local Arena outcomes.
  See the [experiment log](experiment-log.md#round-21-final-replay)
  for the corrected entries and follow-up screens.
* Round 22 uses the fresh W10 and final100 pairs in the
  [rolling ledger](round-22-rolling.csv). The starting binary is built
  from the same round 21 source. Its measured count differs slightly
  from the earlier run. The combined build matched all 465 local exits.
  The [integration notes](experiment-log.md#round-22-rolling-integration)
  explain the differences between the proposed and validated versions.
