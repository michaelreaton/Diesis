# Cumulative progress since Diesis 1.2.0

From Round 24 onward, measure changes against **Diesis 1.2.0**. The
[Arena measurements](arena-progress.csv) pair the same exports and eight
workers in the [1.2.0 run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652)
and [1.1.0 run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50600593269/job/156134830523).
The older build is the comparison row. Percentage changes use 1.2.0 as
the denominator. The runs used separate hosted runners. Compare retired
instructions here and keep [local projections](kernel-tracing.md#calibrate-the-prefix-measurements-against-arena)
separate. The frozen first-place target of 249,792,264,360 instructions
requires a further 22.91% reduction from 1.2.0 on Mathlib.

## Historical results through Round 23

Rounds 17–23 use the published **Diesis 1.1.0** tools. Earlier rounds
retain their original submission baseline.

## Reverse evaluation and combined caches at `7ea2653` and `50c7f6a`

The [bundled trials](experiment-log.md#reverse-evaluation-and-bundled-trials-20-december-2026)
cut warm guest instructions by **0.57%** in total on 4.38 Mathlib 100k.
The release-relative reduction reached **25.18%** on that sample and
averaged **30.93%** on the three 4.36 samples. Each step below compares
the adjacent builds in the same campaign. All figures are one-worker
Cachegrind counts. The native full-file timings were inconclusive.

| Sample | Diesis 1.1.0 | `10aa621` | `7ea2653` | Saved in step | `50c7f6a` | Saved in step | Saved since release |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,739,423 | 1,681,220,785 | 1,677,751,474 | 0.206% | 1,662,970,889 | 0.881% | 29.29% |
| 4.36 Mathlib 25k | 8,224,686,377 | 5,733,141,104 | 5,718,174,134 | 0.261% | 5,695,823,112 | 0.391% | 30.75% |
| 4.36 arithmetic | 2,494,376,089 | 1,694,867,311 | 1,690,231,291 | 0.274% | 1,677,454,082 | 0.756% | 32.75% |
| 4.38.0-rc1 Mathlib 25k | 9,205,138,458 | 6,821,870,759 | 6,800,770,458 | 0.309% | 6,766,888,490 | 0.498% | 26.49% |
| 4.38.0-rc1 Mathlib 100k | 48,557,258,089 | 36,538,678,618 | 36,411,190,163 | 0.349% | 36,330,883,195 | 0.221% | 25.18% |

## Value retention at `f516add`

The V5 CLI [reuses values across more declarations](experiment-log.md#where-the-97-million-values-come-from).
On the 4.38 100k prefix the change saves **0.41%**, bringing the cumulative
reduction to **24.74%** since Diesis 1.1.0. The 4.36 reductions average
**30.28%** since release. This change was effectively flat on those three
samples. The counts are fresh one-worker warm guest instructions. Full-file
elapsed time did not improve in the paired runs.

| Warm sample | Diesis 1.1.0 | Previous `38486fd` | New default | Saved this change | Saved since release |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,493,541 | 1,681,432,403 | 1,681,472,259 | −0.002% | 28.49% |
| 4.36 Mathlib 25k | 8,224,204,376 | 5,733,090,330 | 5,733,189,071 | −0.002% | 30.29% |
| 4.36 arithmetic | 2,494,296,129 | 1,694,602,914 | 1,694,700,424 | −0.006% | 32.06% |
| 4.38.0-rc1 Mathlib 25k | 9,204,384,398 | 6,839,547,781 | 6,821,728,790 | 0.261% | 25.89% |
| 4.38.0-rc1 Mathlib 100k | 48,547,628,698 | 36,688,044,396 | 36,536,829,927 | 0.412% | 24.74% |

## Direct unfolding at `37981d8`

The [application spine change](experiment-log.md#unfold-definitions-on-the-application-spine)
saves **1.44%** against the previous build on the 4.38 100k prefix.
That brings the cumulative reduction to **24.45%** since Diesis 1.1.0.
The three 4.36 reductions average **30.29%** since release.
These are fresh warm one-worker guest instruction counts for all
three builds. The prefixes overlap. Full-library timings and counts of
constructed values are recorded separately in the experiment log.

| Warm sample | Diesis 1.1.0 | Previous `148b8d4` | Direct unfolding | Saved this change | Saved since release |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,655,967 | 1,689,535,639 | 1,681,278,546 | 0.49% | 28.51% |
| 4.36 Mathlib 25k | 8,224,991,332 | 5,739,933,667 | 5,732,828,594 | 0.12% | 30.30% |
| 4.36 arithmetic | 2,494,287,790 | 1,703,624,516 | 1,694,545,590 | 0.53% | 32.06% |
| 4.38.0-rc1 Mathlib 25k | 9,205,027,226 | 6,937,135,467 | 6,838,995,421 | 1.41% | 25.70% |
| 4.38.0-rc1 Mathlib 100k | 48,561,681,969 | 37,223,166,346 | 36,688,096,232 | 1.44% | 24.45% |

## Round 19 with late interning changes at `717f474`

The [last storage change](experiment-log.md#the-late-storage-change)
saved a further **0.123%** on the 100k sample.
The total reduction on that input is **23.36%**
since Diesis 1.1.0 and **5.86%** since Round 18.
The three 4.36 reductions average **30.02%** since release and
**9.34%** this round. The measurements below use the same controls
as the first accepted combination. Halving the latest 100k count would
require 18,608,330,232 guest instructions or fewer. See the separate
[Init latency measurements](arena-438/init-19.md) for cold-process times.

| Warm sample | Diesis 1.1.0 | Round 18 | Round 19 final | Saved this round | Saved since release |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,495,279 | 1,832,300,664 | 1,689,449,903 | 7.80% | 28.15% |
| 4.36 Mathlib 25k | 8,224,125,898 | 6,328,985,054 | 5,739,558,091 | 9.31% | 30.21% |
| 4.36 arithmetic | 2,494,456,927 | 1,912,328,390 | 1,703,521,391 | 10.92% | 31.71% |
| 4.38.0-rc1 Mathlib 25k | 9,204,404,171 | 7,409,962,541 | 6,937,709,345 | 6.37% | 24.63% |
| 4.38.0-rc1 Mathlib 100k | 48,558,837,744 | 39,534,922,549 | 37,216,660,464 | 5.86% | 23.36% |

## Round 19 · combined V5 at `776585d`

The first 100,000 declarations of the 4.38.0-rc1 Mathlib export took
**23.26% fewer guest instructions than Diesis 1.1.0**, including a
**5.75% reduction this round**. The equal-weight mean of the three
4.36 reductions was **29.98%** since release and **9.29%** this round.

| Warm sample | Diesis 1.1.0 | Round 18 | Round 19 | Saved this round | Saved since release |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,495,279 | 1,832,300,664 | 1,690,019,847 | 7.77% | 28.13% |
| 4.36 Mathlib 25k | 8,224,125,898 | 6,328,985,054 | 5,740,056,619 | 9.31% | 30.20% |
| 4.36 arithmetic | 2,494,456,927 | 1,912,328,390 | 1,705,763,632 | 10.80% | 31.62% |
| 4.38.0-rc1 Mathlib 25k | 9,204,404,171 | 7,409,962,541 | 6,953,256,520 | 6.16% | 24.46% |
| 4.38.0-rc1 Mathlib 100k | 48,558,837,744 | 39,534,922,549 | 37,262,624,280 | 5.75% | 23.26% |

[Fresh controls](release-progress.csv) use the published tools and
`e119232` in the same one-worker, tiering-disabled second-pass meter.
The [round log](experiment-log.md#round-19--v5-at-e119232) records
which changes survived the combination. The 100k fuel count rose from
21,080,340 to 21,308,930 while guest instructions fell. Halving this
build's count again would require 18,631,312,140 or fewer on that input.
The full Mathlib replay checks correctness. It does not measure that
export's retired instructions or establish an Arena rank.

## Round 18 · combined V5 at `ebf3e8e`

The combined checker used **18.61% fewer guest instructions than 1.1.0**
on the first 100,000 declarations of Lean 4.38.0-rc1 Mathlib. The
[round](experiment-log.md#round-18--v5-at-a70dec9) alone saved **7.51%**
on that input. Across the three 4.36 samples the equal-weight mean
reduction was **22.83%** since release and **9.05%** this round.

| Warm sample | Diesis 1.1.0 | Round 17 | Round 18 | Saved this round | Saved since release |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,584,016 | 1,961,674,050 | 1,832,083,668 | 6.61% | 22.09% |
| 4.36 Mathlib 25k | 8,224,690,442 | 7,119,354,653 | 6,328,935,129 | 11.10% | 23.05% |
| 4.36 arithmetic | 2,494,323,672 | 2,111,783,484 | 1,912,170,620 | 9.45% | 23.34% |
| 4.38.0-rc1 Mathlib 25k | 9,206,163,373 | 7,952,874,823 | 7,409,926,074 | 6.83% | 19.51% |
| 4.38.0-rc1 Mathlib 100k | 48,557,191,893 | 42,728,435,157 | 39,521,117,853 | 7.51% | 18.61% |

The [fresh measurements](release-progress.csv) compare the published
tools, the Round 17 code at `a70dec9` and the accepted integration in
one campaign. Cachegrind 3.26.0 measured the second check with one
worker and tiering off. The 100k sample includes the 25k prefix and
was reserved for the final comparison. All three builds checked 98,117
and assumed three on that sample. Full Mathlib passed the correctness
replay. The Arena measures retired instructions over the entire file,
so these local counts cannot establish a new rank.

## Round 17 · combined V5 at `e8de3fb`

The combined build used **15.11% fewer guest instructions than 1.1.0**
on the equal-weight mean of the three 4.36 samples and **13.61% fewer**
on the 4.38 sample. The round alone saved 7.35% and 5.52% respectively.
Each column compares [measured counts](release-progress.csv) directly.

| Warm sample | Round 17 | Reduction from Round 16 | Reduction from 1.1.0 |
| --- | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 1,961,588,372 | 8.24% | 16.59% |
| 4.36 Mathlib 25k | 7,119,711,312 | 6.39% | 13.43% |
| 4.36 arithmetic | 2,112,047,895 | 7.42% | 15.32% |
| 4.38.0-rc1 Mathlib 25k | 7,952,841,977 | 5.52% | 13.61% |

The [competition](experiment-log.md#round-17--v5-at-26efea1) used a
separate run of the same Round 16 revision for screening. Here all three
builds ran on the same CPU per sample. Full Mathlib passed the local
correctness replay. Its retired instruction count remains unmeasured.

## Starting point for Round 17

The accepted V5 build at `26efea1c` used **8.39% fewer guest instructions**
than 1.1.0 on the equal-weight mean of the three 4.36 samples. The
independent 4.38 sample used **8.56% fewer**. The [paired runs](release-progress.csv)
used the same CPU per input, one worker, tiering off and Cachegrind 3.26.0
on the second check. Both builds accepted each input with matching counts.

| Warm sample | Diesis 1.1.0 | Round 16 V5 | Reduction |
| --- | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,659,575 | 2,137,766,902 | 9.10% |
| 4.36 Mathlib 25k | 8,224,612,711 | 7,605,419,234 | 7.53% |
| 4.36 arithmetic | 2,494,254,735 | 2,281,344,550 | 8.54% |
| 4.38.0-rc1 Mathlib 25k | 9,205,519,272 | 8,417,163,787 | 8.56% |

The meter used the DLLs and runtime configuration from the published
packages. Verify each package's SHA-256 before using it as a control.

| Package | SHA-256 |
| --- | --- |
| [Diesis](https://www.nuget.org/packages/Diesis/1.1.0) | `91567c0d3effa372f23eb7b1d85afaf29a84ad3478c6bfbf519693a0d637d125` |
| [Diesis.Lean.4.38.0-rc1](https://www.nuget.org/packages/Diesis.Lean.4.38.0-rc1/1.1.0) | `76bbed2c01d5cd270312dc70f64eae788a983c6129f2baeea19376029f25343d` |

## Current target on the 4.38.0-rc1 Arena

Track **292,585,874,888 retired instructions** independently of rank.
The [Arena run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50612305154)
for the code released in 1.1.0 measured **509,053,013,031** on full
Mathlib. Reaching the target from there takes another 216,467,138,143
instructions (42.52%). Keep the [earlier local measurement](arena-438/README.md)
and warm guest counts separate from official results.
Use `python3 scripts/arena-progress.py results.json` for that workload.
The old submission cannot read format 3.2.0, so keep the paired 4.36.0
comparisons below separate.

## Round 16 · combined V5 result at `43e22d4`

The [combined build](experiment-log.md#round-16--v5-at-88bdf06)
saved **1.10%** on the equal-weight mean of the three warm 4.36
samples against a fresh build of `88bdf06`. The cumulative column
compares the [measured counts](round-16.csv) directly with `79909545`.

| Sample | Round 15 control | Round 16 | Round saving | Since submission |
| --- | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,164,368,250 | 2,137,869,475 | 1.22% | 59.10% (2.45×) |
| 4.36 Mathlib 25k | 7,677,368,727 | 7,605,437,847 | 0.94% | 62.15% (2.64×) |
| 4.36 arithmetic | 2,307,768,654 | 2,281,630,891 | 1.13% | 66.94% (3.02×) |
| 4.38.0-rc1 Mathlib 25k | 8,512,991,569 | 8,416,484,623 | 1.13% | — |

The [Arena run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50612305154)
for `77386c2` recorded 509,053,013,031 retired instructions for full
Mathlib. The Round 16 full replay measured correctness only.

## Round 15 · combined V5 result at `be81747`

The [combined build](experiment-log.md#round-15--v5-at-77386c2) used
**7.36% fewer warm guest instructions** on average over the three
4.36 samples. The round control is a fresh build of `77386c2`.
Cumulative changes use the historical guest counts for `79909545`
from campaign `20261219o`. Each multiplier divides the original count
by the new count. The smaller count is better.

| Sample | Round 14 control | Round 15 | Round saving | Since submission |
| --- | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,623,408 | 2,164,705,101 | 7.95% | 58.59% (2.41×) |
| 4.36 Mathlib 25k | 8,224,556,144 | 7,677,413,730 | 6.65% | 61.79% (2.62×) |
| 4.36 arithmetic | 2,494,189,616 | 2,307,529,583 | 7.48% | 66.56% (2.99×) |
| 4.38.0-rc1 Mathlib 25k | 9,206,163,642 | 8,513,376,097 | 7.53% | — |

The [raw counts](round-15.csv) include the independent reader repair
and rejected combinations. These are sample measurements. The current
full Mathlib replay checked correctness only. The [Round 14 Arena
submission](https://github.com/leanprover/lean-kernel-arena/pull/507)
remains pinned to `77386c2`.

## Round 14 · final V5 result at `096d246`

Keeping the two inductive traversal improvements from [search 110](experiment-log.md#search-110--generated-recursors)
saved another 0.58%, 0.26%, 0.40% and 0.30% respectively over
`02d53a2`. All four profiles passed 2,384 V5 and 2,084 default
tests each. The three historical samples averaged 5.72% fewer guest
instructions this round.

| Sample | Warm guest instructions | Round saving | Since submission |
| --- | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 2,351,553,037 | 6.16% | 55.01% |
| 4.36 Mathlib 25k | 8,224,050,421 | 4.40% | 59.07% |
| 4.36 arithmetic | 2,494,444,069 | 6.58% | 63.86% |
| 4.38.0-rc1 Mathlib 25k | 9,205,692,091 | 3.84% | — |

## Round 14 · combined V5 result at `02d53a2`

The [experiment log](experiment-log.md#round-14--v5-at-cac2cb0)
records the controls and rejected combinations. Each row measures
the combined build on one worker after warm-up. Percentages compare
counts directly with the corresponding control.

| Sample | Submitted `79909545` | Before round 14 | Combined | Round saving | Since submission |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4.36 Mathlib 10k | 5,227,273,535 | 2,505,867,716 | 2,365,247,576 | 5.61% | 54.75% |
| 4.36 Mathlib 25k | 20,094,107,211 | 8,602,946,062 | 8,245,380,424 | 4.16% | 58.97% |
| 4.36 arithmetic | 6,901,362,301 | 2,670,218,692 | 2,504,340,747 | 6.21% | 63.71% |
| 4.38.0-rc1 Mathlib 25k | — | 9,572,819,939 | 9,233,828,646 | 3.54% | — |

The three 4.36 percentage savings average 5.33% this round. The
samples overlap and arithmetic is deliberately overrepresented.
These are Cachegrind guest instructions. The full 4.38 hardware
measurement above predates this change.

The 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1 suites passed with 2,080
tests per default build and 2,380 per V5 build. The combined V5
binaries matched all [465 recorded Arena inputs](arena-438/verdicts.tsv)
by SHA-256, exit status and checker counts. Full Mathlib checked
812,809 declarations and assumed four axioms with zero failures.

## Last paired measurement on 4.36.0

The opt-in V5 kernel at `40b71b86` used **51.19% less CPU time**
and finished **36.40% sooner** (1.572×) on full Mathlib than
submission `79909545`. Mean peak memory rose 16.04%. Full-file
retired instructions for this paired campaign remain unknown.

## Round 13 · Reusing occurrence results

Campaign `20261219o` compares the submission, V5 at `b14f020`
and the [occurrence memo](experiment-log.md#integrating-search-97).
All three Release builds rotated through CPUs 24–31, 32–39 and 40–47
with eight workers, 16 GiB and no swap. Each of the nine runs
checked 714,712 declarations, assumed four and recorded zero
failures or declines. See the [individual runs](submission-progress.csv).

| Full Mathlib mean | Submitted | Prior V5 | Combined | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 574.10 | 277.78 | 280.22 | −51.19% | +0.88% |
| Elapsed seconds | 100.06 | 60.85 | 63.64 | −36.40% | +4.60% |
| Reader seconds | 19.93 | 21.73 | 24.10 | +20.90% | +10.89% |
| Peak GiB | 5.13 | 5.84 | 5.96 | +16.04% | +2.05% |
| Fuel, millions | 515.57 | 290.27 | 290.19 | −43.71% | −0.03% |

The memo build took 4.60% longer than its predecessor on average.
It finished later in one rotation and earlier in two. Host load
varied, and the unchanged reader alone took 2.37 seconds longer
on average. These timings do not establish a full-file speedup
from the memo. Compare revisions within each campaign. A change
in the submission baseline can shift the cumulative percentage.

The table uses the same one-worker warm Cachegrind protocol and
reuses the measurements for the unchanged binaries from
`20261219n`. The small instruction savings repeated on all three
samples with both binaries measured again on different CPUs.

| Guest instructions | Submitted | Prior V5 | Combined | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,273,535 | 2,506,317,040 | 2,505,675,923 | −52.07% | −0.03% |
| 25k | 20,094,107,211 | 8,602,837,020 | 8,602,073,724 | −57.19% | −0.01% |
| Arithmetic | 6,901,362,301 | 2,670,421,221 | 2,669,931,925 | −61.31% | −0.02% |

## Round 13 · Recursor rules and field types

Campaign `20261219n` compares the submission, V5 at `14cfc44`
and the [recursor and field checks](experiment-log.md#integrating-search-97).
All three builds rotated across CPUs 24–31, 32–39 and 40–47. Each
used eight workers, 16 GiB and no swap. All nine full runs checked
714,712 declarations with four assumed and zero failures or declines.
Host load was high. The timing differences between the two V5 builds
were smaller than the variation across rotations.

| Full Mathlib mean | Submitted | Prior V5 | Combined | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 625.83 | 325.84 | 327.97 | −47.59% | +0.65% |
| Elapsed seconds | 118.68 | 77.41 | 77.86 | −34.40% | +0.57% |
| Reader seconds | 24.30 | 28.17 | 28.00 | +15.23% | −0.59% |
| Peak GiB | 5.15 | 5.97 | 5.81 | +12.79% | −2.67% |
| Fuel, millions | 515.03 | 290.02 | 289.95 | −43.70% | −0.02% |

For guest instructions the campaign reuses the submitted and prior
V5 counts from `20261219m` with the same binaries, inputs and
one-worker warm Cachegrind protocol. The 25k run of `b14f020` moved
from CPU 16 to 60 under load. No timing result uses that run.

| Guest instructions | Submitted | Prior V5 | Combined | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,273,535 | 2,507,270,175 | 2,506,317,040 | −52.05% | −0.04% |
| 25k | 20,094,107,211 | 8,805,710,693 | 8,602,837,020 | −57.19% | −2.30% |
| Arithmetic | 6,901,362,301 | 2,711,452,085 | 2,670,421,221 | −61.31% | −1.51% |

## Round 13 · Step checks, inductive scans and conversion

Campaign `20261219m` compares the submission, V5 at `8b11835` and
the [combined changes](experiment-log.md#combined-v5-changes-at-14cfc44).
Each build used eight workers with 16 GiB and no swap. In three
concurrent rotations each ran once on the even CPUs in 0–14, the
odd CPUs in 1–15 and the even CPUs in 16–30. All nine runs accepted
714,712 checked and four assumed declarations, with zero failures
or declines. The [raw results](submission-progress.csv) give the
hashes, CPU assignments and measurements.

| Full Mathlib mean | Submitted | Prior V5 | Combined | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 463.93 | 236.97 | 240.34 | −48.19% | +1.42% |
| Elapsed seconds | 77.57 | 51.37 | 51.11 | −34.11% | −0.51% |
| Reader seconds | 14.50 | 17.50 | 16.70 | +15.17% | −4.57% |
| Peak GiB | 5.08 | 5.94 | 5.90 | +16.07% | −0.70% |
| Fuel, millions | 515.41 | 290.33 | 290.27 | −43.68% | −0.02% |

Elapsed time ranged from 45.19 to 59.55 seconds for prior V5 and
45.72 to 59.13 seconds for the combined build. The CPU and elapsed
differences between them are too small to resolve. Compare builds
within the same campaign. The submission alone averaged 106.33
seconds in the preceding campaign and 77.57 here. Changes in that
baseline affect the cumulative percentages.

The same binaries ran on one worker with tiering off under Cachegrind.
These counts cover the warm second pass. The inputs overlap, so the
three percentages describe separate samples.

| Guest instructions | Submitted | Prior V5 | Combined | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,273,535 | 2,595,203,667 | 2,507,270,175 | −52.03% | −3.39% |
| 25k | 20,094,107,211 | 9,115,985,370 | 8,805,710,693 | −56.18% | −3.40% |
| Arithmetic | 6,901,362,301 | 2,805,395,709 | 2,711,452,085 | −60.71% | −3.35% |

Both passes matched verdicts and counts. The prior V5 column uses
a separate recount of the competition control. Its three counts
differ by less than 0.01% from those used in the search log.

## Round 12 · Names and abstraction

Campaign `20261219l` compares the submitted checker, V5 at `a2a581e`
and the [combined changes](experiment-log.md#names-and-abstraction).
The three Release builds ran concurrently for three rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 once each.
All nine runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 486.63 | 268.05 | 261.35 | −46.29% | −2.50% |
| Elapsed seconds | 106.33 | 73.61 | 73.73 | −30.66% | +0.15% |
| Reader seconds | 19.60 | 21.90 | 20.80 | +6.12% | −5.02% |
| Peak GiB | 5.19 | 5.92 | 5.83 | +12.41% | −1.55% |
| Fuel, millions | 514.82 | 290.07 | 290.09 | −43.65% | +0.01% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,203,601 | 2,631,978,456 | 2,595,139,771 | −50.35% | −1.40% |
| 25k | 20,094,258,254 | 9,293,810,626 | 9,116,879,205 | −54.63% | −1.90% |
| Arithmetic | 6,902,727,127 | 2,839,434,350 | 2,805,559,093 | −59.36% | −1.19% |

The full runs shared a host with builds, tests and profiling.
Three rounds give one observation per build on each CPU group.
Host load varied, so the timing changes are descriptive.
The instruction counts above are from uninstrumented checker builds
on the three samples. They establish a reduction in work there.
The default kernel selection is unchanged.

## Round 12 · Binding and value tables

Campaign `20261219k` compares the submitted checker, V5 at `f4d1441`
and the [combined changes](experiment-log.md#binding-and-value-tables).
The three Release builds ran concurrently for three rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 once each.
All nine runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 571.28 | 311.94 | 306.98 | −46.27% | −1.59% |
| Elapsed seconds | 122.20 | 84.72 | 84.14 | −31.15% | −0.68% |
| Reader seconds | 20.17 | 24.97 | 26.53 | +31.57% | +6.28% |
| Peak GiB | 5.08 | 5.92 | 6.06 | +19.43% | +2.45% |
| Fuel, millions | 515.14 | 291.37 | 290.12 | −43.68% | −0.43% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,203,601 | 2,674,579,647 | 2,631,978,456 | −49.65% | −1.59% |
| 25k | 20,094,258,254 | 9,459,778,842 | 9,293,810,626 | −53.75% | −1.75% |
| Arithmetic | 6,902,727,127 | 2,862,848,459 | 2,839,434,350 | −58.87% | −0.82% |

The full runs shared a host with builds, tests and profiling.
Three rounds give one observation per build on each CPU group.
Host load varied, so the timing changes are descriptive.
The instruction counts above are from uninstrumented checker builds
on the three samples. They establish a reduction in work there.
The default kernel selection is unchanged.

## Round 12 · Recovered optimizations

Campaign `20261219j` compares the submitted checker, V5 at `89bc57c`
and the [combined changes](experiment-log.md#revisiting-earlier-candidates).
The three Release builds ran concurrently for three rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 once each.
All nine runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 455.48 | 253.14 | 246.61 | −45.86% | −2.58% |
| Elapsed seconds | 107.19 | 70.65 | 70.15 | −34.55% | −0.71% |
| Reader seconds | 16.10 | 18.77 | 19.30 | +19.88% | +2.84% |
| Peak GiB | 5.08 | 5.75 | 5.97 | +17.41% | +3.79% |
| Fuel, millions | 514.91 | 302.62 | 291.40 | −43.41% | −3.71% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,203,601 | 2,713,363,464 | 2,674,579,647 | −48.83% | −1.43% |
| 25k | 20,094,258,254 | 9,953,628,100 | 9,459,778,842 | −52.92% | −4.96% |
| Arithmetic | 6,902,727,127 | 2,975,261,252 | 2,862,848,459 | −58.53% | −3.78% |

The full runs shared a host with builds, tests and profiling.
Three rounds give one observation per build on each CPU group.
The final build beat the prior V5 on CPU and elapsed time only in the
first round. Host load varied, so the timing changes are descriptive.
The instruction counts above are from uninstrumented checker builds
on the three samples. They establish a reduction in work there.
The default kernel selection is unchanged.

## Round 12 · Open lambda arguments

Campaign `20261219i` compares the submitted checker, V5 at `63ef557`
and the [argument checks](experiment-log.md#checking-open-lambda-arguments).
The three Release builds ran concurrently for three rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 once each.
All nine runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 425.07 | 238.54 | 231.45 | −45.55% | −2.97% |
| Elapsed seconds | 93.20 | 64.22 | 62.34 | −33.11% | −2.92% |
| Reader seconds | 15.83 | 18.27 | 18.57 | +17.26% | +1.64% |
| Peak GiB | 5.15 | 5.82 | 5.75 | +11.77% | −1.06% |
| Fuel, millions | 515.08 | 305.71 | 302.62 | −41.25% | −1.01% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Prior V5 | Final | vs submission | vs prior |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,203,601 | 2,758,836,739 | 2,713,363,464 | −48.09% | −1.65% |
| 25k | 20,094,258,254 | 10,189,484,508 | 9,953,628,100 | −50.47% | −2.31% |
| Arithmetic | 6,902,727,127 | 3,023,241,323 | 2,975,261,252 | −56.90% | −1.59% |

The full runs shared a host with builds, tests and profiling.
Three rounds give one observation per build on each CPU group.
Host load varied, so the timing changes are descriptive.
The instruction counts above are from uninstrumented checker builds
on the three samples. They establish a small reduction in work there.
The default kernel selection is unchanged.

## Round 12 · Open comparisons

Campaign `20261219h` compares the submitted checker, V5 at `2dda0b0`
and the [open comparison change](experiment-log.md#open-constant-comparisons--parent-entry).
The three Release builds ran concurrently for six rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 twice each.
All 18 runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Start of round | Final | vs submission | vs start |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 434.74 | 244.29 | 238.44 | −45.15% | −2.39% |
| Elapsed seconds | 78.69 | 56.94 | 55.94 | −28.91% | −1.75% |
| Reader seconds | 15.20 | 18.13 | 17.92 | +17.87% | −1.19% |
| Peak GiB | 5.13 | 5.78 | 5.79 | +12.79% | +0.21% |
| Fuel, millions | 515.37 | 305.89 | 305.91 | −40.64% | +0.01% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Start of round | Final | vs submission | vs start |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,203,601 | 2,772,622,069 | 2,758,836,739 | −47.22% | −0.50% |
| 25k | 20,094,258,254 | 10,246,634,938 | 10,189,484,508 | −49.29% | −0.56% |
| Arithmetic | 6,902,727,127 | 3,038,252,695 | 3,023,241,323 | −56.20% | −0.49% |

The full runs shared a host with builds, tests and profiling. CPU and
elapsed times varied by more than the change between V5 builds.
The new build used less CPU time in five of six rounds and finished
sooner in four. This leaves the size of any timing gain uncertain.
The instruction counts above are from uninstrumented checker builds
on the three samples. They establish a small reduction in work there.
The default kernel selection is unchanged.

## Round 11 · Compiler and kernel changes

Campaign `20261219g` compares the submitted checker, V5 at `09309f7`
and the [combined build](experiment-log.md#round-11-selection).
The three Release builds ran concurrently for six rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 twice each.
All 18 runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Start of round | Final | vs submission | vs start |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 393.00 | 221.74 | 216.27 | −44.97% | −2.46% |
| Elapsed seconds | 67.90 | 48.85 | 47.34 | −30.28% | −3.09% |
| Reader seconds | 14.10 | 16.50 | 16.30 | +15.60% | −1.21% |
| Peak GiB | 5.03 | 5.71 | 5.74 | +14.27% | +0.66% |
| Fuel, millions | 515.43 | 311.44 | 305.95 | −40.64% | −1.76% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Start of round | Final | vs submission | vs start |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,173,814 | 2,893,006,231 | 2,772,635,924 | −46.96% | −4.16% |
| 25k | 20,094,055,566 | 10,793,874,987 | 10,246,353,130 | −49.01% | −5.07% |
| Arithmetic | 6,900,994,723 | 3,205,970,644 | 3,038,233,100 | −55.97% | −5.23% |

The final build used less CPU and elapsed time than the round control
in four of six simultaneous runs. Comparing two-run means within each
CPU group, CPU savings ranged from 0.31% to 3.94%. Elapsed time fell
2.21% and 8.24% on the first two groups and rose 1.74% on the third.
These are small samples under varying host load. Use the last column
for this round's change. The default kernel selection is unchanged.

## Round 10 · Case reduction and inductive checking

Campaign `20261219f` compares the submitted checker, V5 at `ef73ac0`
and the [combined build](experiment-log.md#round-10-selection).
The three Release builds ran concurrently for six rounds. Each used
eight workers, 16 GiB and no swap. The builds rotated through even
CPUs on 0–14, odd CPUs on 1–15 and even CPUs on 16–30 twice each.
All 18 runs accepted the same full export with 714,712 checked, four
assumed and zero failures or declines. The [raw measurements](submission-progress.csv)
include the assignments, hashes and individual results.

| Full Mathlib mean | Submitted | Start of round | Final | vs submission | vs start |
| --- | ---: | ---: | ---: | ---: | ---: |
| CPU seconds | 379.63 | 223.56 | 213.43 | −43.78% | −4.53% |
| Elapsed seconds | 63.69 | 48.15 | 46.00 | −27.78% | −4.47% |
| Reader seconds | 13.28 | 15.53 | 15.45 | +16.31% | −0.54% |
| Peak GiB | 5.10 | 5.64 | 5.73 | +12.28% | +1.56% |
| Fuel, millions | 515.56 | 317.36 | 311.45 | −39.59% | −1.86% |

One worker ran the same binaries under Cachegrind with tiering
disabled. Each count covers the warm second pass. These inputs
overlap. Their savings cannot be added or used to infer the Arena
score.

| Guest instructions | Submitted | Start of round | Final | vs submission | vs start |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5,227,145,290 | 3,161,351,000 | 2,893,419,081 | −44.65% | −8.48% |
| 25k | 20,094,132,729 | 12,017,143,717 | 10,795,653,395 | −46.27% | −10.16% |
| Arithmetic | 6,901,612,828 | 3,516,760,960 | 3,206,171,080 | −53.54% | −8.83% |

The prior campaign used different CPU assignments and host load.
Use the last column for the incremental change this round. The
default kernel selection is unchanged.

## V5 with shared application evaluation and capture keys

Campaign `20261219e` compared the [selected five changes](experiment-log.md#final-selection-for-opt-in-v5)
directly with submission `79909545`. Both Release builds ran together
with eight workers each, 16 GiB per build and no swap. They exchanged
even and odd CPUs on 16–31 after each pair. All eight full Mathlib
runs matched the reference counts, including 714,712 checked, four
assumed and zero failed or declined. V5 won all four pairs on CPU
and elapsed time. The [raw measurements](submission-progress.csv)
include the run order and CPU assignments.

| Full Mathlib mean | Submitted | V5 | Change |
| --- | ---: | ---: | ---: |
| CPU seconds | 405.40 | 237.63 | −41.38% |
| Elapsed seconds | 69.74 | 52.74 | −24.37% |
| Reader seconds | 14.50 | 17.53 | +20.86% |
| Peak GiB | 5.14 | 5.63 | +9.47% |
| Fuel, millions | 515.39 | 317.31 | −38.43% |

Fresh Cachegrind counts used the same binaries, one warm pass,
one worker and tiering disabled. The V5 counts reproduced the
selection measurements within 0.02% on every input.

| Guest instructions | Submitted | V5 | Change | Submitted / V5 |
| --- | ---: | ---: | ---: | ---: |
| 10k | 5,227,264,237 | 3,161,165,712 | −39.53% | 1.654× |
| 25k | 20,094,310,344 | 12,016,912,452 | −40.20% | 1.672× |
| Arithmetic | 6,902,334,531 | 3,516,481,862 | −49.05% | 1.963× |

The earlier V5 at `5e82472` and this build ran in a separate
[four-pair comparison](experiment-log.md#combining-the-first-five-entries).
They split the timing wins evenly. The incremental effect on full
Mathlib timing is inconclusive. The sample instruction reductions
of 2.65%, 3.48% and 2.69% against that V5 control provide the
evidence for adopting these changes. Compare within each campaign.
The difference between two campaigns' cumulative percentages
includes changes in host load.

The selected production sources matched the metered tree. After
adding the nested projection regression, Lean 4.36.0, 4.37.0 and
4.37.1 each passed 2,008 V5 tests and 1,956 default tests. The
V5 binary matched all 278 archived Arena verdicts and reports,
including the 98 required rejections. Build it with
`-p:DiesisV5=true`. The default kernel is unchanged.

## V5 and V4 on full Mathlib

Campaign `20261219d` compared fresh Release builds of the submission
`79909545`, V4 at `556ea86` and [V5](experiment-log.md#v5-demand-propagation-and-reduction-dispatch).
The V5 binaries were built before committing. Their source diff
matches the commit. Each round ran all three with eight workers
on disjoint CPU sets under 16 GiB per build with swap disabled.
Every build ran twice on each set. All 18 runs matched the archived
counts including 714,712 checked, four assumed and zero failed or
declined. The [raw rows](submission-progress.csv) contain each timing.

| Build | CPU seconds | CPU change | Elapsed seconds | Elapsed change | Peak GiB | Fuel, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Submitted | 391.267 | — | 66.197 | — | 5.13 | 515.54 |
| V4 | 244.025 | −37.63% | 51.943 | −21.53% | 5.73 | 318.68 |
| V5 | 236.165 | −39.64% | 50.678 | −23.44% | 5.73 | 318.73 |

V5 reduced mean CPU by 3.22% and elapsed time by 2.44% relative
to V4 with essentially unchanged memory. Fuel rose 0.015%. V5 used
less CPU and elapsed time in four of six rounds. The paired elapsed
changes ranged from −10.66% to +6.49%. Averaging the two observations
per build on each CPU set, V5 finished 0.785, 1.655 and 1.355 seconds
sooner on even CPUs 0–14, odd CPUs 1–15 and even CPUs 16–30 respectively.
This small incremental gain is sensitive to shared host load. The
replay, test suites and full-file diagnostic runs finished before the
rotation. Short experiments continued on the host.

### Guest instructions, billions

The samples each use one warm pass on one worker with tiering disabled
under Cachegrind. The last two columns compare V5 directly to each
control. Do not extrapolate the arithmetic sample to full Mathlib.

| Input | Submitted | V4 | V5 | vs submitted | vs V4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5.2271 | 3.3262 | 3.2475 | −37.87% | −2.37% |
| 25k | 20.0944 | 12.8443 | 12.4496 | −38.04% | −3.07% |
| Arithmetic | 6.9014 | 3.7113 | 3.6142 | −47.63% | −2.62% |

## V4 and V3 on full Mathlib

Campaign `20261219c` ran six rounds with three concurrent builds,
each on eight workers. We rotated the builds twice across even and
odd CPUs on 0–15 and even CPUs on 16–31. The tests and replay
finished before this rotation. All 18 runs matched the archived counts,
including 714,712 checked, four assumed and zero failed or declined.
The table shows means relative to a fresh build of `79909545`.

| Build | CPU seconds | CPU change | Elapsed seconds | Elapsed change | Peak GiB | Fuel, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Submitted | 387.722 | — | 65.580 | — | 5.06 | 515.43 |
| V3 | 244.958 | −36.82% | 51.660 | −21.23% | 5.57 | 318.69 |
| V4 | 241.917 | −37.61% | 51.080 | −22.11% | 5.74 | 318.66 |

Against V3 at `195328d`, [V4 shared calls and domain checks](experiment-log.md#v4-shared-calls-and-domain-checks)
changed mean CPU by −1.24%, elapsed by −1.12% and peak memory
by +2.90%. CPU fell in four of six pairs, ranging from −9.24% to +7.49%.
Elapsed time fell in four of six pairs, ranging from −9.22% to +7.66%.
Comparing the two runs per build on each CPU set, V4 averaged
0.085, 0.995 and 0.660 seconds less respectively. The builds shared
the host with other jobs, including a short-trial search. Variation
between runs makes the incremental difference uncertain.
Reader time averaged 15.88 seconds on V4 and 13.73 on the submission.
Compare builds within each campaign. The earlier campaign used a
different degree of concurrent load.

### Warm guest instructions on one worker

Each cell gives billions of guest instructions. The final columns
compare V4 directly with the submitted build and with V3. These
measure one warm pass per build with tiering disabled, so they exclude
startup and do not measure full-file retired instructions.

| Input | Submitted | V3 | V4 | V4 vs submitted | V4 vs V3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10k | 5.227 | 3.335 | 3.326 | −36.37% | −0.26% |
| 25k | 20.095 | 13.023 | 12.844 | −36.08% | −1.38% |
| Arithmetic | 6.902 | 3.728 | 3.711 | −46.23% | −0.45% |

A 4.5× reduction would require at most 295.52 billion retired
instructions. Even at that target, matching the recorded leader
would take another 2.93 billion. The measured samples do not establish
either target.

## Previous V3 campaign

On full Mathlib, opt-in V3 at `65d762f` used **34.40% less CPU time**
and finished **21.29% sooner** (1.270×) than the submitted
default at `79909545`. Peak memory rose 10.03%. The default build
used 25.33% less CPU time and finished 14.44% sooner.
Full-file retired instructions and a new Arena rank remain unmeasured.

### Full Mathlib on eight workers

Campaign `20261219b` rotated four builds across four CPU sets. All 16
runs matched the published counts, including 714,712 checked, four
assumed, zero failed and zero declined. Each row shows the mean of
four complete runs. Changes are relative to the submitted default.

| Build | CPU seconds | CPU change | Elapsed seconds | Elapsed change | Peak GiB | Fuel, millions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Submitted default | 508.915 | — | 88.977 | — | 5.12 | 515.31 |
| Current default | 380.030 | −25.33% | 76.132 | −14.44% | 6.01 | 369.50 |
| Previous V3 | 348.978 | −31.43% | 74.853 | −15.87% | 5.70 | 321.33 |
| Current V3 | 333.827 | −34.40% | 70.035 | −21.29% | 5.63 | 318.71 |

Current V3 versus the submission ranged from −35.83% to −32.22% CPU
and −22.04% to −20.02% elapsed within individual rounds. Reader time
averaged 19.22 seconds versus 15.97 for the submission.
The host was shared. Use within-campaign comparisons for timing.

**Incremental effect of [batching binders](experiment-log.md#evaluating-a-result-once-across-multiple-binders)**
against previous V3 in this campaign was −4.34% CPU,
−6.44% elapsed and −0.81% fuel. Classic substitution
visits fell from 74.35 million to 48.61 million.
The paired CPU changes ranged from −11.70% to +2.09%, and elapsed
changes from −14.17% to +0.80%. The new build finished sooner in
three of four pairs. The incremental effect varied with host load.

### Warm guest instructions

Billions per measured pass in campaign `20261219b`. Parentheses show
the cumulative change against the submitted default. The last column
isolates the latest change against previous V3.

| Input | Submitted | Current default | Previous V3 | Current V3 | V3 vs previous |
| --- | ---: | ---: | ---: | ---: | ---: |
| First 10k | 5.2272 | 3.6316 (−30.53%) | 3.4978 (−33.08%) | 3.3348 (−36.20%) | −4.66% |
| First 25k | 20.0944 | 14.1805 (−29.43%) | 13.3992 (−33.32%) | 13.0236 (−35.19%) | −2.80% |
| Selected arithmetic | 6.9012 | 5.0735 (−26.48%) | 3.8485 (−44.23%) | 3.7281 (−45.98%) | −3.13% |

## Earlier comparisons

In the first campaign (`20261219`), V3 at `17b3a53` used 33.30% less
CPU time and finished 14.36% sooner than its fresh submission control.
The corresponding 10k and 25k instruction reductions were 33.08% and
33.32%. The same kernel source is the previous V3 control in the
second campaign. The first campaign also included V3 at `1eb4000`,
the baseline for the [two-pair comparison](experiment-log.md#confirmation-of-the-two-v3-changes).
The 9.36% incremental elapsed reduction from those two pairs did
not repeat across four rotations. CPU fell 1.93% and fuel fell 8.82%
while elapsed rose 0.13%. Both campaigns remain in the raw data.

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

* **Current default** uses the ordinary Release build at `65d762f`.
* **Previous V3** enables `-p:DiesisV3=true` at `ef7c562`, including
  checked-prefix reuse and closed Boolean reduction.
* **Current V3** enables the same flag at `65d762f`. Both current builds
  batch inductive binders. Only V3 uses the stored argument spine to
  compute constant application types. Unmerged trials are excluded.

## Reproducing and extending the tracker

The [release measurements](release-progress.csv) retain the full
revision, configuration, input hash, worker count, run, CPU assignment
and verdict counts. Run the following from the repository root.

```sh
python3 -B scripts/submission-progress.py --summary
python3 -B scripts/submission-progress.py
python3 -B scripts/submission-progress.py --previous --summary
python3 -B scripts/submission-progress.py --historical --summary
python3 -B scripts/test_submission_progress.py
```

Use `--summary` for a row per build and campaign. Omit it to see raw
means and ratios. Missing measurements display as a dash. Use
`--previous` for the [1.1.0 campaigns](release-progress.csv) and
`--historical` for the [original campaigns](submission-progress.csv)
against `79909545`.

For a new comparison, give the batch a new campaign id. Add one row
per run for the released package (`41071dcf`, kernel `nuget-1.2.0`)
and each measured build. Pair rows
by run id within each input, measurement method and worker count.
Use the same SDK, runtime, input bytes and machine within a batch.
Record a new input name if its bytes change. Save raw numbers and
leave unrelated metrics empty. The script rejects changed hashes or
counts, unsuccessful checks, mixed metrics and missing controls.
It accepts an alternative CSV path to validate new rows before adding
them. After each accepted improvement, report the cumulative change
against Diesis 1.1.0 and the incremental change against the previous
build. Identify the enabled kernel and label pending full-file results.
Keep experimental changes out of the cumulative totals.

For each metric the change is `100 × (mean(current) / mean(baseline) − 1)`.
The ratio is `mean(baseline) / mean(current)`. A negative change and
a ratio above one indicate a lower measurement. Only the elapsed ratio
is the end-to-end speedup. CPU means user plus system time. Peak memory
is the mean of per-process maximum resident sizes. Reader time comes
from the checker's own timer. It is included in elapsed time. Fuel is
a checker work counter whose charges can change across revisions.

### 19 December 2026 protocol

Publish each source tree with SDK 11.0.100 and `dotnet publish
src/Diesis.Cli -c Release -o OUT`, adding `-p:DiesisV3=true` or `-p:DiesisV4=true` where
indicated. The full input hash matched the published 6,326,141,213-byte
Lean 4.36.0 Mathlib export. Use the following native command with
`DOTNET_PROCESSOR_COUNT=8` and the normal tiered runtime configuration.

```sh
/usr/bin/time -f '%U %S %e %M %x' taskset -c "$cpus" dotnet "$out/diesis.dll" --check-export "$mathlib" --jobs 8
```

Each process had 16 GiB and no swap. In campaigns `20261219` and `20261219b`, four builds ran concurrently in
each round on disjoint physical CPUs. The four sets were even and odd
cores on each of the two NUMA nodes, CPUs 0–15 and 16–31. Each build
ran once on each set. This balances CPU placement. Concurrent jobs
share memory bandwidth and the host was also in use. In the first campaign,
a small meter build and sample preparation overlapped part of the
second round. The second campaign finished all meters before timing.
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
