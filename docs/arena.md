# Results in the Lean Kernel Arena

**Please update from any earlier version.** Up to 1.7.0, Diesis gives a wrong verdict on some tests that
the Arena added on 24 December 2026: it accepts four invalid files, three of which prove `False`.
See [what was wrong](changes.md#changes-in-171). 1.7.1 to 1.7.3 still accept some other invalid files made by
hand, which [1.7.4 refuses](changes.md#changes-in-174). 2.0.0 to 2.1.1 accept a proof of `False` from a large file made for it when several
workers check it, which [2.2.0 refuses](changes.md#changes-in-220). No test of the Arena is such a file.

<!-- the Arena: written by scripts/update-reports.py -->
**Diesis 2.3.0 placed 5th of 45** in the [2 January 2027 Arena results](https://github.com/leanprover/lean-kernel-arena/actions/runs/53223709733).
It gave the expected verdict on 504 of the 505 tests that have one: it accepted
all 268 valid files and rejected 236 of the 237 invalid ones. It declined one test that comes from a newer Lean than 4.38.0-rc1, the version it reads.
It checked Mathlib on Lean 4.38.0-rc1 in **13.58 seconds** using eight workers.

## Published Mathlib results

[Diesis 2.1.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/52256461029/job/161600468103) used 83.25 billion retired instructions on Mathlib, took 13.32 seconds and needed 8.91 GiB.

| Rank | Checker | Wrong verdicts | Retired instructions | Wall time | CPU time | Peak RSS |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | [leaner](https://github.com/leanprover/lean-kernel-arena/actions/runs/52930826364/job/163873812532) | 0 | 33.44 billion | 13.05 s | 73.27 s | 13.97 GiB |
| 2 | [lojok](https://github.com/leanprover/lean-kernel-arena/actions/runs/52335685400/job/161866945580) | 0 | 63.97 billion | 24.42 s | 117.02 s | 6.76 GiB |
| 3 | [lean-meat](https://github.com/leanprover/lean-kernel-arena/actions/runs/51871863781/job/160371261903) | 0 | 66.63 billion | 54.96 s | 54.16 s | 13.53 GiB |
| 4 | [bee-lean](https://github.com/leanprover/lean-kernel-arena/actions/runs/51815458526/job/160190786555) | 0 | 73.98 billion | 65.27 s | 64.61 s | 10.90 GiB |
| 5 | [**Diesis 2.3.0**](https://github.com/leanprover/lean-kernel-arena/actions/runs/53167043392/job/164645439625) | 0 | **77.85 billion** | **13.58 s** | 58.89 s | 7.86 GiB |
| 6 | [doppio](https://github.com/leanprover/lean-kernel-arena/actions/runs/51665606787/job/159705844070) | 0 | 99.10 billion | 60.68 s | 59.77 s | 10.66 GiB |
| 36 | [Lean’s kernel](https://github.com/leanprover/lean-kernel-arena/actions/runs/50504251074/job/155834633679) | 0 | 7,244.98 billion | 649.23 s | 649.06 s | 5.73 GiB |

The table shows the first six places and Lean’s own kernel. The
[live leaderboard](https://arena.lean-lang.org/) ranks checkers by
wrongly accepted proofs, then by wrongly rejected ones, then by Mathlib
instructions. It converts the count to virtual CPU time at six billion instructions per second.
By wall time on Mathlib, Diesis is 11th among those without a wrong verdict, and
[pluplu](https://github.com/leanprover/lean-kernel-arena/actions/runs/53063831643/job/164315546785) is first, with 3.33 seconds.

## Diesis 2.3.0 by workload

These [eight-worker measurements](https://github.com/leanprover/lean-kernel-arena/actions/runs/53167043392/job/164645439625)
include process startup. Wall time measures how long each check took.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 114,888,891 | 19 ms | 114 ms | 71.8 MiB |
| Init | 5,456,892,650 | 0.91 s | 0.92 s | 1.90 GiB |
| Mathlib | 77,849,479,830 | 12.97 s | 13.58 s | 7.86 GiB |

## Measured results

**Diesis 2.3.0** accepted all 268 valid inputs and rejected 236 of the 237 invalid
ones in the [published Arena results](https://arena.lean-lang.org/results.json).
Of the 12 cases where either verdict is allowed, it accepted five and rejected
seven. There was one decline, and no timeout.

On [Mathlib](https://github.com/leanprover/lean-kernel-arena/actions/runs/53167043392/job/164645439625),
the kernel checked 812,809 declarations and admitted four axioms after
checking their types. It reported zero failures and zero budget declines.
<!-- end of the Arena -->

The [experiment log](history/experiment-log.md#round-23-on-the-arena) compares
the 1.2.0 run with the estimate from the first 100,000 declarations.

For 2.3.0, the builds for Lean 4.36.0, 4.37.0 and 4.37.1 passed 10,779 tests each, and the build for
4.38.0-rc1 passed 10,819, with .NET SDK 11.0.100 on Linux.

The [earlier results](results.md) on Lean 4.36.0 cover eight libraries, with times and memory on
one thread and on eight, and how they moved from build to build.
