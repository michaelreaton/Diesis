# Results in the Lean Kernel Arena

**Please update from any earlier version.** Up to 1.7.0, Diesis gives a wrong verdict on some tests that
the Arena added on 24 December 2026: it accepts four invalid files, three of which prove `False`.
See [what was wrong](changes.md#changes-in-171). 1.7.1 to 1.7.3 still accept some other invalid files made by
hand, which [1.7.4 refuses](changes.md#changes-in-174). 2.0.0 to 2.1.1 accept a proof of `False` from a large file made for it when several
workers check it, which [2.2.0 refuses](changes.md#changes-in-220). No test of the Arena is such a file.

<!-- the Arena: written by scripts/update-reports.py -->
**Diesis 2.3.0 placed 5th of 45** in the [2 January 2027 Arena results](https://github.com/leanprover/lean-kernel-arena/actions/runs/53223709733).
It gave the expected verdict on 504 of the 505 tests that have one: it accepted
all 268 valid files and rejected 236 of the 237 invalid ones. It declined one test from a version of Lean newer than 4.38.0-rc1.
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
seven. There was one decline and no timeout.

On [Mathlib](https://github.com/leanprover/lean-kernel-arena/actions/runs/53167043392/job/164645439625),
the kernel checked 812,809 declarations and admitted four axioms after
checking their types. It reported zero failures and zero budget declines.
<!-- end of the Arena -->

## What depends on the size of a file

The Arena runs `scripts/arena-check.sh`, which starts the same program with the same command for every file. `diesis --check-export FILE --jobs 8 --second off` checks a file with the same kernel and shares the work
in the same way, for everybody, if the first line of the file names the Lean version of that build. The Arena's command also takes some older and handmade first lines, and prints less. Without `--jobs` there is one worker,
and without `--second off` a second kernel checks a small file again, for at most ten seconds of processor time. The kernel's rules are the same for every file, too. But how the work is shared among eight workers, and how much each of them remembers, depends on the file. Everything that we know of:

| What | When | What it changes |
|---|---|---|
| The first thread checks the file alone | with at most 1,048,576 terms, until it has taken 131,072 steps or one second | A file that is finished within both is accepted or refused before there are workers |
| The workers start at once, types are admitted ahead of the checks that they rest on, and declarations that say the same are checked once | with more than 1,048,576 terms, and in a smaller file once the first thread has used up its share | The order of the checks, and which thread makes them |
| An admission ahead is given up and made again after the checks | after three seconds | The order |
| Declarations of related names are checked together | from 12.8 million terms on behind the last built-in | The order. A check that takes more than 1,048,576 steps is put off to the end, in the order of the file |
| This order is prepared while the file is registered | from 25.7 million terms on | Which thread prepares it |
| Terms of one shape get a common number, which the memories use as a key | from 524,288 terms on, if there is memory for it and the processor has BMI2 and SSE4.2 | What is found again |
| Workers keep more before they begin with an empty memory | from about 16.8 million terms on with eight workers, by how much memory is free | What is found again. Larger tables are used from 1,048,576 terms on |

The first thread looks at its steps and at the time only between two declarations, so the last one that it begins can take longer. Where fewer declarations are ready to be checked than there are workers, the first thread checks
them, in a file of every size.

The reader can reject a malformed record before anything is checked, and a first line that it does not understand is declined. None of the above is asked before anything else is rejected: if the workers do not accept a file, one thread checks it again from the beginning, and only that run can reject. So what has to be shown is that the workers never
accept what one thread refuses. Why that is so is written in [the design notes](design.md#11-checking-on-several-threads). It is not proved.

**What we tried.** The wrong exports of the Arena are small: the longest has 87,709 lines, and a line has at most one term. So we put them into large right ones with [a program for that](../tools/Diesis.LargeFiles/README.md), each at the beginning,
in the middle and at the end, and ran the command of our entry. Beside each, at the same place, went a part of the same export that is right, which has to be accepted: as many of its lines as
the command accepts alone, as far as a search for the first wrong line finds them.

Measured on 1 January 2027 with the program that the Arena's command builds from commit `c47d285e`:

| The right file | Its terms | What went in | Wrong ones rejected | Right parts accepted |
|---|---:|---|---:|---:|
| 50 copies of `init-prelude` | 1,166,993 | 236 of the Arena's 237 wrong exports | 708 of 708 | 708 of 708 |
| 50 copies of the same for Lean 4.36.0 | 1,118,850 | 114 wrong exports of our own | 342 of 342 | 342 of 342 |
| 60 copies of `init-prelude` | 1,400,233 | 118 wrong exports of our own | 354 of 354 | 354 of 354 |
| The first 100,000 declarations of Mathlib | 13,409,849 | 4 of the Arena's wrong exports | 12 of 12 | 12 of 12 |
| 1,120 copies of `init-prelude` | 26,123,673 | 3 of the Arena's wrong exports | 9 of 9 | 9 of 9 |

One wrong export could not be put in: `renovation/169_byteArrayNotString` has a line that is no record of the format. Into the two largest files only a few went, because of the time that it takes.
Our entry says what was measured for the commit that it names.

The [experiment log](history/experiment-log.md#round-23-on-the-arena) compares
the 1.2.0 run with the estimate from the first 100,000 declarations.

For 2.3.0, the builds for Lean 4.36.0, 4.37.0 and 4.37.1 passed 10,779 tests each, and the build for
4.38.0-rc1 passed 10,819, with .NET SDK 11.0.100 on Linux.

The [earlier results](results.md) on Lean 4.36.0 cover eight libraries, with times and memory on
one thread and on eight, and how they moved from build to build.
