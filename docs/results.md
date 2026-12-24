# Results on Lean 4.36.0

The [README](../README.md#measured-results) has the current results.

## Historical results on Lean 4.36.0

The [18 December comparison](https://github.com/michaelreaton/Diesis/blob/41071dcf59e0c18adb3100787b0e6b77a197bb4b/README.md#lean-kernel-arena-benchmarks)
covers the previous 50-checker round, including Tenet. It used a different
Mathlib export.

The historical local runs below began on 11 and 12 December 2026 on Linux x86-64 with .NET
SDK 11.0.100, on a shared machine whose load average varied between 20 and 250.
Inputs are exports of Lean 4.36.0 libraries made with `lean4export` 3.1.0, built with the Lean
Kernel Arena's own tooling and byte-identical to the exports the Arena publishes. The kernel
measured is commit `27e5565`, on one thread, unless a line says otherwise; the pinned runs of
12 to 15 December are of `2649334`, `024ca3c`, `2847a38`, `a82d078` and `43bb722`, as each line says.
Every result before `43bb722` is of the older implementation alone. The record of how the numbers moved
during the week, and why, is in [docs/performance.md](performance.md) and
[docs/findings.md](findings.md).

- At `a89c049`, all 1,787 unit tests passed. The kernel and the reference checker
  agreed on about 5,800 seeded random terms and on a run 20 times that size.
- At `a89c049` on 17 December, all 270 small tests ran under the Arena harness with
  `--jobs 8` and each test's own time limit. All 240 required answers were correct and all
  30 corner cases finished. The inputs matched the Arena's SHA-256 hashes.
- Earlier builds timed out on `corner-cases/eta-struct-major-no-whnf` and
  `corner-cases/eta-struct-major-and-no-whnf`. Both now accept in under a second here.
  A constant branch of a structure recursor can ignore a major premise that has no weak
  head normal form. The [reduction rule](design.md#3-the-checker) explains when this
  is permitted. Lean 4.36 times out on both.
- Diesis accepts `corner-cases/imax-nested-absorption` and `corner-cases/imax-right-successor`
  where Lean 4.36 rejects them. Both outcomes are allowed (see Universe levels below).
- All eight libraries passed at `43bb722`. At `a89c049` the same harness also accepted
  `init`, `std`, `reachability`, `cedar`, `cslib`, `con-leche` and `mathlib`. The Mathlib run on
  eight pinned CPUs took 118 seconds under a 16 GiB limit (5.2 GiB peak for the run).
  The Arena ranks Mathlib by instruction count. This local elapsed time cannot give a rank.

**Libraries.** Every one is accepted with 0 failures and 0 undecided declarations, and every
exported recursor is identical or definitionally equal to the one Diesis derives. The eight were
checked at the same time, one process each, while the load average fell from about 150 to 87.

| Library | Declarations checked | Wall clock here | Peak memory | Arena's limit | Lean's kernel on the Arena |
|---|---|---|---|---|---|
| `reachability` | 4,225 | 62 s | 0.6 GiB | 220 s | 36 s |
| `init` | 57,938 | 95 s | 0.4 GiB | 370 s | 49 s |
| `std` | 100,096 | 156 s | 0.6 GiB | 600 s | 140 s |
| `con-leche` | 36,275 | 199 s | 0.8 GiB | 920 s | 177 s |
| `cedar` | 144,089 | 182 s | 0.9 GiB | 640 s | 97 s |
| `cslib` | 397,608 | 904 s | 1.9 GiB | 1,600 s | 529 s |
| `navier-stokes-euler` | 124,851 | 995 s | 1.3 GiB | 1,840 s | 1,006 s |
| `mathlib` | 714,712 | 3,667 s | 6.3 GiB | 4,120 s | 3,029 s |

Each finished inside the Arena's limit here. That is not a measurement of the Arena's runner:
Lean's own kernel, timed on this machine on six of these libraries, was between 1.3 and 2.5 times
slower than its published Arena time. `mathlib` leaves the least room.

Most of these times are longer than the ones measured at `b75b20b` earlier the same day (39, 68,
111, 139, 141, 618, 1,044 and 2,787 seconds), when the load average was between 23 and 49. The
kernel did not get slower. Run side by side on 8 pinned cores each, the last round of speed work
(`d7814f9`) used less processor time than `b75b20b` on every library but `reachability`, which
was unchanged: 11 to 14% less on six of them, 41% less on `navier-stokes-euler`, and 12% less on
`mathlib` in two pairs with the sides swapped (3,816 against 3,341 seconds and 4,120 against
3,613). Its peak memory on `mathlib` was about 6% higher.
At `2e000c7`, before the speed work, `mathlib` took 6,423 seconds here and `cslib` and
`navier-stokes-euler` exceeded their limits when the machine was at its busiest.

**Libraries at `024ca3c`, pinned.** On 13 December 2026, at a load average between 108 and 123.
Each run was confined with `taskset` before the runtime started, to one processor for one thread
and to eight for `--jobs 8`; `mathlib` also ran under a 16 GB limit. Every run is accepted with
the same counts as at `27e5565`. The processors were not ours alone, so the wall clock includes
waiting for other work and the processor time is the steadier figure.

| Library | One thread, one processor: wall / CPU | Eight threads, eight processors: wall / CPU | Peak memory, one / eight |
|---|---|---|---|
| `reachability` | 40 s / 27 s | 28 s / 32 s | 0.3 / 0.3 GiB |
| `init` | 72 s / 49 s | 33 s / 55 s | 0.4 / 0.5 GiB |
| `std` | 107 s / 71 s | 44 s / 80 s | 0.6 / 0.7 GiB |
| `con-leche` | 122 s / 79 s | 55 s / 88 s | 0.8 / 0.9 GiB |
| `cedar` | 148 s / 98 s | 58 s / 115 s | 0.8 / 1.0 GiB |
| `cslib` | 453 s / 308 s | 172 s / 362 s | 2.4 / 2.0 GiB |
| `navier-stokes-euler` | 252 s / 174 s | 138 s / 232 s | 1.9 / 1.3 GiB |
| `mathlib` | 1,440 s / 912 s | 465 s / 1,083 s | 6.0 / 5.2 GiB |

The one-processor `mathlib` run spent 306 seconds reading the file on a processor it shared; the
eight-thread run read it in 109. Beside these, `init` at `27e5565` on one processor took 137 and
134 seconds (92 and 93 seconds of processor time), against 72 and 73 seconds (49 and 48) at
`024ca3c` on the same two processors with the sides exchanged.

The speed work's own pinned runs of `mathlib` on the same day
([docs/performance.md](performance.md), last section): `27e5565`'s kernel on one processor
4,025 seconds (3,433 of processor time); `024ca3c` on one processor 1,011 and 1,202 seconds (893
and 923); on eight processors with eight threads 450 and 384 seconds, where `27e5565`'s kernel on
one thread on the same eight processors took 3,900; on sixteen with sixteen threads 378 seconds.
At `2649334`, before the closure machine and the lazy type checks, one processor took 1,414 to
1,654 seconds in four runs. Reading the file, 85 to 306 seconds in these runs, is done on one
thread in every shape.

At `2847a38` (memo tables and node blocks kept between runs of declarations, and the collector
settings below) every library and `mathlib` were checked again here, on one thread and on eight,
and accepted with the same counts. The load average was above 580 during that check, so no time
from it is quoted. The speed work's pinned pairs for those changes, on a host as loaded: `mathlib`
on eight threads 364, 317, 348 and 280 seconds before and 329, 318, 323 and 272 after, and on one
thread a peak memory of 5.2 GiB where it was 6.7. The driver now runs the .NET server collector
without dynamic adaptation and with a young generation of 32 MB a heap; on eight threads the
small libraries use more memory for it (`cslib` 2.1 to 2.4 GiB in the speed work's runs).

At `a82d078` (arguments that are proofs left out of argument comparisons, and for a check on
several threads the file's lines decoded on a second thread) every library and `mathlib` were
checked again here on 14 December, on one thread and on eight, and accepted with the same counts;
`init` and `cslib` also with `DIESIS_PROOF_ARGUMENTS=0`. `mathlib` was run as pairs of `2847a38`
and `a82d078` started together on separate processors and then exchanged, with a load average of
87 to 127. On one processor: 1,096 and 1,083 seconds (850 and 846 of processor time) before, 976
and 1,020 (762 and 776) after, with a peak of 5.1 GiB either way. On eight processors with eight
threads: 553 and 428 seconds (1,074 and 976) before, 540 and 391 (975 and 901) after, with a peak
of 5.2 GiB before and 5.4 to 5.5 after. That is about a tenth less processor time. On `mathlib`
1,076,029 pairs of differing arguments were left uncompared. The speed work's own pairs on the
same day: eight threads 220 and 225 seconds before, 182 and 200 after; one processor 849 and 859
before, 756 and 784 after.

At `43bb722` (the value kernel as the default, a single-pass reader that decodes on the spare
threads of a check on several, and the corrections its reviews asked for) every library and
`mathlib` were checked again here on 15 December, on one thread and on eight, and accepted with
the same counts; `mathlib` and `init` on one thread and `cslib` on eight also with
`DIESIS_VALUE_CHECKER=0`. `mathlib` was run as pairs of `a82d078` and `43bb722` started together
on separate processors and then exchanged, with a load average of 51 to 81. On one processor: 834
and 786 seconds (700 and 685 of processor time) before, 663 and 609 (557 and 546) after, with a
peak of 5.1 GiB before and 4.1 after. On eight processors with eight threads: 186 and 198 seconds
(831 and 830) before, 144 and 147 (616 and 614) after, with a peak of 5.5 to 5.7 GiB before and
5.0 to 5.2 after. That is a quarter less processor time on one processor and a third less on
eight threads. Two things are worse. `con-leche` is slower and larger on the value kernel: on
eight threads 40 seconds and 1.8 GiB against 28 and 1.2 at `a82d078`, on one processor 79 seconds
of processor time and 1.05 GiB against 76 and 0.79. And with `DIESIS_VALUE_CHECKER=0` the same
binary took 847 seconds (720) and 6.3 GiB for `mathlib` on one processor, more memory than
`a82d078` used.

Runs on several threads made before 12 December's correction were not confined: the restriction
asked for (`AllowedCPUs` on a user unit) does not take effect on this machine, so their threads
and the garbage collector were free to use all 64 processors. Their verdicts and counts stand;
their times are not quoted here.

On `init`, of 607 recursors 604 are the exact term the export states; on `mathlib`, 7,246 of
7,283. The others differ in one binder annotation inside a binder's type. The cause is in the
export: `lean4export` writes one shared term for terms that are equal up to binder names and
annotations ([docs/design.md](design.md#5-the-driver) has the detail).

**Mathlib** (revision `fc4f59e5`, the Arena's; 721,845 records). Accepted in every complete
run on 11 December 2026 from `2e000c7` on: at `2e000c7` (6,423 seconds, 7.7 GiB); at `54b6de0`
under a 16 GB limit (3,303 seconds, 6.2 GiB; the restriction to 8 CPUs asked for did not take
effect, see above); at `8ee409a` alongside the seven other
libraries (3,507 seconds, 5.8 GiB); at `1458ac9` on 8 pinned cores under a 16 GB limit, beside
`8ee409a` in the same shape at the same time (2,765 seconds against 2,987, and 6.1 GiB against
5.8); and at `b75b20b` alongside the seven other libraries (2,787 seconds, of which 152 were
reading the file and 2,634 checking; 2,782 seconds of CPU; 5.8 GiB); and at `27e5565` alongside
the seven other libraries at a load average near 150 (3,667 seconds, of which 268 were reading
the file; 3,435 seconds of CPU; 6.3 GiB); and at `024ca3c`, pinned, on one processor (1,440 seconds; 912 of CPU; 6.0 GiB) and on eight
with eight threads (465 seconds, of which 109 were reading the file; 1,083 of CPU; 5.2 GiB), both
under a 16 GB limit.
Each checked 714,712
definitions, theorems and opaque constants, 4 axioms and 7,162 inductive declarations, with 0
failures and 0 undecided. The slowest declaration, `AlgebraicGeometry.Proj.awayι_comp_map`, took
47 seconds at `b75b20b` and 104 at `27e5565` under the heavier load. Runs earlier in the same
week were rejected: until `2e000c7` the checks on inductive types refused valid declarations whose
indices sit behind a definition (43 root failures at `b34260c`).

**Native build.** `scripts/aot-differential.ps1` compares the ordinary build with a NativeAOT
build. Over the Arena's 269 small inputs at `2e080d0` the two agreed on all 266 that finished
within 180 seconds. It has not been run over a library.
