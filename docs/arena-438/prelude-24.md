# Cold startup on Init.Prelude

The [Diesis 1.2.0 Arena run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652)
used 3,923,833,545 retired instructions on Init.Prelude, or 654 ms of
virtual CPU time. It took 616 ms of wall time. The experiment below
measures local guest instructions from fresh processes.

## Reproduce the experiment

Build the normal managed Arena tools for Lean 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1
into `arena-bin/<profile>`. From the same checkout on Linux x64 with
the pinned SDK, NativeAOT prerequisites and a C compiler, run

```sh
bash scripts/arena-native.sh
bash scripts/test-arena-launcher.sh
DIESIS_ARENA_LATENCY=auto bash scripts/arena-check.sh "$IN"
```

The optional launcher picks the portable native checker for regular
files of at least 1 MiB and less than 16 MiB. Smaller and larger files
use the managed build. Unset the variable to use the original managed
path on every input. The explicit value `1` retains the separate
[Round 19 setup](init-19.md). Both builds must come from the same
source and use V5. Each run selects one checker, validates the format
and uses eight workers. A failure ends the run.

## Measurement

The export was 4,008,938 bytes with SHA-256
`7a146beac19250762fc384ef3327ae69b59101536e013eda55661f729db75619`.
Using the 1.2.0 checker sources, both builds verified 1,881 declarations
and assumed three axioms. The managed launcher used 3,955,498,114 guest
instructions, the automatic launcher 310,145,105, a 92.16% reduction.
Two earlier pairs using a shell size probe saved 91.46% on average.
A stubbed large-file launch took 2,178,611 instructions with the
released script and 2,138,941 with automatic selection. This isolates
the dispatch overhead. Full Init and Mathlib still run the managed DLL.

To reproduce a pair, set `IN` to the export and run this once in a
fresh directory for each mode, with an absolute `DIESIS_ARENA_BIN` and
`launcher` pointing to the corresponding script. Use a single available
logical CPU for both arms. Valgrind 3.26.0 with default scheduling
sometimes spends billions of instructions spinning in the collector.

```sh
DOTNET_PROCESSOR_COUNT=8 DOTNET_GCRegionRange=0x400000000 \
DIESIS_ARENA_LATENCY="$mode" taskset -c "$cpu" valgrind --tool=cachegrind \
  --fair-sched=yes --scheduling-quantum=10000 --smc-check=all \
  --aspace-minaddr=0x100000000 --trace-children=yes \
  --cachegrind-out-file=count.%p --log-file=vg.%p bash "$launcher" "$IN"
awk '/^summary:/{s+=$2} END{print s}' count.*
```

## Limits and checks

A wider policy preserved the exit codes of 481 local cases but slowed
two small, computation-heavy reductions. In particular the CPU time for
`unfold-before-literal` rose from 33.2 to 66.6 seconds. Keeping tiny
inputs managed avoids both regressions. A large reachability example
also stays managed. File size is a heuristic for startup cost, so other
inputs can behave differently.

For all 13 local cases inside the narrower band, both launchers returned
the expected exit code and matched the checked, assumed, failed and
budget counts. One alternating pair per input favored the native
launcher on wall time in all 13. Three fixtures used earlier revisions
of the Arena inputs. The Nix build and official Arena performance remain
unverified. These measurements have no effect on the Mathlib ranking.
