# Init latency in Round 19

On the [Arena snapshot](https://arena.lean-lang.org/results.json) at
`de6d958a` (2026-12-20 15:17 UTC), rpylean had the fastest correct
Init wall time at 0.920929 s. Lean-jl led by instructions at
15,195,410,888. Diesis `77386c28` used 2.126470 s and 35,929,608,102
instructions. The required reductions were 56.69% and 57.71% respectively.

## Cold processes

The local comparison used eight jobs on CPUs 24–31 of one Xeon Gold
6130 socket. Every process read the export anew. The file was already
in the OS page cache. The 18 validation runs rotate the order of three
arms. Each checked 67,871 declarations, assumed four and reported no
failures or budget stops. The release and plain native arms ran the CLI
directly. The latency arm includes the shell launcher. The table gives
arithmetic means over six runs each.

| Build | Wall s | CPU s | Read s | Peak KiB | Fuel, millions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Published Diesis 1.1.0 | 4.515 | 17.572 | 1.217 | 1,419,704 | 18.02 |
| Round 19 NativeAOT | 2.520 | 11.065 | 0.750 | 1,280,209 | 14.44 |
| Same binary with latency settings | 1.975 | 10.377 | 0.633 | 617,301 | 17.09 |

The latency mode took **56.26% less wall time than 1.1.0** and
**21.63% less than plain NativeAOT**. Median times were 4.495, 2.500
and 1.965 s. The two native arms use identical executable bytes.
Parallel decoding overlaps parsing with ordered insertion. Retaining
fewer terms per worker cuts memory usage at the cost of repeated checks.
The loader prints read time to tenths of a second.

Applying the measured time ratio to the published Diesis time gives
0.930 s. A host with different CPU, memory, scheduling and filesystem
behavior could change that ratio. This extrapolation cannot establish
a tie or a new ranking. A further 50% reduction from 1.975 s on this
machine would require 0.9875 s locally.

## How to reproduce the latency mode

Use the Linux x64 .NET 11 SDK pinned in the repository, the NativeAOT
toolchain (including clang and zlib development headers) and a CPU
supporting x86-64-v3. The scripts expect the native executable in the
per-profile publish directory. The managed mode remains the default.

```bash
set -eu
export DOTNET_PROCESSOR_COUNT=8
export DIESIS_ARENA_BIN="$(mktemp -d)"
for v in 4.36.0 4.38.0-rc1; do
    dotnet publish src/Diesis.Cli -c Release -r linux-x64 \
        -p:LeanVersion="$v" -p:DiesisV5=true -p:PackAsTool=false \
        -p:PublishAot=true -p:OptimizationPreference=Speed \
        -p:IlcInstructionSet=x86-64-v3 --disable-build-servers \
        --artifacts-path "$DIESIS_ARENA_BIN/build-$v" \
        -o "$DIESIS_ARENA_BIN/$v"
done
sha256sum "$IN"
DIESIS_ARENA_LATENCY=1 /usr/bin/time -v bash scripts/arena-check.sh "$IN"
```

The input was Lean 4.38.0-rc1 Init, SHA-256
`08ba5bcf28eed731b5861392c6e13b1a35f1ffef94d1f1872230b3f895636883`.
Use a fresh output directory to avoid confusing the managed apphost
with the native executable. The caller can still set
`DIESIS_FORK_RUN_TERMS` explicitly. The setting applies to every
Arena input and never selects behavior by filename or declaration.

## Experiment record

[All 122 process measurements](init-19.csv) include the initial JIT
screens and the independent final comparison. Compare arms within a
series. Host contention changed during the search. The first series
used CPUs 55–59 and 61–63, the next three used 27,26,3,24,29,7,5,31,
the next three used 24–31 and the follow-up used 24–27, 29–31 and 55.

- `release` is the published 1.1.0 tool. `r18` and `r19` are the
  managed builds at e119232 and 776585d. `notier` and `nopgo`
  disable tiering and tiered PGO individually on Round 19.
- `aot` uses NativeAOT at 776585d, `aotpar` also forces parallel
  decoding. `gc` raises the gen0 budget to 256 MiB, `gc2` requests
  two heaps and `workstation` requests workstation GC. `parwork`
  combines the latter with parallel decoding. `aotno` attempted a
  3 GiB no-GC region. Collections still occurred.
- `compact` and `small` request 262,144 aggregate run terms with
  parallel and sequential decoding respectively. The numeric suffix
  of `f` and `s` gives the per-worker term setting for parallel and
  sequential decoding. The sweep favored 131,072–524,288 with
  parallel decoding. The validation used the middle setting.
- `straight` and `quick` are the two native arms at 7e62b2c with
  the latency switch absent and enabled respectively. Both Arena
  profiles passed 2,689 V5 tests each. Both the plain native experiment
  and the final latency mode matched the 465 pinned replay results,
  including full Mathlib. In single full replays Mathlib fuel rose from
  224,735,294 to 247,246,294. The mode remains optional because Arena
  also scores instructions and this setting can increase total work.

## Whole-process instructions

One cold Cachegrind run per arm counted the CLI from startup to exit.
Each ran eight jobs on one pinned logical CPU under Valgrind 3.26.0.
These counts include runtime work. Cachegrind serializes the threads
and can overcount repeated string operations. Timer behavior and waiting
threads differ from native execution. The counts are local estimates of
work, separate from the elapsed measurements above.

| Build | Guest instructions | Change from release |
| --- | ---: | ---: |
| Diesis 1.1.0 | 36,234,261,801 | — |
| Round 19 managed | 34,328,128,811 | −5.26% |
| Round 19 NativeAOT | 20,520,941,251 | −43.37% |
| Round 19 latency mode | 25,163,715,695 | −30.55% |

The fastest wall time cost 22.62% more guest instructions than plain
NativeAOT. For an instruction target, measure plain NativeAOT first.
The two versions have different CPU and memory tradeoffs. Neither local
count proves an improvement over the Arena leader.

### What increased instruction cost

The [exclusive counts by component](init-profile-19.csv) group native
symbols by assembly and method name. Inlined work stays in its caller.
Loading went from 2.005 to 4.418 billion instructions. This accounts
for 52.0% of the 4.643 billion extra instructions in latency mode.
Even making loading free would save only 9.77% of the plain native
count. The next large target is application inference and the values
it asks the checker to construct. The inference methods alone account
for 11.69%, with another 5.29% in closure verification and 11.81%
in value storage. Those shares cannot by themselves deliver a further
50% reduction.

### Follow-up under contention

The final 18 runs compared the same latency switch with the late
`store148` interning change at `717f474` (arm `store`). The six-run
means were 5.003 s for the
release, 2.568 s for latency mode at 7e62b2c and 2.462 s for
`store148`. The last arm saved 50.80% versus release. Its mean
read time alone fell by 0.183 s against 7e62b2c despite the reader
source being unchanged, more than the entire 0.107 s wall difference.
Treat the difference between the two native builds as inconclusive.
The follow-up also shows why a cross-host ranking extrapolation from
one timing series is fragile.
