# Mathlib on Lean 4.38.0-rc1

## Prepare the next submission

Include a top-level `version` string in Arena's `checkers/diesis.yaml`.
Use the Diesis package version for the submitted source. Lean versions,
the V5 kernel name and the .NET SDK version identify different things.
For Diesis 1.3.2, use `version: "1.3.2"`.

Use the Arena Python environment with PyYAML. Set `LKA` to its checkout,
`REV` to the reviewed Diesis commit and `VERSION` to the intended Diesis
version. Run these commands from Diesis.

```sh
declaration="$LKA/checkers/diesis.yaml"
candidate="$(mktemp -d)/diesis.yaml"
python3 scripts/arena-declaration.py "$declaration" --revision "$REV" --version "$VERSION" --update-profiles --output "$candidate"
diff -u "$declaration" "$candidate"
```

Review the diff and apply the changes in the submission branch.
The generator reads the CLI project at the exact commit and stops if
its version differs. With `--update-profiles` it also updates the known
publish loop and its description. Lean 4.37.0 exports such as `con-leche`
share format 3.1 with Lean 4.36.0 and need their own kernel. The run command
stays unchanged. Before submitting, check the actual declaration and run
Arena's schema checks.

```sh
python3 scripts/arena-declaration.py "$declaration" --revision "$REV" --version "$VERSION" --update-profiles
```

After scoring, confirm that the Diesis entry in
[results.json](https://arena.lean-lang.org/results.json) has the same
`version` and `rev`. The local commands do not submit anything.

## Historical target

**Target roughly 293 billion retired instructions.** The previous round's
[lean-jl result](../performance.md#full-mathlib) was 292,585,874,888.
V5 took **534,076,667,851** locally on the new export. Reaching the target
requires removing 241,490,792,963 instructions (45.22%, a 1.825× speedup).
The exports differ. This is an absolute engineering goal across rounds.
Use the new SHA-256 below for future comparisons with this run.

## Evidence

The [Arena snapshot](https://github.com/leanprover/lean-kernel-arena/actions/runs/50562990864)
at 2026-12-20 02:01:04 UTC had nine entries. All 465 local input hashes
matched [results.json](https://arena.lean-lang.org/results.json).
[Every required verdict matched](verdicts.tsv), with 258 accepts and
196 rejects. All 11 undecided cases finished, four accepted and seven
rejected. There were no declines, crashes or timeouts.

Inserting the local results into the snapshot with the Arena's
[statistics](https://github.com/leanprover/lean-kernel-arena/blob/b9da16e87de6b4e4763508e0c635a29c22e47608/lka.py#L2065-L2168)
and [ranking function](https://github.com/leanprover/lean-kernel-arena/blob/b9da16e87de6b4e4763508e0c635a29c22e47608/lka.py#L2775-L2800)
puts Diesis **second of ten**. Incorrect acceptances and rejections
come before Mathlib instructions, then declines break ties.
The field is smaller than the previous round's 50 entries. The Arena
has not scored this build, and CPU model, runtime and scheduling can
change instruction counts.

| Checker | Wrong accepts | Wrong rejects | Mathlib instructions | Declines including errors |
|---|---:|---:|---:|---:|
| nano-lean | 0 | 0 | 330,592,887,715 | 4 |
| Diesis V5, local | 0 | 0 | 534,076,667,851 | 0 |
| con-ron | 0 | 0 | 3,495,165,190,813 | 7 |

The full [Mathlib export](https://github.com/leanprover-community/mathlib4/tree/59eeb892afd065d2c2235b764388c2ea2f47e00b)
was 6,744,548,877 bytes with SHA-256
`69b9d2463f562f5aef126a74b64629fe55922370edccbbf00540c9c25a46c290`.
Two independent invocations accepted it. The measured run checked
812,809 declarations and 7,575 inductive types, admitted all 24 built-ins,
assumed four axioms and reported zero failures or budget declines.

[Hardware events](mathlib.perf.jsonl) were counted once on a Xeon Gold 6130
under Ubuntu 26.04.1 with .NET SDK 11.0.100. Only perf ran privileged.
It attached to the stopped launcher, enabled both events before exec
and inherited the unprivileged GNU time, Bash and checker processes and
threads. Counters ran 100% of the time. Task-clock was 301.695 s, compared
with 302.25 CPU seconds from GNU time. The run took 72.00 s wall time and
peaked at 6,627,252 KiB RSS. The Arena converts instructions at six billion
per second, giving 89.01 virtual seconds.

The measured binaries came from the working tree based on `d94ad51`.
The 4.38.0-rc1 kernel, loader and reference assemblies matched the final
V5 test build byte for byte. The CLI package description was updated
after measurement. The measured CLI SHA-256 was
`82184fcb7f1c81d15d791963bb930cdac0680065e562d8fd56caead152e6d44b`.

## Local Init comparison

The [Round 19 latency experiment](init-19.md) includes the opt-in
NativeAOT build, timings, instruction counts and the tradeoff between
wall time and total work. The managed invocation below is unchanged.

## Reproduce

Use Linux, the pinned SDK, and a checkout of
[Arena b9da16e8](https://github.com/leanprover/lean-kernel-arena/tree/b9da16e87de6b4e4763508e0c635a29c22e47608).
Run its `lka.py build-test` with the pinned toolchains to generate the
inputs under `_build/tests`. The downloadable small test archive alone
omits large inputs. Verify each SHA-256 before comparing verdicts.

From this repository with `LKA` set to that checkout, use a fresh output directory.

```bash
export DOTNET_PROCESSOR_COUNT=8
export DIESIS_ARENA_BIN="$(mktemp -d)"
for v in 4.36.0 4.37.0 4.37.1 4.38.0-rc1; do
    dotnet build src/Diesis.Cli -c Release -p:LeanVersion="$v" -p:DiesisV5=true \
        --artifacts-path "$DIESIS_ARENA_BIN/build-$v"
    ln -s "$DIESIS_ARENA_BIN/build-$v/bin/Diesis.Cli/release" "$DIESIS_ARENA_BIN/$v"
done
export IN="$LKA/_build/tests/mathlib.ndjson"
sha256sum "$IN"
perf stat -j -o "$DIESIS_ARENA_BIN/mathlib.perf.jsonl" -e task-clock -e instructions -- \
    /usr/bin/time -v bash scripts/arena-check.sh "$IN"
```

Use a host with access to hardware counters. The Arena run command is
`bash scripts/arena-check.sh "$IN"` with eight jobs. For format 3.1,
it selects 4.37.0 or 4.37.1 when the Lean header names that version and
4.36.0 otherwise. Format 3.2 uses 4.38.0-rc1 even for converted inputs
with older Lean metadata. Include all four builds in the Arena declaration. The selected
reader checks its header and never retries with another profile.
The isolated `--arena-export` command recognizes historical metadata
on converted examples. It cannot create manifests or invoke the gate.

To audit the recorded results, use the matching snapshot of `results.json`
(SHA-256 `c714ba93fd03e05b3e19607347c370ef1f15dadd5bd8cf5624e95d66554255bc`).

```bash
python3 scripts/arena-progress.py results.json
```

For a new measurement, pass `--verdicts PATH --perf PATH` with records
from the same build and round. The script checks the supplied hashes and
exit statuses against the suite, then reads the hardware count. It does
not run the checker or authenticate the measurement files.
