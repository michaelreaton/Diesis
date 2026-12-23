# A short feedback loop for V5 experiments

Use [trace-kernel.py](../scripts/trace-kernel.py) to find work to remove.
It counts where the kernel constructs values, spends steps and traverses
terms. It also separates comparison requests from calls past the conversion
cache. Use a small accepted export before running full Mathlib.

For an offline comparison of argument grouping strategies, see the
[optimization study](optimization-patterns.md#price-the-next-experiment-without-rebuilding).
It includes recorded 25k and 100k samples and a cost model for testing
which shapes and run lengths could justify a specialized path.

## Check the archive before paying for a build

[code-evidence.py](../scripts/code-evidence.py) reads the DLLs saved with
every measured trial. It names each method body, type and runtime option by
content, so trials can be compared by the code that ran. Patch names, source
hashes, slots and rounds do not have to match. Queries take seconds and
start no compiler, checker or Valgrind.

```sh
python3 -B scripts/code-evidence.py index "$work/evidence.json" "$archive" --skip '*/live-round.*'
python3 -B scripts/code-evidence.py show "$work/evidence.json" "$slot" --ref "$base"
python3 -B scripts/code-evidence.py show "$work/evidence.json" "$winner" --add "$other" "$base"
python3 -B scripts/code-evidence.py next "$work/evidence.json" "$winner"
python3 -B scripts/code-evidence.py check "$work/evidence.json"
```

* `index` verifies the runner, probe, raw count and both verdicts of every
  fresh trial. Run it again to add new archives. It keeps known paths as
  snapshots even after their scratch is deleted. Use a new slot per build
  and skip any directory that is still being written. If you reuse a path,
  create a fresh index before querying that build.
* `show` looks up a measured slot or a new `dotnet publish` folder. A match
  in recorded IL and runtime properties flags a possible duplicate. Check
  that the published build uses the same settings as the archived runner.
  For changed methods, the tool estimates the cost if the same edit was
  measured on another background.
  `--add NEW OLD` applies the change from OLD to NEW without building it.
  Repeat the option to stack edits. Edits that touch the same method are
  refused, because the merged method was never measured.
* `next` ranks unmeasured combinations with a forecast saving. It considers
  every pair of measured trials in both directions, including parts of
  losing bundles and removals from the starting build. A saving that turned
  into a cost on another input is marked and ranked last.
* `check` reports how far identical code differs between runs, first for the
  first two runs of each program and then for all of them. It also replays
  every forecast using only earlier measurements. Use `--exclude TEXT` on
  any query to hide runs by path. This also recalculates the error band
  without the hidden runs.

### See which short savings hold on the long sample

```sh
python3 -B scripts/code-evidence.py transfer "$work/evidence.json" --ref "$base"
python3 -B scripts/code-evidence.py transfer "$work/evidence.json" "$slot" "$other" --ref "$base"
python3 -B scripts/code-evidence.py transfer "$work/evidence.json"
```

The first form lists programs that beat the reference on either sample.
Use `--limit` to change the number displayed in each group. Programs measured on both show the two changes, the share of the
saving that was kept and any reversal. The rest appear under **Measure
next** with their saved runner, so a replay needs no build. The last form
shows the past record only.

The record pairs each program with the closest earlier one measured on both
samples and turns the pair so the short sample shows a saving. For a given
size it reports how many of the 20 most similar past savings held. These
are counts from related experiments and cannot give a probability. Use
`--inputs SHORT LONG` with input digest prefixes for another pair of samples.

### Compare a combination with its parts

```sh
python3 -B scripts/code-evidence.py interact "$work/evidence.json" "$both" --ref "$base" --part "$a" --part "$b"
python3 -B scripts/code-evidence.py interact "$work/evidence.json" "$both" --ref "$winner" --part "$a" "$base" --part "$b" "$base"
```

This adds the measured change of each part and compares the sum with the
real combination on every sample. Use `--part NEW OLD` for a part measured
against another build. The difference then includes how each part reacts to
the new background, which the report states. Without `--part` the tool
looks for measured builds on the reference whose exact code is contained in
the combination.

* The report names methods changed by several parts, methods that differ
  from their part, edits the combination left out and code in no part. In any
  of these cases, it prints a **Remainder** because the parts do not
  describe independent edits. Repeated copies of the same part are refused.
* An unmeasured part leaves the sum unknown. Missing runs are listed as a
  replay of a saved runner or a new build.
* `[2/11]` means that 2 of 11 programs with repeated runs varied by at least
  that percentage between their own runs. This uses every reading. On 100k,
  one program jumped by 0.69% with identical code and fuel. A difference
  combines several runs, so it has more chances to include such a jump.
  Repeat the saved runners listed under **Repeat first** before building.

`index --copies` also accepts runs marked `reused` if the original is not
indexed. It verifies the copy, records where it came from and never uses its
date in the forecast replay. `--exclude` matches the original path too.

Indexes made before this version count nullability annotations as code.
Adding one member can change them on a whole type. Old indexes still work
with their original rule. Build a fresh index to ignore the annotations.

A forecast assumes that an edit saves the same percentage on both
backgrounds. The band is the 90th percentile of absolute forecast error
divided by the measured **total** instructions. Even a small error can
reverse the ranking of close candidates. The tool withholds the band below
20 past forecasts and for stacked edits, where interactions can dominate.
Measure promising combinations and check correctness before accepting them.
Disjoint edits can still fail to compile or change behavior. The IL comparison
does not cover every metadata or static data change, JIT layout, CPU features
or environment variables outside the recorded settings.

## Start once

Use Linux, Python 3.12 or later and the repository's .NET SDK. Set
`mathlib` to the compact Mathlib export and unset any `DIESIS_*` overrides.
The default profile is 4.38.0-rc1. For an older input add `--lean 4.36.0`.
Use a new private directory outside the checkout for each independent session.

```sh
session="$(mktemp -d)/v5"
python3 scripts/trace-kernel.py "$mathlib" --session "$session" --prefix 25000 --top 5
```

This freezes the sample, source fingerprint, diagnostic binary and baseline
report in the session. The default source snapshot includes tracked and nonignored
untracked files in `src` and the root build configuration. Use
`--revision HEAD` for a committed control. The script instruments a copy
and runs one worker with tiering off. A shorter prefix can help with
common paths but may miss session resets or library-specific work.

## Test ideas without compiling

```sh
python3 scripts/trace-kernel.py --session "$session" --set RUN_TERMS=4194304,7340032 --label retention
python3 scripts/trace-kernel.py --session "$session" --set DIRECT_UNFOLD=0 --label closures
python3 scripts/trace-kernel.py --session "$session" --set EARLY_ARGUMENT_STEPS=0,256,4096 --label speculation
python3 scripts/trace-kernel.py --session "$session" --set PROOF_ARGUMENTS=0 --label proof-comparison
```

Each command verifies and runs the frozen DLL. A comma-separated list runs
one process per value. With no setting, it reruns the control. Source edits
do not affect these runs. The CLI reads the first, third and fourth settings
through their existing environment variables. `DIRECT_UNFOLD=0` uses
the previous closure path in the diagnostic copy of V5 at `f516add`.
That switch needs the direct unfolding path introduced in `37981d8`.
All switches leave the production binary untouched.

## Check a source edit

```sh
python3 scripts/trace-kernel.py --session "$session" --build --label my-idea --save "$session/idea.json"
```

Only `--build` asks an existing session to compile source. This reuses build
outputs for unchanged projects. Changes to the file set or project configuration
start a new build directory. A failed build stops the trial. The frozen control
remains available. Each comparison is against the same control, so combined
changes should be measured together. For a new control start a new session.
Session builds skip analyzers for speed. Run normal builds and tests before
accepting changes.

## Read the output

* **New values** shows the innermost instrumented method active at construction.
  A reduction on one row may reappear on another. Check the total first.
* **Exclusive work** shows each event once under the two nearest instrumented
  methods. `A>B` can include uninstrumented calls between A and B. `Other`
  covers the rest. Burns and traversals count calls to `Burn` and
  `CountTraverse` in the value checker. The CLI's fuel includes other work.
* **Application heads** groups constant applications by name and arity.
  Nonconstant heads group by kind. The number after `#` disambiguates names
  within the input. `open` counts nodes flagged open and `local_args` counts
  all-local arguments. `one_slot_only` means one argument slot in newly
  constructed applications and no `IsDefEq` operand use. Other consumers
  may still rely on that node.
* **Comparisons** counts distinct-id requests with an application on the left.
  `expanded` counts entries to `IsDefEqBody`. Of those, `same_head` requires
  identical head id and arity. `one_difference` and `last_only` progressively
  narrow that group using exact argument ids. A differing id can still
  represent a definitionally equal term.
* **Changes** rank by absolute change in the first column. Negative deltas
  save work. A removed path appears with zero current events. Look for
  large increases as well as decreases.

The [experiment log](experiment-log.md#where-the-97-million-values-come-from)
has a worked example. On 25k, disabling direct unfolding created 53,902
more lambdas under `Eval` but only 23,765 more nodes overall. The full
application comparison report also shows why ranking by uncached work
can change which head to investigate.

## Keep the evidence

`trials.jsonl` records trial labels, hashes, overrides, counts and elapsed
time including setup. Failed attempts are marked separately. `--save`
keeps all rows from a single run in a new file. Outside a session, use
`--save` and `--baseline` with the same export to compare isolated builds.
The tool checks input hashes, Lean profile, instrumentation and declaration
counts. Do not edit a session's files or share a writable session across
agents. Record the hypothesis, controls, tradeoffs and decision in the
[experiment log](experiment-log.md). Clean up private scratch after retaining
required evidence.

The instrumentation changes execution costs. Confirm promising changes with
[untraced measurements](performance.md) and update
[release progress](submission-progress.md) on acceptance. Use
`python3 -B scripts/test_trace_kernel.py` to test the reporter and cache guards.

To rank a saved trace or compare two saved traces without any build or
checker process, use the offline reader.

```sh
python3 scripts/trace-kernel.py --inspect "$session/control.json"
python3 scripts/trace-kernel.py --inspect "$session/idea.json" --baseline "$session/control.json"
```

## Test bundles and locate regressions

Start with a session as above. Use trusted patches and private output
directories. Patch trials execute the supplied build and checker code.
For several independent combinations, repeat `--bundle` or `--together`.

```sh
work="$(mktemp -d)"
python3 scripts/trace-batch.py run "$session" "$work/traces" --jobs 4 \
    --bundle memo.diff lookup.diff storage.diff --ablate \
    --together PROOF_ARGUMENTS=1 EARLY_ARGUMENT_STEPS=4096
python3 scripts/trace-batch.py focus "$session/control.json" "$work/traces" \
    --edge 'EvalNeutral>EvalRev' --edge 'EvalNeutral>Eval'
```

* `--ablate` tests the whole combination and each one-member omission.
  A positive change relative to the full combination means removing the
  member increased work **in this combination**. These effects interact.
  Never add the individual deltas to predict a bundle.
* Runtime settings use the frozen binary. Source patches apply in order
  to a private copy of the matching control. Each member must apply and
  change the source. Use `--revision REV` if the worktree has moved.
  Use `--patch a.diff --patch b.diff` for independent controls.
* Add `--reuse "$work/traces"` to a new batch with a different output
  directory. The tool checks the control, applies every patch and matches
  the resulting source. Reordering or splitting patches that produce the
  same source can reuse the trace. Settings run fresh.
* Read `results.jsonl` as jobs finish and `summary.json` for the sorted
  comparison. Each trial keeps a log. A failed trial makes the command
  exit nonzero and leaves the successful results available. `focus`
  reports displacement to other paths, including the largest increase.

### Check an idea offline

```sh
python3 scripts/trace-batch.py index "$session/control.json" "$work/edges.json"
python3 scripts/trace-batch.py estimate "$work/edges.json" \
    --edge 'EvalNeutral>EvalRev' --hit-rate 20 --saved 40 --cost 10
```

The example pays ten instructions on every call and saves forty per
hit, so it needs more than 25% hits. Replace the assumptions with your
own costs. Use `--candidate PATH` instead of `--hit-rate` for the
observed event reduction on a matching trace. This conditional estimate
misses work shifted to other edges, compiler changes and memory costs.

### Count instructions and explain both directions

Use a Linux x86-64 host with a C compiler, Valgrind and its development
headers. Tested with Valgrind 3.26.0 and .NET 11. For a local Valgrind
installation, supply `--valgrind PATH --include INCLUDE_DIRECTORY`
and set `VALGRIND_LIB` if needed. Keep the SDK, CPU features and runtime
environment fixed. These commands use one checker thread per trial.

```sh
python3 scripts/measure-batch.py "$session" "$work/traces" "$work/counts" --jobs 4
python3 scripts/trace-batch.py score "$work/counts"
python3 scripts/profile-batch.py run "$session" "$work/counts" "$work/profiles" --ids 004 005 --jobs 3
python3 scripts/profile-batch.py show "$work/profiles/004/diff.json" --match EvalNeutral
python3 scripts/profile-batch.py show "$work/profiles/004/diff.json" --against "$work/profiles/005/diff.json"
```

The measurement command builds the production V5 sources and counts the
second check in Cachegrind with tiering off. Both passes must agree with
the trace on fuel, verdict and declaration counts. Use `--ids` to select
successful trials by their displayed numbers. The control runs by default.
`DIRECT_UNFOLD` exists only in the diagnostic build and cannot be metered.
A warm guest count excludes startup and differs from Arena's retired
instructions. Cachegrind can count each iteration of repeated string
instructions.

Repeat on another sample and pass both measurement directories to
`score`. This joins applied source hashes and settings across samples
even when trial numbers differ. It marks mixed results, missing trials,
repeated inputs and cases where less fuel cost more instructions.
It ranks complete rows by their worst change. Keep overlapping prefixes
separate. Neither a small positive result nor a single input proves a
full-library speedup. Use `--json PATH` to save the comparison.

For rapid screening on the same machine and input, save a previous
measurement and run only the new work in a batch.

```sh
python3 scripts/measure-batch.py "$session" "$work/remix" "$work/screen" \
    --reuse "$work/counts" --jobs 4
```

This checks the sample, control source, diagnostic build, instrumentation,
Lean and Valgrind versions. It reapplies each patch and matches the resulting
source and runtime settings, even if the trial number changed. A match
requires the saved runner and probe hashes, raw counts, both verdicts,
declaration counts and fuel. Older runs without a probe hash need a fresh
measurement. A new setting uses the saved control binary. A new patch
builds only the candidate. The summary records the origin of each reused
count and the display marks it `[reused]`.

Use trusted directories. Keep the SDK, runtime and CPU features fixed.
The tool cannot detect every environment change. Repeat without `--reuse`
before accepting a win. Use `--replay` separately to count a different input.

Profiling reuses the measured managed binaries and compiles only a
small native switch. Callgrind records instruction addresses on a
**separate** warm pass. The report maps them through that process's .NET
map. It counts each instruction once, skipping inclusive call costs,
and checks the sum against the profile and profiler log. Savings and
regressions include new and removed methods. The JSON preserves every
signature, including native and unresolved costs. Inlined code belongs
to its compiled caller. Generic instances with the same reported name
are grouped. A method delta locates the change in executed code. Use
the omission trials to test which edit caused it. Callgrind and
Cachegrind totals may differ. Compare each with its own control.

The last command measures the effect of adding `memo.diff` back into the
other two changes. It subtracts trial 005 from 004, so a positive delta
is a regression when the member is present. Both reports must share
the same control profile. This comparison and `--match` work offline.

If a method changed signature, `--by-name` combines its old and new costs.
Use `--family` to include work moved into new helpers, for example

```sh
python3 scripts/profile-batch.py show "$work/profiles/004/diff.json" \
    --family VerifyClosure,VerifyClosureMiss --family IsDefEq,IsDefEqMiss
```

Each group uses exact, case-sensitive method names and implies `--by-name`.
Only Diesis methods within the same declaring type are combined. The
report checks the whole-run net change and recalculates gross savings
and regressions. Grouping also works with `--against` and `--original`.
Inspect the default signature view for changes between overloads. Work
inlined into another method still belongs to that caller.

### Separate fewer calls from cheaper calls

Use `explain` with two trial directories from one profile run. Without
`--against` it uses the run's control. It checks the saved runner
digests, Callgrind totals and method counts and writes the full result
to a new JSON file if requested. Later queries read only that file.

```sh
python3 -B scripts/profile-batch.py explain "$work/profiles/002" \
    --against "$work/profiles/001" --save "$work/changes.json"
python3 -B scripts/profile-batch.py explain "$work/changes.json" \
    --match InferAppSpecialized --match VerifyClosureResolve --goal 1
```

* Start with the table by declaring type. It combines overloads, then
  ranks types by instructions removed plus instructions added. A large
  change with a small net saving often indicates work moved into helpers.
  The whole-run total also includes native and unresolved code.
* The method table prices the change in recorded call count at the old
  average exclusive cost. The remaining delta is the change in average
  cost multiplied by the new count. The columns add to the measured
  delta after rounding. Missing calls on either side give an unpaired
  row. Differences in inlining, tail calls or the mix of arguments can
  change the mean. The arithmetic alone cannot establish cause.
* The opposing effects table finds changes a net ranking can hide.
  In one replay, calls to CompilePlanNode fell from 307,359 to 144,879.
  The estimated 27.36 million instructions saved at the old mean were
  offset by 26.43 million from a higher mean cost. The cheaper bound
  variable cases had moved out of the general path.
* Each `--match` selects a case-insensitive part of a qualified Diesis
  method name. The union counts each method once. The final table
  shows incoming edges to those methods. Those inclusive counts overlap,
  especially under recursion. Never add them to the exclusive totals.
* `--goal 1` asks how many instructions the selected methods would have
  to shed to save 1% of the whole candidate run. It shows the required
  saving per recorded call for individual methods. This ceiling assumes
  zero overhead and unchanged work elsewhere. A change that eliminates
  downstream work can beat it. Verify promising ideas with a paired run.

### Inspect a single method

To see why one method costs what it does, read a single profiled folder.

```sh
python3 scripts/profile-batch.py calls "$work/profiles/control" --match '::InferAppSpecialized(' --top 8
```

It prints exclusive instructions, recorded calls into the method, cost
per recorded call and its busiest callers and callees. Inlined code
belongs to its caller. Tail calls and other transfers can make recorded
calls differ from actual entries. The table groups adjacent observed
addresses with equal execution counts. These ranges can span branches
or gaps. It reports offsets separately for each JIT body. Check a hot
range near offset zero against disassembly from the same build for
stack clearing or other setup costs.

New profiles record the JIT's code bytes. With GNU `objdump` installed,
`annotate` can show the instructions and their exclusive counts offline.
It checks the profile's process ID, method address, signature and size
against the x86-64 JIT dump. Older profiles still support `calls`.

```sh
python3 scripts/profile-batch.py annotate "$work/profiles/004" --match 'ExportReader::ConsumeRun(' --share 0.05
```

Each body gets its own listing. The entry estimate counts executions
of its first instruction. Each line gives a count, a hexadecimal offset
from the method start and the instruction. Call sites include up to two
frequent targets. Lower `--share` to see instructions below the specified
percentage of that body's total, or use zero for all instructions.
The report sums hidden costs and checks that the disassembly accounts
for all measured instructions. Annotate the control and trial separately
because the JIT can generate different code in each process.

Run the tests with `python3 -B -m unittest discover -s scripts -p 'test_*batch.py'`.

### Check whether a later change recovers an earlier loss

For three successive designs A, B and C, start the session at B.
Include two independent patches in one batch. Trial 001 restores A
and trial 002 implements C. For example, if A and B are commits,
create the first patch with `git diff B A -- src`. Measure and profile
both against the same control. Then run the comparison offline.

```sh
python3 scripts/profile-batch.py show "$work/profiles/002/diff.json" \
    --original "$work/profiles/001/diff.json"
```

The first table tracks methods that grew from A to B. For each method
the report credits recovery only up to that original increase. If C
gets cheaper than A, the rest counts as additional savings. Similarly,
a cost increase can give back an earlier saving. Any excess counts as
additional cost. The second table shows changes from B to C, including
new regressions. Add `--match TEXT` to limit both tables to matching
signatures. Inlining and renaming can move costs across signatures.
Always check the total for the whole run.

### Replay a batch on a different input without compiling

Use a trusted measurement directory with saved binaries. The first
command runs the frozen diagnostic checker once on the new input.
Check the saved candidates natively before running them in Cachegrind.
These commands work without the SDK compilers.

```sh
python3 scripts/trace-batch.py sample "$session" "$mathlib" "$work/second" --prefix 100000
python3 scripts/measure-batch.py "$work/second" "$work/counts" "$work/checks" \
    --replay --check-only --ids 004 005 --jobs 3
python3 scripts/measure-batch.py "$work/second" "$work/counts" "$work/replay" \
    --replay --ids 004 005 --jobs 3
python3 scripts/trace-batch.py score "$work/counts" "$work/replay"
```

The optional `--check-only` step runs the saved binaries twice on the
new sample without Valgrind. It checks the same runner hashes, verdicts,
declaration counts and fuel as a measured replay. It prints the first
failing declaration when reported and exits unsuccessfully if any
trial fails. Inspect `checks.json` and each trial's `stdout`, `stderr`
and `log`. Run the slower measurement only on successful candidates.
The checks directory contains no performance scores.

### Calibrate the prefix measurements against Arena

Use the warm counts to compare patches on the same input. A prefix run
measures the second check in one process on one worker with tiering off.
Arena counts a fresh process on the full export with eight workers and
tiering enabled. The [1.2.0 result](experiment-log.md#round-23-on-the-arena)
showed why the distinction matters. The 100k saving was 44.16% against
1.1.0, while the full Mathlib saving was 36.35%.

The meter uses two measured releases on the same Lean 4.38.0-rc1 export.
The sample SHA-256 and Valgrind version must match. The 1.2.0 row uses
a fresh run of the shipped source, including the final CLI version.

| Release | 25k warm guest | 100k warm guest | Full Mathlib retired |
| --- | ---: | ---: | ---: |
| [1.1.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/50600593269/job/156134830523) | 9,204,421,800 | 48,557,201,527 | 509,053,013,031 |
| [1.2.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959/job/156852322652) | 5,017,538,283 | 27,115,936,629 | 324,008,579,481 |

For sample counts `x110`, `x120` and candidate `x`, the estimate is
`324008579481 + (x - x120) * (509053013031 - 324008579481) / (x110 - x120)`.
It assumes that one saved guest instruction has the same average effect
as it did between these releases. The two points determine the line
exactly. They provide no independent test of its prediction accuracy.
Outside that interval the meter labels the result **extrapolated**.
Use a full Arena run to establish a new score.

The default comparison is **Diesis 1.2.0**. In the JSON `projection`,
`release_sample` and `release_mathlib` refer to 1.2.0. The measured
prefix saving is `saved_vs_120_pct` and the estimated full Mathlib
saving is `estimated_saved_vs_120_pct`. Both are zero at the release.
The explicit `110` fields retain the older calibration for historical analysis.
The gap `cut_to_first_pct` is the fraction of the estimated full count
above the frozen 249,792,264,360 target, floored at zero. It is a different
quantity from the reduction needed on the sample itself. Rank correct candidates
by measured results on the same sample. Confirm the strongest combinations
on the full export.

The meter compares unrounded estimates with three frozen fields.

* `rank_dec21` uses the [December 21 run](https://github.com/leanprover/lean-kernel-arena/actions/runs/50823290959)
  at revision `ebd2ad5e`. Diesis 1.2.0 placed third.
* `rank_current` preserves the December 20 field at revision `1f291293`.
* `rank_combined` adds the checkers absent on December 20 from the
  [closed December round](https://arena.lean-lang.org/round/2026-12/results.json)
  at `1f5c82b5`. These older entries used Lean 4.36.0 and a different
  export. Each checker counts once, even if its older score was better.

Include competitors whose Mathlib result was accepted and who had no
incorrect verdicts across the suite. Exclude the official reference.
Assume the candidate has zero wrong verdicts and count ties against it.
`next_combined` names the nearest competitor still ahead on the combined
board. `next_max_sample` and `first_max_sample` give the largest integer
sample counts that would beat that competitor and the historical leader
under the model.

Omit `--prefix` to check a complete export. Replaying on the same
session instead of a new one repeats the original measurement.
Keep the Lean profile, source, trace instrumentation and Valgrind
version fixed. The measurement checks the saved runner, native probe
and original instruction count. Older summaries without the probe
digest need a fresh measurement before automatic replay.

The control must match the new sample's declaration counts and fuel.
Each candidate must accept twice with those declaration counts and
consistent fuel. On a new sample the candidate's first pass supplies
its fuel reference. Replaying does not produce a new diagnostic trace.
Use `trace-batch.py run` for detailed event counts on the new sample.

### Measure memory and speed in the same run

A warm instruction count cannot show the cost of faulting discarded pages
back into memory. On Linux, use [resource-replay.py](../scripts/resource-replay.py)
with GNU time and two measured directories from the same session. The first
is the reference. The directories can belong to different batches.

```sh
python3 -B scripts/resource-replay.py "$session" "$work/a/measure/002" \
  "$work/b/measure/003" "$work/resources" --pairs 4
```

This restores the verified DLLs without a build, launches each CLI in a
fresh process, and checks the verdict, worker count and declaration totals.
To use a larger export, supply `--input FILE --sha256 HASH --counts CHECKED
ASSUMED FAILED BUDGET` using the pinned export digest and trusted reference
counts. The input file must stay unchanged throughout the run.

By default the builds run sequentially and swap order each pair. Use
`--together` to sample both under the same host load when memory and cores
permit. Concurrent builds compete for resources. Report the mode and avoid
comparing their absolute timings with sequential trials. Repeat `--cpus LIST`
to rotate between CPU sets. Both builds get the same set within a pair and
swap launch order on the next visit to that set.

`comparison.json` reports the median percentage change **within pairs**
for peak RSS, CPU, elapsed time, user and system time, and page faults.
Negative means lower. If any reference value is zero, use the paired
absolute change for that metric. Inspect `pairs.jsonl` for spread and
`plan.json` for runner identities before attributing a small difference.
These local runs do not predict Arena rank.

### Check whether a warm gain survives a cold start

Run the previous round and the strongest finalists in fresh processes.
Use the session that supplied the warm input and put the reference first.

```sh
python3 -B scripts/cold-replay.py "$session" "$work/a/measure" "$work/native" \
  --ids 001 002 --native-only --repeats 1
python3 -B scripts/cold-replay.py "$session" "$work/a/measure" "$work/cold" \
  --ids 001 002 --valgrind "$vg"
```

The native check runs the CLI without recompiling. It verifies the warm
runner and counts, then checks the requested workers, accepted verdict
and declaration totals. A serial fallback fails the trial. Fuel can change
when declarations are distributed across workers. The native check records
fuel for diagnosis and gives no speed estimate.

The second command counts the entire CLI process with Cachegrind, including
startup, JIT compilation and all workers. It uses the published runtime
configuration saved with the warm runner and calls `--arena-export` with
eight workers. Use `--workers 1` in a separate output directory to isolate
worker count while keeping eight logical processors visible to .NET.
Each pass reverses the preceding order. The default two passes run a pair
in ABBA order. Inspect `comparison.json` for medians, ranges and changes
of direction between warm and cold. A median reversal can occur even
when the observed ranges overlap. The report marks single passes and
overlap separately. Separate ranges give no statistical guarantee.
The individual logs and raw counts
live beside `results.jsonl`.

Reserve this check for finalists. Valgrind serializes threads, and the
runtime may compile different methods or spend different amounts of time
spinning between passes. Repeat close results. These guest counts measure
a different workload from the warm meter and have no Arena calibration.
The [Init comparison](experiment-log.md#round-24-measurement-check-on-the-full-init-export)
shows how far even an eight-worker cold measurement can miss.

### Run every Arena test before a release

The Arena adds tests between its runs. `arena-tests.py` reads the list it
publishes and finds each test by its SHA-256, so a new test, a changed one and
one missing here are all reported. It fails if any test is not held or gets
another verdict than the expected one. Run it before every release and every
Arena entry, in all three modes, with the builds in `arena-bin`.

```sh
python3 scripts/arena-tests.py "$data" sync
for mode in native managed steps0; do
  python3 scripts/arena-tests.py "$data" run . "$mode" "$work/$mode"
done
```

The Arena offers most tests as one archive. The large libraries and a few
others have to be built with its `lka.py`. List their folders in
`$data/extra.txt`. A sync also names the tests that are in the Arena's
repository but in no published run yet.

### Audit old verdicts and replay only the failures

Use `verdict-matrix.py` to test competing builds on both good and bad
exports before committing to a longer measurement. Each build must be a
trusted measured slot from the same session. Pick the first build as
the reference. Slots may come from different batches, including batches
where an unrelated slot failed. No build or Valgrind invocation is needed.

Supply a tab-separated file with a header. Use columns `test` (unique
name), `expected` (`accept`, `reject` or `either`), `sha256` (lowercase
export digest) and `path` (export file). For an offline audit include
two more columns, `exit` (actual process status) and `log` (combined
stdout and stderr of one process). Relative paths start beside the TSV.

```sh
python3 -B scripts/verdict-matrix.py audit "$work/archive.tsv" "$work/audit"
```

The audit reads the recorded logs and statuses only. Use it on one build
at a time. A mismatch returns 1 and produces `failures.tsv` with just
the affected cases. Replay that list on the relevant Lean profile, or
supply the original TSV to run every case.

```sh
python3 -B scripts/verdict-matrix.py replay "$session" "$work/audit/failures.tsv" "$work/recheck" \
  --build release "$work/a/measure" 001 --build candidate "$work/b/measure" 002 --jobs 4
```

Replay verifies the original measurement, restores the measured DLLs
and checks each copied export against its digest. It runs the CLI
directly in a fresh process per cell. Use `--only name1 name2` to select
specific cases, `--jobs` for concurrent exports and `--workers` for
threads per checker (default eight). Group exports by profile. A
declined header fails the check. Each build must agree with the expected
verdict and the reference's declaration counts. Parser rejections and
failed judgments are distinguished even though both return 1. An
`either` case still flags a change from the reference for review.

Inspect `plan.json`, `results.jsonl` and the per-build logs. The audit
can find a broken launcher after a valid verdict has been printed.
Replaying directly isolates the checker. Verify the launcher separately
before using it for a full run. Each output directory must be fresh.

### See which trials are ready while others run

```sh
python3 -B scripts/batch-status.py --ref 001 "$work/a/measure" "$work/b/measure"
python3 -B scripts/batch-status.py --ref 001 --json "$work/a/measure"
```

Use the previous round's slot for `--ref`. Each directory is scored
separately. The command reads one snapshot and exits. It shows preparation,
preflight and pass markers from the files on disk. A marker can remain
after an interrupted run. Only complete log lines can contribute a count.
The reader checks runner and probe digests, raw counts, both verdicts,
declaration totals and fuel. It flags disagreements between instructions
and fuel, marks cached counts and withholds deltas until the reference
passes. The JSON includes the input digest and full source identities.
The figures are provisional. Use the finished archive and a fresh paired
replay before accepting a patch.

For older measurements without `schedule.json`, supply `--session "$session"`.
Only directories already created are visible in that case. The recorded
Cachegrind command must point at that session's sample.

### Check whether savings grow with the input

```sh
python3 -B scripts/prefix-gains.py "$session" "$large" \
    --step base 001 "$work/a/measure" "$work/a-large" \
    --step grouped 002 "$work/a/measure" "$work/a-large" \
    --step grouped-plus-store 002 "$work/b/measure" "$work/b-large"
```

Supply a name, slot and two measurement directories per step. Use the
same slot for each pair. List actual combinations in the order you want
to compare them. Each step is measured against its predecessor and the
net saving against the first row. A sign reversal means a change that
won on one prefix lost on the other. Equal absolute savings on the two
prefixes suggest a fixed cost. Growth includes any change in cache and
runtime overhead. It cannot isolate the cost of individual declarations.
Each step also splits the saving into named memory copy and fill routines,
other named functions and code Cachegrind could not name. The three
counts must sum to the measured change. A negative component shows a
regression even when the total improves. Use a matched profile to locate
individual methods inside the unnamed share. The meter counts iterations
of repeated string instructions, which can inflate copy and fill costs.

The tool checks that the short sample is a strict byte prefix of the
long one and validates both sets of raw counts, commands and verdicts.
Both runs in a pair must use the same runner, probe, source and settings.
Use `--json` for the full identities and unrounded counts. No compilation
or new run is needed. These are sample comparisons and the standings are
projections.

### Share every positive trial with teammates

```sh
python3 -B scripts/share-wins.py "$session" "$work/a" "$exchange/snapshot-1"
```

Point this at a trusted source campaign, one directory above its
`measure` folder. Use a fresh destination each time. It reads the
campaign's reference and completed trials, reconstructs each improvement
from the archived bundle and exports its changes relative to the same
reference. A shared base patch is already in that reference. The command
reapplies the combined patch and the separate file parts and checks the
source fingerprint both ways. This takes no compilation or new measurements.

The output appears together once every export checks out. Read `wins.json`
for the source ids, relative patch paths, digests, provisional savings
and any pending or failed trials. Failed measurements are excluded and
give a nonzero exit status. A failed reconstruction prevents the whole
export. If there are no improvements, no output directory is created.
Use the individual patches with `combine-batch.py` on the named reference.
Test the combination separately. Publication to this local folder does
not count as correctness review or fresh confirmation.

### Avoid repeating an unrelated control on a larger sample

```sh
python3 -B scripts/measure-batch.py "$large" "$work/small" "$work/next" \
    --replay --ids 001 004 --reuse-control "$work/prior-large" --jobs 2
```

This reruns both numbered trials. It copies only the control's evidence
from a trusted archive on the target input. The target session, control
runner and native probe must match. The usual raw evidence checks still
apply. This saves one full Cachegrind job per replay. Omit the flag when
the control itself is the competitor or when fresh control counts matter.
Native checks never use this option.

### Report progress against a round goal

Freeze the previous round's accepted combined source hash and the
target reduction in warm guest instructions on the 100k sample. When
using the historical leader as the goal, compute that percentage as
`100 * (1 - first_max_sample / previous_sample_count)`, provided that
the previous count is still above the threshold. Give every
entrant the same `ROUND_SOURCE` and `ROUND_GOAL`. Replay the previous
source and the candidate together on the assigned sample without
`--reuse`. Keep full results in the measurement directory.

```sh
python3 -B scripts/round-result.py "$session" "$work/fresh" "$trial" \
    --previous "$ROUND_SOURCE" --goal "$ROUND_GOAL"
```

The single output line reports the signed percentage of instructions
saved relative to the previous round and that saving divided by the
fixed goal. Saving 5% towards a 20% reduction closes 25% of the goal.
A negative value means the gap grew. A short sample is a screen for
transfer. The command checks the session, runner and probe hashes,
totals and both verdicts. It rejects cached members of the pair. If
the pair cannot be verified, report the blocker and leave the gain
unverified.

### Find useful parts of past experiments

```sh
python3 scripts/mine-batch.py "$work/ideas" \
    --pair "$work/traces" "$work/counts" --pair "$work/traces" "$work/replay"
```

Repeat `--pair TRACES COUNTS` for independent batches, including those
from other agents. Pair replays with their original traces. Use
`--revision REV` if the checkout has moved. All batches must have the
same control source and Valgrind version. The miner checks the raw
counts, reconstructs each source patch in a temporary directory and
compares the resulting source hash. It only reads trusted local
experiments and runs no builds or checker processes.

For an archive with many runs, use
`python3 scripts/mine-batch.py "$work/ideas" --discover "$work/archive"`.
The miner searches nested directories for summaries and pairs each
measurement with the trace batch matching its original control, trial
IDs, source hashes and settings. Directory numbers and patch names can
differ. It stops on missing or ambiguous matches. Use explicit
`--pair` arguments for those archives. Each measurement directory can
appear only once. The output and `plan.json` identify both directories.

For each measured bundle it looks for a trial from that same run with
one patch removed and all others in the same order. Patch content
identifies a change, so two patches named `best.diff` stay distinct.
The percentage uses the run's control as denominator. A negative
difference can identify a useful patch inside a losing bundle.

The proposal considers members that helped in every observed paired
comparison and bundles that beat their controls in every observation.
It ranks by the weakest observed reduction, skips members with contrary
paired evidence and keeps patches that apply in that order. A partial
bundle can behave differently. The output is a hypothesis. The search
is greedy and cannot prove optimality or correctness.

Read `plan.json` for source hashes, observations, patch names and
conflicts. If the source matches a previous measurement, inspect that
result first. For a new proposal, review the numbered diffs, then run

```sh
python3 scripts/trace-batch.py run "$session" "$work/remix" --jobs 4 \
    --bundle "$work/ideas/"*.diff --ablate
python3 scripts/measure-batch.py "$session" "$work/remix" "$work/remix-counts" --jobs 4
```

Runtime settings are excluded from patch proposals. Missing measurements
provide no evidence. Check small differences on larger inputs before
keeping a change.

### Combine overlapping patches and isolate savings by file

Give the strongest candidate priority. Each trusted patch must apply on
its own to the same control. A single patch also works for splitting a
large change. Use `--revision REV` for an older control.

```sh
python3 scripts/combine-batch.py "$work/mix" winner.diff other.diff
python3 scripts/trace-batch.py run "$session" "$work/by-file" --jobs 4 \
    --bundle "$work/mix/parts/"*.diff --ablate --reuse "$work/traces"
python3 scripts/measure-batch.py "$session" "$work/by-file" "$work/by-file-counts" \
    --jobs 4 --reuse "$work/counts"
```

The first command works offline on private copies of the build inputs.
It merges disjoint edits in the same file and skips duplicates. A conflict
with an earlier patch withholds the entire incoming patch by default.
With `--salvage`, only its conflicting files are excluded. This can keep
a call while losing the method it needs. Inspect `plan.json` for decisions,
input hashes and file names. Try a different priority order for competing
implementations.

The tool reapplies both `combined.diff` and the numbered files in `parts/`
and checks that both reproduce the merged source. Use `--patch` with the
whole diff for a single trial. For the per-file experiment above, compare
each successful omission to the full bundle. If an omission fails to
build, keep dependent files together and retest. Omit both `--reuse`
options for a fresh comparison. Review correctness separately.

### Measure two ideas on top of a previous winner

When the current winner is a patch against the frozen session, keep
that patch in every trial. Write `a.diff` and `b.diff` against the
winner. Both must work independently and apply in sequence for this
experiment.

```sh
python3 scripts/trace-batch.py run "$session" "$work/pair" --jobs 2 \
    --base-patch winner.diff --bundle a.diff b.diff --ablate
python3 scripts/measure-batch.py "$session" "$work/pair" "$work/pair-counts" --jobs 2
python3 scripts/mine-batch.py "$work/pair-effects" --base-patch winner.diff \
    --pair "$work/pair" "$work/pair-counts"
```

Trial 001 is the winner, 002 includes both changes, 003 keeps B and
004 keeps A. Include 001 when selecting measurement IDs. Trace and
measurement summaries still compare to the original frozen session.
The miner scores against 001 and excludes the winner from its proposed
patches. It checks the winner's patch digest and resulting source and
requires exactly one standalone measurement of it per batch. This also
works on existing batches that put the same patch first in every trial.
Runtime settings are separate experiments.

The miner reports pair results when both individual changes have one
measurement each in the same batch. **Beyond best** counts instructions
saved by the pair compared with the better individual change. **Extra**
compares the pair's saving with the sum of both individual savings.
For example, if A saves 100 and B saves 80 but the pair saves 130,
the pair saves 30 beyond the best and gives up 50 to overlap. Small
differences can also come from measurement variation. Inspect the
individual and combined counts in `plan.json` and confirm with fresh
measurements.

If two edits touch the same file and fail to apply sequentially, run
`combine-batch.py --base-patch winner.diff OUT a.diff b.diff`. Inspect
the merge decisions. Its output contains only the changes on top of
the winner. Measure that new patch as a whole. A merged patch loses
its original member boundaries, so the miner cannot infer an interaction
from that trial alone.

### Search several previous batches before spending another build

Repeat `--reuse` with trusted directories from the same session. With
`--cache-only` the tools apply patches and verify saved results without
invoking the compiler, checker or Valgrind. A miss leaves a failed row
and a nonzero exit. The other hits remain usable. Drop `--cache-only`
and use fresh output directories to run the missing trials.

```sh
python3 scripts/trace-batch.py run "$session" "$work/hits" --jobs 4 \
    --reuse "$first/traces" --reuse "$second/traces" --cache-only \
    --base-patch winner.diff --bundle a.diff b.diff --ablate
python3 scripts/measure-batch.py "$session" "$work/hits" "$work/cached" --jobs 4 \
    --reuse "$first/counts" --reuse "$second/counts" --cache-only
```

The first measurement archive supplies the control. For a source and
settings pair the first matching archive wins, regardless of its speed.
The tools retain the original measurement paths. The trace step can
reuse an exact patch or a matching source tree. Runtime settings need
a fresh trace. All archives must match the session, and measurement
archives must agree on the Valgrind version. Treat pooled comparisons
as screens. Remeasure finalists together without reuse.

### Replay finalists from separate batches without rebuilding

Use trusted archives from one original session. Assign a distinct
decimal ID to each runner, even when both batches used the same
slot. The first archive supplies the control.

```sh
python3 scripts/select-runners.py "$session" "$work/finalists" \
    --trial 161 "$first/counts" 002 --trial 162 "$second/counts" 002
python3 scripts/measure-batch.py "$longer" "$work/finalists" "$work/verdicts" \
    --replay --check-only --jobs 3
python3 scripts/measure-batch.py "$longer" "$work/finalists" "$work/final-counts" \
    --replay --jobs 3
```

Selection checks the session identity, original input, Valgrind
version, binary and probe hashes, both verdicts and raw counts. It
keeps the source slot in `selected_from` and original measurement
path in `reused`. The selected folder contains historical evidence.
Use the new counts in `final-counts` for ranking. This also works
with the original session in place of `$longer`.

### Recover file changes from experiments saved as whole patches

```sh
python3 scripts/mine-batch.py "$work/recovered" --isolate \
    --pair "$first/traces" "$first/counts" --pair "$second/traces" "$second/counts"
```

The miner reconstructs each measured source and looks within each
batch for pairs that differ in exactly one file. It writes the change
from the slower trial to the faster one in `isolated/`. For example,
`B1-004-to-003.diff` applies to trial 004 of the first batch. Test it
on top of that source. It can depend on other changes already present.
The extracted file can contain multiple edits. Its measured difference
belongs to the file as a whole in this comparison.

The `isolated` entries in `plan.json` include both source hashes, the
patch digest and instruction difference. A `[mixed]` tag means the
same two sources reversed order elsewhere in the supplied results.
`[reused]` marks comparisons with a cached count on either side.
These patches stay separate from automatic proposals. Use
`--base-patch winner.diff` when the archive includes the same measured
winner as the first member of every trial.

### Index mixed archives before choosing comparisons

```sh
python3 scripts/mine-batch.py "$work/index" --inventory "$archive"
```

Use a trusted archive and a fresh output directory outside it. This
reads the summaries and matches every successful trial by source and
settings. It reads each needed trace at most once during discovery.
The resulting `inventory.json` groups candidate pairs by control source,
Lean version, measured input and Valgrind version. A replay matches
against its original trace and belongs to the group for its measured
input. No compiler or checker runs.

Each pair lists the trace directory first and the measurement directory
second. Pass pairs from one group to `--pair` with the source revision
for that group. This second step verifies the raw counts, verdicts,
patches and source identities. An inventory alone proves no savings.

Look in `unresolved` for empty trial sets, missing trace matches,
legacy replays without the original control, and multiple matches.
Use the original experiment log to resolve ties. Ordinary `--discover`
still requires a unique match for every measurement.

## Search combinations in one command

Use trusted local patches, sessions, profiles and archives. Work outside
the checkout in fresh directories. A new source variant needs a build.
Settings on a frozen runner, saved profiles and replay can skip that cost.

```sh
python3 scripts/campaign.py "$session" "$work/search" --jobs 3 --depth 3 \
  --base-patch joined.diff --patch a.diff b.diff c.diff \
  --reuse "$old/trace" "$old/measure" --repeat 6 --margin 1
```

This screens three singles, three pairs and one triple. All patches
follow the supplied order. Omit `--base-patch` for a search against the
session control. To try settings instead of edits, omit both patch flags
and use e.g. `--setting PROOF_ARGUMENTS=0 RUN_TERMS=1048576`. One value
per argument, with alternatives for the same knob kept apart. The
diagnostic-only DIRECT_UNFOLD switch is excluded. With a matching
measurement supplied via `--reuse`, setting trials reuse the runner.

* Use `--plan` to see the exact grid before starting. Depth limits
  subset size. Include past losers to find interactions. The grid does
  not permute dependencies. Put prerequisite patches first.
* Repeat `--reuse TRACE MEASURE` to pool compatible runs. Add
  `--cache-only` for a source search without compilation or execution.
  Omit `--repeat` in that mode. Partial searches keep successes and
  return a failure status for conflicts, missing cache entries or other
  failed trials. Inspect the per-trial log named in `result.json`.
* Positive `saved` means fewer instructions. `marginal` gives the
  difference from leaving each member out. `extra` is the excess over
  the sum of single savings. `beyond_best` compares with the best
  single. Missing subsets leave those comparisons unavailable.
* For the two matched samples, the reference, ranked trials and fresh
  repeats separate measured prefix savings from the estimated full
  savings against Diesis 1.2.0 and the gap to hypothetical first. Each
  `projection` in `result.json` comes from the verified instruction
  count, including when using archived measurements. Other samples
  show these comparisons as unavailable. The local reference still
  determines the ranking and the confidence test.
* A positive screen winner can get fresh pairs via `--repeat N`.
  Runner and probe hashes, raw counts, two verdicts, declaration counts
  and fuel must match the expected trial. The candidate and reference
  may burn different amounts of fuel. The screen contributes no votes,
  including when both screen counts were fresh.
* Choose a minimum meaningful saving in percentage points with
  `--margin` before running. The report includes median, median absolute
  deviation, range and a two-sided binomial sign test at 5%. Counts
  inside the margin contribute to neither direction. Six unanimous
  pairs is the smallest conclusive budget. Smaller runs describe noise.
  At a wave boundary the search can stop if even unanimous remaining
  votes cannot reach the threshold. It never declares success early.
  `--jobs` bounds workers across concurrent pairs. For serial pairs,
  use at most two jobs. The test assumes independent signs. Shared load
  or deterministic code layout can correlate observations. Replication
  on another input is a separate test.

Use `measure-batch.py --replay` on the search's `measure` directory with
another session to check transfer. For source trials, `mine-batch.py
--pair` accepts the search's `trace` and `measure` directories.

### Screen first and trace the interesting cases

For an instruction search, skip compiling and running the diagnostic
checker for every candidate. This command tests two individual changes
and their combination against the same patched reference.

```sh
python3 scripts/campaign.py "$session" "$work/quick" --direct --jobs 2 --depth 2 \
  --base-patch joined.diff --patch a.diff b.diff \
  --measure-cache "$previous/measure" --preflight
```

* `--direct` saves patch bytes, member boundaries, settings and source
  fingerprints in `sources/`. Each uncached source trial needs one
  uninstrumented build. A compatible measurement archive supplies the
  control and harness. Without one the tool builds both. The low-level
  equivalent is `trace-batch.py run --prepare-only` followed by
  `measure-batch.py`. The miner accepts `--pair SOURCES MEASURE`.
  For edge counts or attribution, trace the selected changes separately.
* `--measure-cache` searches measurement archives in argument order.
  Keep the reference in the search. A reused reference makes the
  comparison a screen even when the candidate is fresh. Replay the pair
  or use `--repeat` to confirm. With `--direct`, existing
  `--reuse TRACE MEASURE` arguments use only the measurements.
* Optional `--preflight` checks the newly built or restored runner
  outside Cachegrind first. A rejection or inconsistent declaration or
  fuel count stops that trial before profiling. Inspect `preflight.stdout`
  and `preflight.stderr` in the trial directory. Both measured passes
  must reproduce the native fuel count. Other candidates keep running.

To investigate past results offline, replace `--preflight` with
`--cache-only` and point to the saved larger sample and its measurements.

```sh
python3 scripts/campaign.py "$session" "$work/audit" --direct --jobs 2 --depth 2 \
  --base-patch joined.diff --patch a.diff b.diff \
  --measure-cache "$work/quick/measure" --cache-only \
  --transfer-cache "$longer" "$work/final-counts"
```

The audit runs without a compiler, checker or Valgrind. Git reconstructs
the candidate sources. Repeat `--transfer-cache SESSION MEASURE` to
inspect other archives independently. The tool matches by source and
settings across slot changes, verifies the runner, probe, raw counts and
both verdicts, and requires the same recorded build digest. Only fresh
pairs from the same target archive contribute. `result.json` records
unmatched trials, changes in saving in percentage points and sign
reversals. Missing transfer evidence leaves the original ranking intact.
Never add the individual savings to predict a missing combination.

### Find a regression in one multi-file diff

Give the campaign a single patch against the session or against a
shared base. Use this instead of specifying a combination depth.

```sh
python3 scripts/campaign.py "$session" "$work/diagnosis" --direct --jobs 2 \
  --base-patch joined.diff --diagnose candidate.diff \
  --measure-cache "$previous/measure" --preflight
```

The campaign reconstructs the patch, splits it by file and verifies
that the parts give the same source. It screens the whole change, then
each version with one file removed. A change spanning eight files
needs nine candidate trials plus the reference checks. A single file
uses the reference as its omission. Use `--plan` to inspect the split
without executing it. Replace `--preflight` with `--cache-only` to
consult previous measurements without compiling or running anything.

`diagnosis.files` in `result.json` reports the instruction saving from
including each file **with all the others present**. A negative value
means dropping that file helped. An omission that fails to build,
fails a check or lacks a cached measurement leaves the effect unknown.
Incomplete searches return a nonzero status. Review the failure logs.
If any measured variant beats the reference, `best.diff` contains the
best measured subset, excluding the shared base. Its source fingerprint,
trial id and patch digest are in `best_patch`. Confirm it with fresh
runs and tests. Multiple helpful omissions need their own joint trial.

### Isolate several changes in one file

Use `--diagnose` with `--by-edit` for changes such as adjacent cache
sizes. Inspect `split/plan.json` before running a large search.

```sh
python3 -B scripts/campaign.py "$session" "$work/preview" --direct --jobs 3 \
    --base-patch joined.diff --diagnose tables.diff --by-edit --plan
python3 -B scripts/campaign.py "$session" "$work/edits" --direct --jobs 3 \
    --base-patch joined.diff --diagnose tables.diff --by-edit \
    --measure-cache "$previous/measure" --preflight
```

The campaign makes a full candidate and one standalone patch per
omission. Each patch is relative to the same base. This keeps adjacent
edits from invalidating each other's context. A replacement with as many
new lines as old ones gets one trial per line. Other zero-context Git
hunks, added files and deleted files each count as one edit. A sole edit
uses the reference for its omission.

`diagnosis.edits` in `result.json` gives each file and its old and new
line ranges. A positive saving means including that edit helped with
all others present. Invalid combinations remain unknown. For edits
that must stay together, use file diagnosis or explicit bundles.
New variants require builds. Use `--cache-only` in place of
`--preflight` to check a previous measurement archive offline.

### Recover a stale patch from another checkout

```sh
python3 scripts/rescue-batch.py "$work/recovery" --source "$snapshot" \
  --patch earlier.diff teammate.diff
```

Use a clean source directory with `src/` and its build inputs. Supply
trusted standalone patches, historical `--plan` archives or a
`--legacy LEDGER ARCHIVE` pair as for the history search. Each change
starts from the same private Git index. If ordinary application fails,
Git tries a three-way merge using the old blob ids in the patch and
objects available in the local Diesis repository. Produce diffs with
`git diff --full-index` to preserve these ids. A plain unified diff
without original blob ids can still apply directly.

`report.json` maps input digests and observations to the output patches.
Only whole changes that pass ordinary application checks and reconstruct
the merged Git tree are exported. Identical outputs share a file.
Unresolved attempts keep their Git diagnostics. A conflict in one
file withholds the entire patch. Inspect the result before testing it.
The tool checks textual compatibility only. Old trials may contain
diagnostics, bypassed checks or code behind obsolete compiler flags.

Before paying for a measurement, look at `v5_lines` for each exported
patch. It compares the lines selected by simple kernel guards in each
existing C# file. V5 also defines GRAPH and V2 through V4. A file
marked `same` may need a port to the active implementation. A file
marked `changed` may still contain only comments or unused code.
Unrecognized directives, added or deleted files and other build inputs
are marked `unknown`. This is a line-based hint. It cannot parse C#
strings or comments, and it never excludes a patch from recovery.

### Find individual edits in conflicting patches

```sh
python3 scripts/rescue-batch.py "$work/fragments" --source "$snapshot" \
  --survey --legacy docs/experiment-log.csv "$archive" --patch earlier.diff
```

Use `--survey` to read a clean snapshot and index matching C# hunks in
`survey.json`. The tool never applies or exports a partial patch.
Each trial links the original patch digest and observations to fragment
ids. Each distinct fragment records its file, current line, diff body
and V5 hint. Search the fragment bodies for a mechanism and follow the
ids back to all the trials that used it. Measurements in the observations
belong to the original **whole** patch.

The survey handles ordinary same-path unified diffs with LF-terminated
lines and requires a unique full match of the old text including context.
It ignores other files and formats. A match can still depend on missing
edits or have different semantics in the current kernel. Review it,
rebuild the intended change separately and measure both the short and
long inputs against the same reference build.

## Explain instruction costs and model a change

```sh
python3 scripts/kernel-costs.py "$profile/002" "$work/costs.json" \
  --against "$profile/001"
python3 scripts/kernel-costs.py "$work/costs.json" "$work/model.json" \
  --saved reference --model '::InferAppSpecialized(,stack-store,70,50,1' \
  --model '::InferAppSpecialized(,stack-access,70,50,0'
```

The first command reads the same x86-64 profiles as `profile-batch.py
annotate`. Use `--match` to disassemble fewer signatures. The histogram
accounts for every exclusive instruction once. Runtime, unmapped and
excluded code stay in `unclassified`. The operation labels describe
assembly syntax. A stack reference can be a local, parameter or spill.
The advisor counts candidate bounds checks (unsigned branches following
a comparison against a possible array length), zero stores, copy and
fill instructions, register moves and calls to small bodies up to 96
bytes. Small callees can still be ineligible for inlining.

For two trials sharing a control, `changes` lists method and operation
deltas with sites on each side as [cost, body index, offset]. Look up
each offset in that side's `bodies` for emitted instructions and observed
call targets. Offsets can move between compilations. The raw listings
retain sites even when changes within one operation cancel. The
`aligned` table compares individual offsets only for methods with one
body on each side and identical full disassemblies, including cold code.

The second command reads saved costs immediately. Select `current` or
`reference`. Each model uses a signature substring, operation (or `*`),
hit percentage, percentage of that cost removed on a hit and added
instructions per method entry. A shared guard should be charged once.
Overlapping buckets fail. The upper bound covers only selected exclusive
work. Estimated savings assume hits are representative. The estimate
omits downstream effects, new code layout and changes in hit costs.

## Locate repeated work and discarded values

```sh
python3 scripts/repeat-kernel.py "$session" "$traces/001/trace.json" \
  "$work/repeats.json" --patch joined.diff
```

For the original control use `"$session/control.json"` and omit the
patch. Supply multiple `--patch` options in application order. This
builds a private one-worker diagnostic. It checks every trace aggregate
against the unmodified reference, including the full edge and shape
tables. It never changes the frozen runner. Timing this probe would
include extra hash table work.

The probe counts identical evaluator keys (expression, environment,
substitution) by expression kind, ordered conversion-body pairs and
one- and two-argument construction requests. It forgets keys on
declaration advance, reset and compaction. A repeat is attributed to
the site making the later request. `same_id` and `different_id` describe
repeated application keys. `other_key` counts new keys returning an ID
already observed. A repeat may already be a cheap cache hit.

The argument counters record checked or inferred slots whose available
value is subsequently replaced by a dummy. `erased_with_allocations`
counts such slots during whose processing the allocation counter moved.
It includes nested work. Allocation may be required for type checking.
Likewise `uses.neither` covers only the two roles tracked by the trace.
These are leads for further investigation, never permission to omit checks.

## Retrieve previous experiments and compare kernels

```sh
python3 scripts/kernel-history.py "$work/history.json" history \
  --plan "$mined/plan.json" --patch new.diff --source "$snapshot" \
  --legacy docs/experiment-log.csv "$archive"
python3 scripts/kernel-history.py "$work/paired.json" compare --paired paired.detail
python3 scripts/kernel-history.py "$work/events.json" compare --census diesis.json leck.json
```

Use one or more `--plan` files from verified mining runs and/or the
historical CPU ledger with its SEARCH/TRIAL.diff directory. Matching
uses SHA-256 and Jaccard overlap of signed changed lines in the same
files. A small overlap can be incidental. Without a query all recorded
changes are shown. The optional source snapshot enables forward and
reverse patch checks without applying anything. Review conflicts and
changes that switched sign across contexts. Repeated archive references
are provenance only. Keep CPU observations separate from guest counts.

The paired importer reads the original Diesis and Leck `paired.py`
detail output. Its seven event definitions are specific to those
instruments. For new comparisons, supply a JSON census per kernel with
`kernel`, the input SHA-256 in `input`, and a `scopes` object keyed by
scope name. Each scope contains `declarations`, `population` (SHA-256 of
the same ordered list of declaration identities) and `events` mapping
common operation names to nonnegative integer counts. Match definitions
at collection time. The tool rejects different populations, inputs or
event sets. It reports absolute and per-declaration gaps and leaves a
ratio undefined for a zero denominator. Event ratios cannot establish
instruction savings.
