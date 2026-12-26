# Diesis · Independent proof checking for Lean 4

**Did the proof establish the theorem you asked for, using only the axioms
you allow?** Diesis gives you a second check in a separate C# kernel. It
checks every declaration in a Lean export, derives inductive recursors and
reports the axioms behind each theorem you select. Run it locally, in CI or
as the verification step for an AI proof agent.

## Install and check a file

Install the .NET 11 SDK. Choose the tool for the Lean version that produced
your export. Lean 4.38.0-rc1 uses `lean4export` format 3.2.0. The earlier
profiles use 3.1.0. The commands can be installed side by side.

| Lean | Install | Check a file |
|---|---|---|
| 4.35.0, 4.36.0 | `dotnet tool install --global Diesis` | `diesis --check-export proof.ndjson` |
| 4.37.0 | `dotnet tool install --global Diesis.Lean.4.37.0` | `diesis-4.37.0 --check-export proof.ndjson` |
| 4.37.1 | `dotnet tool install --global Diesis.Lean.4.37.1` | `diesis-4.37.1 --check-export proof.ndjson` |
| 4.38.0-rc1 | `dotnet tool install --global Diesis.Lean.4.38.0-rc1` | `diesis-4.38.0-rc1 --check-export proof.ndjson` |

**Version 1.7.4 repairs wrong verdicts. Please update.** Every earlier version accepts some invalid files
that were made by hand. For those that 1.7.1 to 1.7.3 accept no proof of `False` is known; versions before 1.7.1
accept even [proofs of `False`](https://github.com/michaelreaton/Diesis/blob/main/docs/changes.md#changes-in-171).
See [what was wrong](https://github.com/michaelreaton/Diesis/blob/main/docs/changes.md#changes-in-174).

Version 1.7 checks faster and answers new questions:
[`--why`](#find-out-which-proof-to-finish-first) shows which unfinished proof to finish first,
[`--changed`](#check-again-after-an-edit) checks only what an edit can have broken, and
[`--seal`](#see-which-proofs-need-a-definition-to-unfold) finds the proofs that need a definition to unfold.
Against 1.6.0, these tools take 6% less time on Mathlib and 10% less on `Init` with eight threads. Mathlib now
needs 9.5 GB of memory in place of 6.8.
Each tool still requires its matching Lean profile.

.NET programs can call the checker directly with the package
[`Diesis.Kernel`](https://github.com/michaelreaton/Diesis/blob/main/docs/library.md).

To upgrade an existing installation, replace `install` with `update` in
the matching command. Regenerate any manifests pinned to the previous build.

Try the Lean standard library in a Lean 4.37.1 project with
[lean4export](https://github.com/leanprover/lean4export) installed.

```sh
lake env leanexport Init > init.ndjson
diesis-4.37.1 --check-export init.ndjson --jobs 8
```

## Verify a specific theorem

A valid export can omit the theorem you wanted. Name it explicitly, both when you write the export and when
you check it. For example, in a Lean 4.37.1 project `ExampleProof`, the following writes `ExampleProof.correctness`
with all that it rests on. The check requires that theorem and restricts its axioms.

```sh
lake env leanexport ExampleProof -- ExampleProof.correctness > proof.ndjson
diesis-4.37.1 --check-export proof.ndjson \
  --target ExampleProof.correctness \
  --allow-axioms propext,Quot.sound,Classical.choice \
  --json report.json
```

To also pin the statement, set `EXPECTED_SHA256` to the 64-digit hexadecimal
`targets[].statement` fingerprint from a **trusted** copy of the intended
statement. Keep it independent of the proof being evaluated.

```sh
diesis-4.37.1 --check-export proof.ndjson \
  --expect-statement "ExampleProof.correctness=${EXPECTED_SHA256}" \
  --allow-axioms propext,Quot.sound,Classical.choice \
  --json report.json
```

For automated acceptance, require exit 0, `verdict` equal to `accepted`,
`policyJudged` equal to `true` and the expected passing target and fingerprint.
Verify the export digest and `kernel` identity against the inputs and build
you intended to run. A different build requires a new manifest.

The JSON `reason` distinguishes a malformed export from a rejected proof
(both exit 1). Exit 2 means the checker declined to decide. Exit 3 means a
policy or manifest was refused. Treat a missing report or any nonzero exit as
a failed verification. Enforce time and memory limits for untrusted inputs.

## Compare two versions of a library

A theorem can keep its text and lose its meaning when a definition under it
changes. After an edit, an upgrade or an AI agent's rewrite, compare the new
export with one you trust.

```sh
diesis-4.37.1 --compare before.ndjson after.ndjson
```

Diesis checks every declaration of the new export. It then lists the theorems
that are missing, mean something else or rest on a new axiom, and names the
definition behind each change. When a definition was only written another way,
the kernel proves the old and new one equal and the theorems are kept. Exit 0
means the new export was accepted and nothing was lost, and exit 3 means
something was. The old export is read and not checked.

## Check again after an edit

Most of an export is the same after an edit. This command checks what changed
and everything that rests on it:

```sh
diesis-4.37.1 --changed project.ndjson
```

The first run checks everything and writes a record next to the export. Later
runs use it, whatever numbers and order the lines have, and list what is new,
different, affected or gone. The verdict and the exit code are those of a full
check. Keep the record where only you can write to it: Diesis trusts it. In CI,
or for a record from someone else, use a manifest with its SHA-256 instead. The
gain is large when little rests on the change. When a large part of a library
does, a run takes longer than a full check.

## Find out which proof to finish first

In an unfinished project many theorems rest on `sorryAx`. Ask which unfinished
proof holds up the most of them.

```sh
diesis-4.37.1 --why sorryAx project.ndjson --target Project.main
```

Diesis checks the export and lists the declarations that use `sorry`, each with
the number of theorems that become free of it once that one alone is finished.
For each target it shows a shortest path to the axiom and everything that must
be finished first. It works for any axiom: `--why Classical.choice` shows which
lemmas make a library classical. Exit 0 means that the export was accepted and
the report was made. It does not mean that nothing rests on the axiom.

## See which proofs need a definition to unfold

Before you seal a definition or change its body, ask which proofs look inside it.

```sh
diesis-4.37.1 --seal Project.helper project.ndjson
```

Diesis checks the export, then checks what rests on the definition again with its body
hidden, and lists the proofs that fail. Exit 0 means that none did, and exit 3 that
some did or that the trial could not finish. This tests compiled proofs. A changed
source can make a tactic choose another proof.

## How fast is it?

**Diesis 1.7.4 placed 5th of 32** in the
[26 December 2026 Lean Kernel Arena results](https://github.com/leanprover/lean-kernel-arena/actions/runs/51921097405).
It accepted every valid proof and rejected every invalid one. These results
include startup on Lean 4.38.0-rc1 with eight workers. The Arena runs a native
build of the same source. These tools run on the .NET runtime, which needs more
time to start.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 125,019,719 | 21 ms | 114 ms | 60.2 MiB |
| Init | 7,123,377,456 | 1.19 s | 1.22 s | 1.62 GiB |
| Mathlib | 105,696,911,817 | 17.62 s | 15.81 s | 8.50 GiB |

The [Arena](https://arena.lean-lang.org/) ranks checkers by correctness
first, then by Mathlib instructions. It calculates virtual CPU time at
six billion instructions per second. Wall time measures elapsed time
on the runner. Results can vary by machine and Lean version.

1.7.1 to 1.7.4 are as fast as 1.7.0. See the
[1.7.0 performance notes](https://github.com/michaelreaton/Diesis/blob/main/docs/performance.md#diesis-170)
for local comparisons and the measurement method.

See the [checker documentation](https://github.com/michaelreaton/Diesis#readme)
for all options, exit codes and known differences from Lean.
