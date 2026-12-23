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

Version 1.7.0 adds [`--why`](#find-out-which-proof-to-finish-first), which shows which unfinished proof to
finish first. The checker is the one of 1.6.0. With its workers on one
processor socket it takes 7% less time than 1.5.1 on full Mathlib and 9% more on
`Init`. Files the size of `Init` need about 12% more memory. On a server with two
sockets, runs spread over both can take longer than with 1.5.1.
Verdicts are those of 1.4.0. Each tool still requires its
matching Lean profile.

To upgrade an existing installation, replace `install` with `update` in
the matching command. Regenerate any manifests pinned to the previous build.

Try the Lean standard library in a Lean 4.37.1 project with
[lean4export](https://github.com/leanprover/lean4export) installed.

```sh
lake env leanexport Init > init.ndjson
diesis-4.37.1 --check-export init.ndjson --jobs 8
```

## Verify a specific theorem

A valid export can omit the theorem you wanted. Name it explicitly. For
example, if your Lean 4.37.1 export contains `ExampleProof.correctness`,
the following check requires that theorem and restricts its axioms.

```sh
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

## How fast is it?

**Diesis 1.5.0 placed 2nd of 24** in the
[23 December 2026 Lean Kernel Arena run](https://github.com/leanprover/lean-kernel-arena/actions/runs/51285978296/job/158426047281).
It accepted every valid proof and rejected every invalid one. These results
include startup on Lean 4.38.0-rc1 with eight workers. The Arena runs a native
build of the same source. These tools run on the .NET runtime, which needs more
time to start.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 126,887,067 | 21 ms | 64 ms | 59.2 MiB |
| Init | 8,998,418,978 | 1.50 s | 1.77 s | 1.23 GiB |
| Mathlib | 148,388,738,504 | 24.73 s | 22.04 s | 5.96 GiB |

The [Arena](https://arena.lean-lang.org/) ranks checkers by correctness
first, then by Mathlib instructions. It calculates virtual CPU time at
six billion instructions per second. Wall time measures elapsed time
on the runner. Results can vary by machine and Lean version.

The table reports 1.5.0, the last version the Arena has scored. See the
[1.5.0 performance notes](https://github.com/michaelreaton/Diesis/blob/main/docs/performance.md#diesis-150)
for local comparisons and the measurement method.

See the [checker documentation](https://github.com/michaelreaton/Diesis#readme)
for all options, exit codes and known differences from Lean.
