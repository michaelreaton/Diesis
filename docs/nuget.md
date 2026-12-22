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
| 4.36.0 | `dotnet tool install --global Diesis` | `diesis --check-export proof.ndjson` |
| 4.37.0 | `dotnet tool install --global Diesis.Lean.4.37.0` | `diesis-4.37.0 --check-export proof.ndjson` |
| 4.37.1 | `dotnet tool install --global Diesis.Lean.4.37.1` | `diesis-4.37.1 --check-export proof.ndjson` |
| 4.38.0-rc1 | `dotnet tool install --global Diesis.Lean.4.38.0-rc1` | `diesis-4.38.0-rc1 --check-export proof.ndjson` |

Version 1.3.1 reuses verified types across groups of arguments, shares
functions that differ only in how they number the variables they capture,
and spends less time compiling code at startup. On Linux it returns unused
pages to the operating system earlier. It also fixes a fault in 1.3.0 at the
stack limit. Each tool still requires its matching Lean profile.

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

## How fast is it?

**Diesis 1.3.0 placed 3rd of 21** in the
[22 December 2026 Lean Kernel Arena run](https://github.com/leanprover/lean-kernel-arena/actions/runs/51025522401/job/157537238114).
It returned a verdict on all 488 tests with no wrong answers. These
results include startup on Lean 4.38.0-rc1 with eight workers.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 2,633,773,083 | 439 ms | 418 ms | 185.5 MiB |
| Init | 24,835,890,012 | 4.14 s | 2.58 s | 1.67 GiB |
| Mathlib | 279,481,675,680 | 46.58 s | 26.46 s | 5.92 GiB |

The [Arena](https://arena.lean-lang.org/) ranks checkers by correctness
first, then by Mathlib instructions. It calculates virtual CPU time at
six billion instructions per second. Wall time measures elapsed time
on the runner. Results can vary by machine and Lean version.

The table reports the published 1.3.0 run. See the
[1.3.1 performance notes](https://github.com/michaelreaton/Diesis/blob/main/docs/performance.md#diesis-131)
for local comparisons and the measurement method.

See the [checker documentation](https://github.com/michaelreaton/Diesis#readme)
for all options, exit codes and known differences from Lean.
