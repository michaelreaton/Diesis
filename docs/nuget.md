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

Diesis 1.2.0 uses the V5 checker for all four tools. It checks groups of
dependent arguments together, reuses verified type information and speeds
up reading large exports. Each tool still requires its matching Lean profile.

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

On 18 December 2026 the [Lean Kernel Arena](https://arena.lean-lang.org/)
reported **40.45 seconds for full Mathlib** with eight workers on the Lean
4.36.0 entry, the fastest C# checker in that run. See the
[measured revision and comparison with Lean](https://github.com/michaelreaton/Diesis#lean-kernel-arena-benchmarks)
for the exact build and workload. Other versions and machines can differ.

See the [checker documentation](https://github.com/michaelreaton/Diesis#readme)
for all options, exit codes and known differences from Lean.
