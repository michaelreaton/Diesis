# Diesis · Independent proof checking for Lean 4

**Did the proof establish the theorem you asked for, using only the axioms
you allow?** Diesis gives you a second check in a separate C# kernel. It
checks every declaration in a Lean export, derives inductive recursors and
reports the axioms behind each theorem you select. Run it locally, in CI or
as a second check after an AI agent says that a proof is done.

## Install and check a file

Install the .NET 11 SDK, then the tool:

```sh
dotnet tool install --global Diesis
diesis                                # in the folder of a built Lean project
diesis --check-export proof.ndjson    # a file that leanexport wrote
```

It has the kernels for Lean 4.33.1, 4.34.0, 4.34.1, 4.35.0, 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1, and takes the one that the project or the file
asks for. With `--lean 4.37.1` you say which one, whatever the file says. Do this for files from others, so
that a file does not choose the rules it is checked by. A file of another version is then declined.

`Diesis.Lean.4.37.0`, `Diesis.Lean.4.37.1` and `Diesis.Lean.4.38.0-rc1` are the same kernels as tools of their own,
with commands such as `diesis-4.37.1`. All of them can be installed side by side. Lean 4.38.0-rc1 uses `lean4export` format 3.2.0, the
earlier versions 3.1.0.

**New in 2.2:**

- A repair: 2.0.0 to 2.1.1 can accept a proof of `False` from a large file that was made for it, when more than one worker checks it.
  [What was wrong](https://github.com/michaelreaton/Diesis/blob/main/docs/changes.md#changes-in-220). Some models of C# methods were wrong, too.
- `diesis --model` reads more C#: `float`, more of texts, objects that keep an array, loops in static constructors and more.
  [How much it can read](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/progress.md).
- `diesis --changed-tests` runs only the tests that a change can reach. `diesis --slow-tests` finds the tests that a proof could replace.
- The kernel needs 6.7% fewer instructions than 2.1.1 on Mathlib with eight workers.

**New in 2.1:**

- Many more C# methods can be proved: texts, spans, `BigInteger`, the rounding of `decimal`, LINQ over arrays and lists, `try` with `catch`, dates and flags.
- Some models of 2.0.0 were wrong for certain C# calls, so please update if you prove C# methods.
  [What they were](https://github.com/michaelreaton/Diesis/blob/main/docs/changes.md#changes-in-210).
- The kernel needs 3.7% fewer instructions and less memory on Mathlib.

**New in 2.0:**

- `diesis --propose` looks at the compiled condition of a C# test, finds an input that breaks it, or proves it for every input. The package
  `Diesis.Proving` then checks the proof against the loaded method in every `dotnet test`.
  See [your first proof](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/first-proof.md).
- `diesis` without arguments checks the project in the current folder, without an export.
- A second kernel, which shares no code with the first, checks every file it can finish in ten seconds. Only what both say is a verdict.
- `diesis mcp` answers an AI agent's questions about a project and checks one new file at a time.
- 19% fewer instructions than 1.7.4 on Mathlib with eight threads, in the native program that enters the Lean Kernel Arena.

**Please update from any earlier version.** Those before 1.7.4 accept other invalid files that were made by hand, and those before 1.7.1
even [proofs of `False`](https://github.com/michaelreaton/Diesis/blob/main/docs/changes.md#changes-in-171) with one worker.
Up to 1.7.4 the kernels for Lean 4.35 and 4.36 also accept some equations that Lean refuses. No false statement is known to follow from them.
[All changes](https://github.com/michaelreaton/Diesis/blob/main/docs/changes.md) are listed.

.NET programs can call the checker directly with the package
[`Diesis.Kernel`](https://github.com/michaelreaton/Diesis/blob/main/docs/library.md).

To upgrade an existing installation, replace `install` with `update`. Regenerate any manifests pinned to the previous build.

## Check a Lean project

In the folder of a built Lean project, call the tool without arguments. There is nothing to export.

```sh
diesis
```

It checks every theorem of the project with all it rests on and answers with one line, or with the finding, its file and line and
the next step. It does not pass a `sorry`, an axiom of the project, a file that was edited after the build, or a theorem
that Lean left out because of an error. `--json -` writes the same facts for a program. See
[the design](https://github.com/michaelreaton/Diesis/blob/main/docs/design.md#16-a-project-folder-without-an-export)
for what is compared.

## Check an export

Try the Lean standard library in a Lean 4.37.1 project with
[lean4export](https://github.com/leanprover/lean4export) installed.

```sh
lake env leanexport Init > init.ndjson
diesis --check-export init.ndjson --jobs 8
```

## Verify a specific theorem

A valid export can omit the theorem you wanted. Name it explicitly, both when you write the export and when
you check it. For example, in a Lean 4.37.1 project `ExampleProof`, the following writes `ExampleProof.correctness`
with all that it rests on. The check requires that theorem and restricts its axioms.

```sh
lake env leanexport ExampleProof -- ExampleProof.correctness > proof.ndjson
diesis --check-export proof.ndjson \
  --target ExampleProof.correctness \
  --allow-axioms propext,Quot.sound,Classical.choice \
  --json report.json
```

To also pin the statement, set `EXPECTED_SHA256` to the 64-digit hexadecimal
`targets[].statement` fingerprint from a **trusted** copy of the intended
statement. Keep it independent of the proof being evaluated.

```sh
diesis --check-export proof.ndjson \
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
diesis --compare before.ndjson after.ndjson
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
diesis --changed project.ndjson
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
diesis --why sorryAx project.ndjson --target Project.main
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
diesis --seal Project.helper project.ndjson
```

Diesis checks the export, then checks what rests on the definition again with its body
hidden, and lists the proofs that fail. Exit 0 means that none did, and exit 3 that
some did or that the trial could not finish. This tests compiled proofs. A changed
source can make a tactic choose another proof.

## How fast is it?

**Diesis 2.3.0 placed 5th of 45** in the
[2 January 2027 Lean Kernel Arena results](https://github.com/leanprover/lean-kernel-arena/actions/runs/53223709733).
It gave no wrong verdict. It declined one test that comes from a newer Lean than 4.38.0-rc1, the version it reads. These results
include startup on Lean 4.38.0-rc1 with eight workers. The Arena runs a native
build of the same source. These tools run on the .NET runtime, which needs more
time to start.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 114,888,891 | 19 ms | 114 ms | 71.8 MiB |
| Init | 5,456,892,650 | 0.91 s | 0.92 s | 1.90 GiB |
| Mathlib | 77,849,479,830 | 12.97 s | 13.58 s | 7.86 GiB |

The [Arena](https://arena.lean-lang.org/) ranks checkers by correctness
first, then by Mathlib instructions. It calculates virtual CPU time at
six billion instructions per second. Wall time measures elapsed time
on the runner. Results can vary by machine and Lean version.

See the [performance notes](https://github.com/michaelreaton/Diesis/blob/main/docs/performance.md)
for comparisons with earlier versions and the measurement method.

See the [checker documentation](https://github.com/michaelreaton/Diesis#readme)
for all options, exit codes and known differences from Lean.
