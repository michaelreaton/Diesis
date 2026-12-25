# Diesis

*QED, PDQ.*

**Your AI wrote a proof. Is it real?** Lean built it without an error, but that is the word of one
program, and a build does not mention an axiom that slipped in three files away. Diesis is a second,
independent proof checker for [Lean 4](https://lean-lang.org/). It checks every step again and names
every axiom your theorem rests on, unfinished proofs (`sorry`) included.

**All of Mathlib in 15 seconds.** Lean's own kernel took 649 seconds for it. Diesis used eight threads
and Lean's kernel one. In processor time it was 63 seconds against 649. Both are official results of
the [Lean Kernel Arena](https://arena.lean-lang.org/) for the same exported file, on Lean 4.38.0-rc1 and
the same type of machine, from runs on different days:
[Diesis 1.7.1](https://github.com/leanprover/lean-kernel-arena/actions/runs/51772789353/job/160054740879) on 25 December 2026,
[Lean's kernel](https://github.com/leanprover/lean-kernel-arena/actions/runs/50504251074/job/155834633679) on 19 December.

![Lean builds a theorem without a warning. Diesis refuses it and names the axiom it rests on, which stands in another file.](docs/demo.svg)

This is the output of a real run on an example made for this page
([script](scripts/record-demo.py)). Lean shows the axiom too, if you ask it with `#print axioms`.

## Try it

You need the [.NET 11 SDK](https://dotnet.microsoft.com/download) and a Lean project that is built. For
Lean 4.37.1:

```sh
dotnet tool install --global Diesis.Lean.4.37.1
lake env leanexport MyProject -- my_theorem > proof.ndjson
diesis-4.37.1 --check-export proof.ndjson --target my_theorem --allow-axioms propext,Quot.sound,Classical.choice
```

Those three axioms are Lean's standard ones. The last line of the output is the verdict. `leanexport` comes
with Lean. The [other tools](#install-the-command-line-tool) are for Lean 4.35.0, 4.36.0, 4.37.0 and 4.38.0-rc1.

## Check every pull request

```yaml
    steps:
      - uses: actions/checkout@v7
      - uses: michaelreaton/Diesis@v1.7.1
```

This builds your project on GitHub and checks all of its proofs. A wrong proof, a `sorry` or a new axiom fails
the run and is marked at its line. See [the action](docs/github-action.md) for the complete file, its
options and what a pass means.

## What it tells you, and what it does not

It tells you:

- whether every definition, theorem and inductive type in the export is well typed, by rules written
  down in [docs/design.md](docs/design.md). A run that cannot decide says so and never counts as a pass
- which axioms a theorem rests on
- whether a theorem still [states what you read](#gate-options), by a fingerprint of the statement and of
  every definition under it

It does not tell you:

- whether the statement says what you meant. A person has to read it
- whether the export is what the source says. Lean writes the export, and Diesis reads no `.lean` or `.olean` files
- anything about `unsafe` or `partial` code, which no proof can use

Most of the code was [written by AI assistants](#how-this-was-written), and nobody who had written a proof
kernel before has audited it. The [known gaps](#known-gaps) are listed. Use it beside Lean's kernel, not in its place.

## What else it can do

| Question | Command |
|---|---|
| Do my theorems still mean the same after a change? | [`--compare`](#compare-two-versions-of-a-library) |
| What has to be checked again after an edit? | [`--changed`](#check-again-after-an-edit) |
| Which unfinished proof should I finish first? | [`--why`](#find-out-which-proof-to-finish-first) |
| Which proofs need a definition to unfold? | [`--seal`](#which-proofs-need-a-definition-to-unfold) |
| Can my .NET program check a proof itself? | [`Diesis.Kernel`](#use-it-from-a-net-program) |

[What changed in each release](docs/changes.md)

## Install the command-line tool

With the .NET 11 SDK, install the tool matching your Lean version from NuGet.

```sh
dotnet tool install --global Diesis             # Lean 4.36.0 and 4.35.0
dotnet tool install --global Diesis.Lean.4.37.0 # Lean 4.37.0
dotnet tool install --global Diesis.Lean.4.37.1 # Lean 4.37.1
dotnet tool install --global Diesis.Lean.4.38.0-rc1 # Lean 4.38.0-rc1
```

The commands are `diesis`, `diesis-4.37.0`, `diesis-4.37.1` and
`diesis-4.38.0-rc1` respectively. They can coexist. See the
[tool guide](docs/nuget.md) for updates and a first check.

## Use it from a .NET program

The `Diesis.Kernel` package runs the same check inside your program. One call takes an export
and returns accepted, rejected or declined, the reason, and the axioms each theorem rests on.

```csharp
CheckResult result = ProofChecker.Check("proof.ndjson", new CheckOptions { Names = ["my_theorem"] });
```

There is one package per Lean version, as with the tools. The [library guide](docs/library.md)
shows what to check besides the verdict. It also covers memory: a large proof can end the
program that checks it, so files you do not trust belong in a process of their own.

## What it checks

Diesis is an independent implementation of the Lean 4 kernel in C# on .NET 11. It reads an
environment exported by [`lean4export`](https://github.com/leanprover/lean4export) and checks
every declaration in it: it infers and compares types, derives the recursors of every inductive
type itself, and reports whether it accepts the file, rejects it, or could not decide.

For each declaration in the export, in file order:

- **Definitions, theorems and opaque constants.** The type is a type, the value has that type,
  universe parameters are declared and distinct, and a theorem states a proposition.
- **Inductive types**, including mutual and nested ones. The kernel checks the declared types and
  constructors (parameter telescopes, universe levels, strict positivity), derives every recursor,
  and the driver requires each exported recursor to be identical or definitionally equal to the
  derived one. Reduction always uses the derived recursors.
- **Quotients.** `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are admitted only at their
  canonical types, and only once `Eq` has its canonical definition.
- **Axioms** are admitted after their type is checked, and counted.
- **Built-ins.** `Nat`, `Bool`, the accelerated `Nat` operations, `Char.ofNat`, `String.ofList` and
  the four annotation gadgets (`optParam` and its relatives) are admitted only as the declarations
  Lean's core library gives them. The kernel computes with them, and gives a literal a type, only
  after that.

Declarations marked `unsafe` or `partial` make the file ill-formed. The rules, the order in which
they are applied and the places where they differ from Lean's own kernel are described in
[docs/design.md](docs/design.md).

Since 15 December 2026 there are two implementations of typing, equality and reduction in the
kernel. Definitions, theorems, opaque constants and axioms are checked by the newer one, which
works on interned values and closures (`ValueChecker`, the default). Inductive types, quotients
and the built-ins are admitted by the older one, which works on terms (`TypeChecker`); the
newer one also hands it some comparisons of a closed term with `Bool.true` or `Bool.false`.
`DIESIS_VALUE_CHECKER=0` checks everything with the older one. Both follow the same rules in
the same order, and the tests run on both.

## Build and run

Requires the exact .NET SDK in `global.json`. Release builds normalize checkout paths.
Run `bash scripts/check-reproducible-build.sh` on Linux to compare the committed revision
in two clean clones and verify that one can use the other’s manifest.

```
dotnet build src/Diesis.Cli -c Release
dotnet test tests/Diesis.Tests -c Release
dotnet src/Diesis.Cli/bin/Release/net11.0/diesis.dll --check-export <file.ndjson>
dotnet src/Diesis.Cli/bin/Release/net11.0/diesis.dll --check-export <file.ndjson> --jobs 8
```

The default build targets **Lean 4.36.0** and also checks exports of 4.35.0, which has the
same kernel rules. For **Lean 4.37.1**, use
`dotnet build src/Diesis.Cli -c Release -p:LeanVersion=4.37.1` and run
`dotnet artifacts/lean-4.37.1/bin/Diesis.Cli/release/diesis.dll --check-export <file.ndjson>`.
Use `4.37.0` or `4.38.0-rc1` in both places for the other profiles.
Add `-p:DiesisV5=true` to the build and test commands to match the
kernel used in the 1.2.x NuGet tools and the Arena build.
Each build has fixed kernel rules.
Use the matching toolchain's bundled `leanexport`. Unknown or mismatched toolchains
are declined, with explicit exceptions for historical Arena inputs in the default build.
See [Lean versions and releases](docs/lean-versions.md) for exact pins and checks.

Lean 4.38.0-rc1 uses `lean4export` format 3.2.0. Earlier profiles use 3.1.0. When the check runs to its end, the last line of
output is `VERDICT accepted`, `rejected` or `declined` (or, for the additional checks below, `refused`), and the
exit code follows the Lean Kernel Arena's convention. Every other outcome has a status from the
`sysexits` range, so it cannot be read as a verdict, and prints no `VERDICT` line:

| Exit code | Meaning |
|---|---|
| 0 | Accepted: every declaration was checked. |
| 1 | Rejected: the kernel found a declaration ill-typed, or the file is not a well-formed export (bad JSON, a record cut short). |
| 2 | Declined: no verdict. A declaration ran into a limit the caller set or the stack (see below), or the file is not in a format this checker reads (unknown format version, no header), or it has more distinct terms than the term table holds (2^30 − 1). |
| 3 | Refused: only with gate options, `--compare`, `--why` or `--seal` (below). The kernel accepted every declaration. A target broke the policy or is missing, a theorem lost its meaning, the manifest or old export cannot be used, or an opacity trial failed or could not finish. |
| 64 | The command line was not understood. |
| 66 | The input file could not be opened or read. |
| 70 | Internal error: the checker itself failed. The declaration being checked and the exception are printed. A defect to report, never a verdict. |
| 75 | The run stopped at a memory ceiling or the machine ran out of memory. No verdict. (Until 10 December 2026 this was 70.) |

Use `--memory-limit BYTES` after the export path to request a positive process memory
ceiling. If `DIESIS_MEMORY_LIMIT_BYTES` is also set, the tighter limit applies. Checking
then uses one worker. Sampling can overshoot the requested value. Use an external
memory and time limit where strict containment is required.

### Gate options

Options after the file name ask, for named declarations, what a caller needs beyond "every
declaration is well typed". A plain `--check-export <file>` takes none and is unchanged.

```
# what does mid_in_range rest on, and what does it state?
diesis --check-export closure.ndjson --target mid_in_range
# refuse any target that rests on an axiom other than the three standard ones
diesis --check-export cert.ndjson --target ExampleProof.correctness --allow-axioms propext,Quot.sound,Classical.choice
# the target must be this theorem, stating exactly this
diesis --check-export cert.ndjson --expect-statement ExampleProof.correctness=<64 hex digits>
# a declaration of another kind
diesis --check-export cert.ndjson --expect-kind Extracted.program=definition
# allow an axiom of your own, pinned by its statement
diesis --check-export cert.ndjson --target T --allow-axioms propext,myAx=<64 hex digits>
# every theorem in the file, and a JSON report
diesis --check-export cert.ndjson --all-theorems --allow-axioms propext,Quot.sound --json report.json
# check a base once and record what was checked; later, check a certificate against it
diesis --check-export base.ndjson --write-manifest base.manifest.json
diesis --check-export cert.ndjson --manifest base.manifest.json --manifest-sha256 <64 hex digits> --target T
```

For each target the gate prints its kind, its statement fingerprint (SHA-256 over its type and
universe parameters, independent of the export's numbering) and the axioms it rests on, computed
as Lean's `#print axioms` computes them. A target must exist and, unless `--expect-kind` says
otherwise, be a theorem. An allowed axiom must have the statement Lean gives it (built in for the
three standard axioms; `NAME=SHA256` for any other). With a manifest, the definitions, theorems,
opaque constants and axioms whose content fingerprint it lists are admitted without being checked,
everything else is checked, and the last line says how many of each. Definitions, the soundness
argument and its assumptions are in [docs/design.md](docs/design.md#9-the-gate-axiom-report-fingerprints-and-manifests).

For certificate checks, name the expected theorem. An export ending at a record boundary
can be a valid prefix missing the intended theorem. `--allow-axioms` requires a target
selector (exit 64 if omitted). `--all-theorems` refuses an export containing no theorems
(exit 3), but cannot detect a missing theorem if others are present.

Statement pins default to `--statement-scheme v1`, which includes universe parameter names.
Use `--statement-scheme v2` both when obtaining the pin and when checking it to allow
consistent renaming of the target's universe parameters. Pins for allowed axioms and
manifest entries keep their original scheme. Regenerate manifests when the build changes.

With `--jobs N` the kernel check and the report use several threads, and the verdict and the report are
the same. `Init` (66,678 declarations) with every theorem as a target took 8 s with four threads and 25 s
with one. `--manifest`, `--write-manifest` and `--memory-limit` keep the check on one thread.

Every JSON report identifies the build in `kernel`. The `reason` field distinguishes a
`malformed-export` from a `kernel-rejected` declaration (exit 1) and a `manifest-refused`
run from a `policy-refused` target (exit 3). To admit a certificate, require exit 0,
`verdict: accepted`, `policyJudged: true`, the expected passing target, and the expected
export and build digests. See [the report contract](docs/design.md#94-exit-status).

### Compare two versions of a library

A proof can pass every check and still prove less than it did yesterday. If someone, or an AI
agent, weakens a definition, every theorem about it reads as before and means something else.
`--compare` checks the new export in full and then tells you which theorems of the old one still
mean the same, rest on no new axiom, and, for the others, which definition is to blame.

```
diesis --compare before.ndjson after.ndjson
```

For the two versions of a small sorting library in
[tests/fixtures/compare](tests/fixtures/compare) it prints (exit 3):

```
Checking after.ndjson against before.ndjson
Kernel     accepted the new export: 98 declarations checked, 1 axiom among them
Compared   15 theorems of before.ndjson; 1 private or generated helper left out

CHANGED    definition Sorted says something else
             value
               before  fun l => List.Pairwise (fun a b => a ≤ b) l
               after   fun l => List.Pairwise (fun a b => a ≤ b ∨ b ≤ a) l
             the kernel does not find the two equal by definition
             under 1 theorem: sort_sorted
LOST       theorem sort_sorted reads the same and means something else (because of Sorted)
LOST       theorem sort_nil now also rests on sorryAx (an unfinished proof)
LOST       theorem sort_singleton is not in the new export, where sort_single states the same

Rewritten  1 declaration the kernel proved equal to the old by definition: twice
Finished   1 theorem no longer resting on sorryAx: todo
Gone       3 lemmas the old proofs used, not compared: Eq.subst, heq_of_eq, Nat.le_trans
Kept       12 of 15 theorems

VERDICT   refused: the kernel accepted the new export, and 3 of 15 theorems did not keep their meaning and axioms
```

`sort_sorted` has the same text and the same kind of proof in both files, and Lean accepts both.
Its definition of "sorted" now holds of every list. `twice` was only written another way: the
kernel proved the old and the new one equal, so the theorems about it are kept.

| Option | Effect |
|---|---|
| `--target NAME` | Compare only this declaration, of any kind. Can be repeated |
| `--all-theorems` | Compare every theorem, also private and generated helpers and lemmas that only served other proofs |
| `--allow-axioms A,B=SHA256` | The theorems may rest on these axioms and no others, whatever they rested on before |
| `--json PATH` | Also write the report as JSON |
| `--jobs N` | Check the new export on several threads |
| `--memory-limit BYTES` | Stop, with no verdict, at this much process memory |
| `--list N`, `--width N` | Show this many entries of each list (20, or `all`) and this many characters of each term (200). The counts are always complete, and the report says what it leaves out |
| `--steps N` | Give up on proving one rewritten definition equal after this many kernel steps (1,000,000, or `none`). It then counts as changed |

Exit 0 means that the kernel accepted the new export and that every theorem compared was kept. A
new export that is rejected (1) or declined (2) ends as `--check-export` ends it and is not
compared. The old export is only read, not checked: it says what you expect, so use a version you
trust. Both files must come from the Lean version of the build. Comparing `Init` with itself took
17 seconds, against 12 for the check alone. How it decides, and when it reports
more change than there is, is in [docs/design.md](docs/design.md#12-comparing-two-exports).

### Check again after an edit

After an edit most of an export is what it was. `--changed` checks what is new or different, and everything that
rests on it, and leaves out the rest:

```
diesis --changed project.ndjson
```

The first run checks everything, as `--check-export` does, and writes a record of it to
`project.ndjson.checked`. Every later run of the same command compares the export with the record. For a
small compiler on top of Lean's `Init`, in which one lemma got another proof, the second run printed:

```
Checking project.ndjson
Record     project.ndjson.checked
Unchanged     58,606  accepted by an earlier run of this build, as the record says
Changed            1  new, or not as they were
Affected           2  as they were, but resting on something that is not
Removed            1  no longer in the export

Changed:
  theorem Demo.run_append

Affected:
  theorem Demo.compile_ok
  theorem Demo.compile_double

Removed:
  theorem Demo.run.eq_1

Kernel     checked 114 declarations, and took over 1,252 unchanged ones they rest on
Record     written to project.ndjson.checked
Time       2.8 s: 0.9 s to compare, 1.1 s to check, 0.8 s to write the record
VERDICT   accepted: every declaration was checked, now or in the run that the record is from
```

It does not matter that Lean numbers every line anew, or in which order the declarations come. What counts is
whether a declaration, and everything below it, says the same. An axiom that is new or changed is listed
once more by itself. The exit codes are those of `--check-export`, and so is the verdict.
A run that rejects the export leaves the record as it was.

How long a run takes, with eight threads (23 December 2026, Lean 4.38.0-rc1, native build, medians of three on a
busy machine). In each row but the first three, one declaration was edited:

| Run | `Init`, 68,493 declarations | Mathlib, 820,355 declarations |
|---|---:|---:|
| `--check-export`, for comparison | 3.2 s | 41 s |
| First run, which writes the record | 6.2 s | 41 s |
| Nothing changed | 0.3 s | 2.3 s |
| Another proof near the end | 0.8 s | 3.8 s |
| Another proof in the middle | 1.0 s | 12 s |
| A wrong proof in the middle (rejected) | 1.1 s, a full check 7.7 s | 14 s, a full check 114 s |
| A definition that 14,585 others rest on | | **49 s** |
| A definition that most of `Init`, or a quarter of Mathlib, rests on | **4.3 s** | **59 s** |

The whole file is read in every run, because that is how a change is found. **It does not help** when a large
part of the library rests on what changed. On Mathlib a run was slower than a full check when 1.8% of the declarations were affected,
because checking those needs much of what is under them. The worst cases took about half as long again as a full check.
The record takes disk space too: 75 MB for `Init` and 1.2 GB for Mathlib.

| Option | Effect |
|---|---|
| `--record PATH` | Where the record is, if not next to the export |
| `--list N` | Name this many declarations of each kind (20, or `all`). The counts are always complete |
| `--json PATH` | Also write the report as JSON |
| `--jobs N` | Use this many threads. Without it, all there are, up to 8 |

**A record is only as trustworthy as the place it is kept in.** Whoever can write to it can make Diesis pass over
a wrong proof, and nothing in the file would show it. Keep it where you keep your own work. Do not take one from
someone else, and do not let a CI job reuse one that a pull request could have written. For that there is the
[manifest](#gate-options), whose SHA-256 you give on the command line. Against accidents the record is protected. If it is damaged, cut short
or from another build of Diesis or another Lean version, the run says so and checks everything.
Why this cannot let a wrong proof through is in [docs/design.md](docs/design.md#14-checking-only-what-changed).

### Find out which proof to finish first

Lean and the gate can tell you that a theorem rests on `sorryAx`. They do not say how it gets there, or
which unfinished proof to work on. `--why` checks the export in full and then answers both, for `sorryAx`
or any other axiom.

```
diesis --why sorryAx compiler.ndjson --target simplify_correct
```

For the small unfinished compiler in [tests/fixtures/why](tests/fixtures/why) it prints (exit 0):

```
Checking compiler.ndjson
Kernel     accepted the export: 168 declarations checked, 1 axiom among them
Subject    axiom sorryAx
Resting    15 of 60 theorems rest on it, and 1 other declaration

Where it enters: 5 declarations name sorryAx
  frees  above
      6      7  theorem run_append, in its proof
      4      6  theorem size_pos, in its proof
      1      3  definition simplify, in its value
      0      2  theorem simplify_eval, in its proof; rests on it through simplify as well; its statement rests on it too
      0      2  theorem size_two, in its proof; rests on it through size_pos as well
  frees: theorems that no longer rest on sorryAx once this use of it is gone, all else as it is
  above: theorems that rest on sorryAx through this declaration, whether or not in other ways too
  Removing one use is enough for 11 of the 15 theorems; the other 4 need several removed

What passes it on: 2 declarations that some other theorem rests on it only through
  frees  above
      5      6  theorem compile_run, freed with run_append
      4      5  theorem compile_correct, freed with compile_run
  frees: theorems that no longer rest on sorryAx once this declaration does not, by what it names
         being freed or by another proof or value of its own that needs none of it

Target     theorem simplify_correct rests on sorryAx. A shortest path:
             theorem simplify_correct, which names in its statement and proof
             definition simplify, which names in its value
             axiom sorryAx
           No one declaration is on every path.
           Freed once these 3 uses are gone: run_append, simplify, simplify_eval

VERDICT   accepted: every declaration was checked
```

`size_pos` is the first unfinished theorem in that file, and five theorems use it directly. One uses
`run_append`. Finishing `run_append` still does more: 6 theorems no longer rest on `sorryAx`, against 4.
Finishing `size_two` alone does nothing, because its proof also uses `size_pos`. Each of the three was
also proved in Lean, and counting again gave the same numbers.

The first list has the declarations that name the axiom themselves, which for `sorryAx` are the unfinished
ones. Its first column adds up: finishing two of them frees at least both numbers. The second list
has the declarations that only pass the axiom on. Those matter for an axiom that is there on purpose.
`--why Quot.sound` on Lean's `Init` shows that 24,947 of the 25,053 theorems that rest on it do so
only through `funext`, and `--why Classical.choice` that 10,523 of 22,020 do so only through
`WellFounded.fixF`.

| Option | Effect |
|---|---|
| `--target NAME` | Also show how this declaration comes to rest on the axiom: a shortest path, what is on every path, and which uses must go before it is free. Can be repeated |
| `--list N` | Show this many entries of each list (20, or `all`). The counts are always complete, and the report says what it leaves out |
| `--json PATH` | Also write the report as JSON |
| `--jobs N` | Check the export on several threads |
| `--memory-limit BYTES` | Stop, with no verdict, at this much process memory |

Instead of an axiom you can name any constant, and the report is about what uses it. "Rests on" is what
Lean's `#print axioms` means by it, and every theorem in the file counts, generated ones too. If a
statement itself names something that rests on the axiom, no new proof can free it, and the report says so.
Exit 0 means that the kernel accepted the export and the report was made, whatever it says. Use
`--allow-axioms` to refuse an axiom. A target that is not in the file is refused (3). On Mathlib the report
took about 6 seconds and 0.3 GB on top of the check. How it counts is in
[docs/design.md](docs/design.md#13-why-a-theorem-rests-on-an-axiom).

### Which proofs need a definition to unfold?

Before changing a definition, try hiding its body from the kernel. A theorem may
mention `sort` in its statement without caring how it works. A proof of
`sort [a] = [a]` by reflexivity needs the implementation of both `sort` and `insert`.

```sh
diesis --seal sort before.ndjson --seal insert --json seals.json
```

On the [sorting example](tests/fixtures/compare/before.lean), the trial for `sort`
flags `sort_nil`, `sort_singleton` and `sort_sorted`. The trial for `insert` flags
`sort_singleton` and `sort_sorted`. Both leave `zero_le_sort_length` alone.
The command shows the failing statements and separates equations with the subject
on one side from other proofs and from definitions.

On Mathlib for Lean 4.38.0-rc1, `--seal Array.map` examined 50,309 dependent
declarations and flagged just `Array.map.eq_1` and `Array.map_eq_foldl` (measured).
The latter proof uses a lemma about `Array.mapM`. The kernel needs to unfold
`Array.map` for the types to agree.

Diesis checks the original export in full, then tries **each definition separately**
as an opaque constant of the same type and value. Repeating `--seal` shares the full
check and dependency search. `--jobs N` or `--jobs auto` applies to that full check.
Use `--list N` or `--list all` for the entries per group in both text and JSON.
Counts include the omitted entries. `--memory-limit BYTES` applies to the whole run.

If a proof fails, the trial checks its statement and assumes it so that clients
can still be tested. A failed definition can likewise keep its type. Further
failures that could come from the lost body are marked as possible fallout.
When even the type fails, or an inductive family is unavailable, the report
names users it could not examine. These assumptions last only for the trial.

Exit 0 requires every trial to pass without repairs. Exit 3 means that the original
passed but a trial failed, could not finish, or was requested for something other
than a non-reserved definition. Input failures keep the usual checker status.
This tests compiled proof terms. Changing the source can make a tactic choose a
different proof, or break a tactic whose old proof still checks. There is little
to learn from a small export missing the clients you care about.
See [how the trials work](docs/design.md#15-which-proofs-need-a-definition-to-unfold).

## Lean Kernel Arena benchmarks

**Diesis 1.7.1 placed 2nd of 32** in the [25 December 2026 Arena results](https://github.com/leanprover/lean-kernel-arena/actions/runs/51772789353).
It gave the expected verdict on all 502 tests that have one: it accepted
every valid file, rejected every invalid one and declined none. It checked
Mathlib on Lean 4.38.0-rc1 in **15.02 seconds** using eight workers.

**Please update from any earlier version.** Up to 1.7.0, Diesis gives a wrong verdict on some tests that
the Arena added on 24 December 2026: it accepts four invalid files, three of which prove `False`.
See [what was wrong](docs/changes.md#changes-in-171).

### Published Mathlib results

Diesis 1.7.1 used **16.27% fewer retired instructions** on Mathlib than
[1.6.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/51442031595/job/158962808499),
which used 125.96 billion.

| Rank | Checker | Wrong verdicts | Retired instructions | Wall time | CPU time | Peak RSS |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | [doppio](https://github.com/leanprover/lean-kernel-arena/actions/runs/51665606787/job/159705844070) | 0 | 99.10 billion | 60.68 s | 59.77 s | 10.66 GiB |
| 2 | [**Diesis 1.7.1**](https://github.com/leanprover/lean-kernel-arena/actions/runs/51772789353/job/160054740879) | 0 | **105.46 billion** | **15.02 s** | 63.03 s | 8.51 GiB |
| 3 | [lean-jl](https://github.com/leanprover/lean-kernel-arena/actions/runs/51772789353/job/160054740933) | 0 | 178.72 billion | 107.53 s | 107.18 s | 12.44 GiB |
| 4 | [aitp](https://github.com/leanprover/lean-kernel-arena/actions/runs/51301042256/job/158477145535) | 0 | 237.62 billion | 8.50 s | 50.14 s | 0.80 GiB |
| 5 | [nano-lean](https://github.com/leanprover/lean-kernel-arena/actions/runs/51285978296/job/158426047439) | 0 | 332.66 billion | 33.29 s | 110.90 s | 5.69 GiB |
| 16 | [Lean’s kernel](https://github.com/leanprover/lean-kernel-arena/actions/runs/50504251074/job/155834633679) | 0 | 7,244.98 billion | 649.23 s | 649.06 s | 5.73 GiB |

The table shows the first five places and Lean’s own kernel. The
[live leaderboard](https://arena.lean-lang.org/) ranks checkers by
wrongly accepted proofs, then by wrongly rejected ones, then by Mathlib
instructions. It converts the count to virtual CPU time at six billion instructions per second.
Two checkers use fewer instructions than all of these and rank lower, because each rejected one valid file:
[bee-lean](https://github.com/leanprover/lean-kernel-arena/actions/runs/51558983272/job/159349909744) with 73.97 billion and
[lean-meat](https://github.com/leanprover/lean-kernel-arena/actions/runs/51590876873/job/159456431882) with 75.67 billion.
By wall time on Mathlib, Diesis is fourth and aitp is first.

### Diesis 1.7.1 by workload

These [eight-worker measurements](https://github.com/leanprover/lean-kernel-arena/actions/runs/51772789353/job/160054740879)
include process startup. Wall time measures how long each check took.

| Export | Retired instructions | Virtual CPU time | Wall time | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Init.Prelude | 120,241,742 | 20 ms | 64 ms | 59.6 MiB |
| Init | 7,120,664,125 | 1.19 s | 1.22 s | 1.62 GiB |
| Mathlib | 105,462,211,553 | 17.58 s | 15.02 s | 8.51 GiB |

## Measured results

**Diesis 1.7.1** accepted all 268 valid inputs and rejected all 234 invalid
ones in the [published Arena results](https://arena.lean-lang.org/results.json).
Of the 12 cases where either verdict is allowed, it accepted five and rejected
seven. There were no declines or timeouts.

On [Mathlib](https://github.com/leanprover/lean-kernel-arena/actions/runs/51772789353/job/160054740879),
the kernel checked 812,809 declarations and admitted four axioms after
checking their types. It reported zero failures and zero budget declines.
The [experiment log](docs/experiment-log.md#round-23-on-the-arena) compares
the 1.2.0 run with the estimate from the first 100,000 declarations.

For 1.7.1, the default Release build passed 4,800 tests. The V5 build for
Lean 4.38.0-rc1 passed 6,670 tests. Both runs used .NET SDK 11.0.100 on Linux.

The [earlier results](docs/results.md) on Lean 4.36.0 cover eight libraries, with times and memory on
one thread and on eight, and how they moved from build to build.

## Known gaps

**No limit on how long a declaration may take.** Like Lean's kernel, Diesis runs a declaration
until it is decided, the stack or the memory runs out, or the caller stops it. A file whose check
does not end therefore runs until it is stopped. Until 10 December 2026 the kernel declined any
declaration that took more than 350,000,000 reduction steps or 32,000,000,000 substitution node
visits, and any universe comparison that took more than 1,048,576 steps; those values were taken
from the largest need seen, not from any rule, and are gone. A caller who wants a declaration cut
short can still ask for it with `DIESIS_FUEL` (steps) or `DIESIS_WORK` (node visits): a
declaration that reaches the ceiling is declined, never accepted or rejected. What a step is
changed on 13 December 2026 with the closure machine, so a value chosen before does not carry over. Recursion depth is
bounded by the actual stack of the checking thread, the largest the .NET thread API accepts
(2 GiB), and numerals by Lean's own rule of 128 MB; a declaration that reaches either is declined.
The complete table is in [docs/design.md](docs/design.md#8-limits).

**The unfolding strategy follows Lean's.** Since commit `2f3bc49` (10 December 2026) definitional
equality in the default build applies its rules in the order of Lean 4.36's `is_def_eq_core` and lazy delta reduction,
uses the reducibility hints in the export, and computes numeral arithmetic where Lean's kernel does.
Two guards on numeral reduction, a depth limit on a normalise-both-sides fallback and a `Nat.add`
shortcut, which the earlier strategy needed, are gone. `Int32.instRxcHasSize_eq` in `Init`, which
was accepted only because one of those guards stopped a walk of 2^31 steps, now checks in 1,686
steps. The differences that remain are listed in [docs/design.md](docs/design.md#3-the-checker): the
equality memo keeps negative answers, and the arguments of two applications of the same definition
or theorem are compared before the other rules are tried, which Lean's kernel does later and for
fewer definitions. That comparison can only find two terms equal, by congruence; each declaration
has an allowance of steps for the ones that do not, after which it is checked in Lean's order
alone, and `DIESIS_EARLY_ARGUMENT_STEPS=0` turns the comparison off.
For a structure recursor whose branch ignores all fields, Diesis can also avoid reducing its
major premise (see the Arena results above).
Another difference came on 13 December 2026: where the arguments of two applications of one
constant are compared, an argument that the constant's own type says is a proof is not compared,
because the arguments before it already make the two proofs equal by proof irrelevance.
In a constructed case this accepts an equation that holds in the type theory and that Lean's kernel
does not find ([design.md](docs/design.md) gives it).
`DIESIS_PROOF_ARGUMENTS=0` compares them as before.

**Built-in constants are checked, where Lean's kernel trusts them by name.** Until 11 December
2026 Diesis recognised `Nat.add` and the other accelerated operations, `Nat`, `String`,
`Char.ofNat`, `String.ofList` and the annotation gadgets by name alone. A file that declared `Nat`
as a proposition could then prove it with a numeral (F-016 in
[docs/findings.md](docs/findings.md)). Now each of these names is reserved. Its declaration is
admitted only if it is Lean's, checked as Lean4Lean checks it, and the kernel uses it only after
that. Lean's own kernel does not check these names, so a file that declares one of them some other
way, which cannot import Lean's `Init`, is accepted by Lean and rejected by Diesis. The default
build admits the built-ins used in the Arena's 4.34 and 4.36 libraries. Both 4.37 builds
admit all 24 built-ins in their respective `Init` exports.

**Universe levels.** Level inequality is decided completely, where Lean's comparison is
incomplete. Diesis can therefore accept a universe constraint that Lean's kernel rejects.

**The gate is only as sound as the kernel under it.** The axiom report, the statement
fingerprints and the manifest all assume the kernel's verdict: a kernel that accepts an ill-typed
declaration makes a refusal-free gate run worthless too. A manifest carries a verdict from one run
to another only for the same build of the kernel, and admits only definitions, theorems, opaque
constants and axioms; inductive and quotient declarations are always checked. The axiom report
walks the same edges as Lean 4.36's `CollectAxioms`, computes reachability exactly where Lean's
walk can stop early on a cycle, and so could list more axioms than Lean, never fewer. No such case
has been seen. The gate's code has been tested by its author and read in part during merging; it
has not had an independent review.

**Not done or not measured.**

- Speed. Every library fits the Arena's limit on this machine. Pinned to one processor, `mathlib`
  at `43bb722` took 663 and 609 seconds here, where the kernel of `27e5565` took 4,025 in the
  speed work's run; on eight processors with eight threads it took 144 and 147 seconds. These
  runs were on a loaded machine and at different loads, so the ratio is rough: about six times
  on one processor. The Arena's machine and scoring method differ from this local setup.
- The changes of 12 and 13 December 2026 have been tested by their authors and read during
  merging, and have not had an independent review: checking on several threads; the comparison of
  arguments ahead of Lean's order of rules; a binder entered again keeping its variable;
  consecutive declarations keeping their terms and memos for one another; weak head reduction on
  a closure machine; applications, lambdas and lets checked against the expected type without
  building the instantiated type; arguments that are proofs left out of argument comparisons;
  and the file's lines decoded on a second thread for a check on several. The closure machine and
  the lazy type checks replace the core of reduction and inference; the lazy type checks were
  read in full during merging and the closure machine was not. Leaving proofs uncompared is a
  new way of finding two terms equal: it is sound by proof irrelevance when both terms are well
  typed, which is why it is on only while a declaration's own type and value are checked, and it
  can accept a file that Lean's kernel rejects for failing to find two types equal; no such file
  is known. Reading and
  testing found four faults in these changes, all repaired: a file that must be rejected could
  run without end on several threads; a lookup in a frozen term table could miss a term; and two
  tables were not emptied when a failed inductive declaration is withdrawn. Four of the changes
  can be turned off (`DIESIS_EARLY_ARGUMENT_STEPS=0`, `DIESIS_SCOPEDLOCALS=0`,
  `DIESIS_RUN_TERMS=0`, `DIESIS_PROOF_ARGUMENTS=0`), and a check on one thread reads the file on
  that thread; the closure machine and the lazy type checks cannot. Several measured
  numbers steer how much work is saved and bound nothing that can be checked: 131,072 steps of
  early comparison per declaration, 1,048,576 terms kept by a run of declarations
  (7,340,032 for the opt-in V5 value kernel), the ones
  behind `DIESIS_POLY_CACHE`, `DIESIS_FORK_CHUNK` and `DIESIS_FORK_RUN_TERMS`
  ([docs/design.md](docs/design.md), section 5), the collector's young generation of 32 MB a
  heap, and the eight batches of 4,096 lines between the two reading threads.
- The value kernel is new code under every verdict on a definition or theorem: about 8,900 lines
  written by language models on 14 and 15 December 2026, then corrected. It was reviewed by other models,
  not by a person. Those reviews found a wrong acceptance in it that a file could reach (a
  stated recursor rule naming the wrong variable matched the derived one after a closed Boolean
  comparison; no Arena test or library reaches it), a refusal that could depend on the number of
  threads, and an internal error in the parallel decoder; all three are corrected with tests
  that fail without the correction. The equality rules (`ValueChecker.DefEq.cs`) were read in
  full during merging and the rest was not. What the reviews found and left is listed at the
  end of [docs/performance.md](docs/performance.md): among them, the value kernel runs out of
  stack on a comparison nested deeply enough where the older kernel decides it, the diagnostic
  switches select the older kernel without saying so, and several test classes run their
  value-kernel cases on the older kernel or on easier inputs. The older kernel cannot be
  removed: the value kernel depends on it for inductive types, quotients, built-ins and closed
  Boolean comparisons.
- The reference checker has not re-checked a whole library. With `DIESIS_CROSSCHECK` it re-checks
  every admitted constant after the run; on `init`, `std`, `con-leche` and `reachability` no
  constant differed before the runs were stopped, and none of the runs finished: a single
  constant can take the naive checker hours (`Char.ofNatAux` ran 7,968 seconds), since it has no
  arithmetic on numerals. So the new reduction and inference code has the unit tests, the
  randomized comparison on generated terms, the Arena tests and the libraries' unchanged
  verdicts behind it, and no independent kernel's verdict on a library. The two implementations
  inside Diesis do agree on every library, `mathlib` included, but they share the reader, the
  environment and the admission of inductive types.
- One test, `SubstTests.Warm_two_argument_instantiation_has_no_argument_allocation`, failed about
  once in ten full runs of the suite during the speed work and passed otherwise. The cause is not
  confirmed and it is not repaired.
- The [published Mathlib results](#published-mathlib-results) use the Arena runner.
  Local timings and Cachegrind measurements use a different machine.
- Checking is single-threaded unless `--jobs N` is given, and the whole export is held in memory.
  With `--jobs` only the accepted verdict comes from the threads; anything else is checked again on
  one (docs/design.md, section 11). A run with a manifest or a memory limit uses one thread from the
  start. With hardware-accelerated 256-bit vectors the default bulk reader scans and enters records
  on one thread. Other parallel checks can use spare threads for decoding. One thread enters all
  records in file order.
- Windows and macOS: the code is portable and CI is configured for all three systems, but the
  results above are from Linux only.
- `.olean` files are not read. In the library package only the types of the
  `Diesis.Kernel` namespace are an interface. The other assemblies change without notice.

## Relation to other checkers

- **Lean's kernel** is the reference. Diesis follows its rules, and where the two differ the
  difference is listed in [docs/design.md](docs/design.md) as a difference, not as a correction.
- **`lean4checker`** re-runs Lean's own kernel on compiled files. It guards against tampering
  with those files and is not a second implementation.
- **`nanoda`, `lean4lean`, `con-ron`, `con-leche`** are independent checkers that ship with the Lean
  4.36 toolchain. See the [historical results](docs/results.md#historical-results-on-lean-4360).
- **[Tenet](https://github.com/keithadler/tenet)** is another independent C# kernel
  in the [Lean 4.36 comparison](docs/results.md#historical-results-on-lean-4360). It can also check compiled
  `.olean` files directly. Diesis requires an export. The kernels share no code.

### Other C# projects for Lean

[LeanSharp](https://github.com/aoa141/leansharp) ports Lean's elaborator, kernel and
Lake to .NET 10. Use it to build a project from Lean source in a managed environment.
Use Diesis to independently recheck the exported declarations and audit a theorem's
axioms. LeanSharp's [published timing](https://github.com/aoa141/leansharp/blob/cdded90b5321118af9ba09d2c991414d30cab81a/README.md#quick-start)
covers building the standard library. The Arena snapshot above has no full Mathlib
result for LeanSharp, so we can't report a speed ratio.

| Project | What it does |
| --- | --- |
| [LeanInterpreter](https://github.com/aoa141/leaninterpreter) | Runs Lean's elaborator from compiled Lean libraries using a managed interpreter. |
| [necloX/LeanSharp](https://github.com/necloX/LeanSharp) | A separate parser that exposes Lean export data as C# objects. |
| [Lean Studio](https://github.com/keithadler/leanstudio) | A desktop IDE with Tenet rechecking and an MCP server for proof assistants. |
| [tenet-zfc](https://github.com/keithadler/tenet-zfc) | Translates Lean proofs into ZFC proofs for independent Metamath checkers. |
| [Morphic Symplexis](https://github.com/Morphic-Symplexis/morphic-symplexis) | A systems verification framework spanning Lean, Rocq, C# and F#. |
| [Lean to .NET](https://github.com/keithadler/lean-to-dot-net) | Compiles Lean functions to .NET IL so C# programs can call them. |
| [ANcpLua Lean Proof](https://github.com/ANcpLua/ancplua-lean-proof) | Models C# state machines in Lean and turns counterexamples into regression tests. |

## How this was written

Most of the code, tests and documentation in this repository were written by AI coding assistants
(Anthropic's Claude models throughout, and OpenAI's Codex for part of the August 2026 work),
directed and reviewed by the author. The commit history records part of this in its trailers. The
kernel has not been audited by anyone who has written a proof kernel before. Treat its verdicts
accordingly: the measurements above are the evidence there is.

## Documents

| Document | Contents |
|---|---|
| [docs/positioning.md](docs/positioning.md) | What exists already, what a second .NET kernel is worth, what this project proposes to do next |
| [docs/design.md](docs/design.md) | The code as built: representation, rules and their order, known differences from Lean's kernel, every limit |
| [docs/kernel-spec.md](docs/kernel-spec.md) | The type theory and the export format, independent of implementation language |
| [docs/findings.md](docs/findings.md) | Seven defects and differences found while scaling over Lean 4.33 libraries, July and August 2026 |
| [docs/calibration.md](docs/calibration.md) | How the adversarial unit tests are written and checked |
| [docs/kernel-tracing.md](docs/kernel-tracing.md) | Profile V5 and compare experiments against a frozen control |
| [docs/performance.md](docs/performance.md) | Speed and memory against Lean's kernel as measured in July and December 2026 |
| [docs/library.md](docs/library.md) | The library package for .NET programs: the call, what to check besides the verdict, memory and stack |
| [docs/github-action.md](docs/github-action.md) | The GitHub Action: a complete workflow, its options, what a pass means, times |
| [docs/lean-versions.md](docs/lean-versions.md) | The supported Lean versions, how they differ and how a release is made |
| [docs/results.md](docs/results.md) | Results on Lean 4.36.0 libraries in December 2026 |
| [docs/changes.md](docs/changes.md) | What changed in each release |
| [docs/dotnet-gate.md](docs/dotnet-gate.md) | Checking a .NET method's Lean certificate with the gate: what is shown, what is trusted |
| [examples/dotnet-gate](examples/dotnet-gate) | The re-runnable demonstration behind it |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Build rules and conventions |

## Licence

Apache-2.0. See [LICENSE](LICENSE). Whoever passes on Diesis or parts of it keeps the text of
[NOTICE](NOTICE) with it, as section 4 of the licence asks.
