# Commands

What `diesis` can do with a Lean project or an export, one section for each command. To prove C# methods, see
[the start page](../README.md#prove-a-c-method).

| Question | Command |
|---|---|
| Does everything in this project hold? | [`diesis`](#check-the-project-you-are-in) |
| Can my AI agent ask for a second check? | [`diesis mcp`](#give-it-to-an-ai-agent) |
| Does this theorem state what I expect, on the axioms I allow? | [`--check-export`](#gate-options) |
| Do my theorems still mean the same after a change? | [`--compare`](#compare-two-versions-of-a-library) |
| What has to be checked again after an edit? | [`--changed`](#check-again-after-an-edit) |
| Which unfinished proof should I finish first? | [`--why`](#find-out-which-proof-to-finish-first) |
| Which proofs need a definition to unfold? | [`--seal`](#which-proofs-need-a-definition-to-unfold) |

All of them end with the same [exit codes](#exit-codes).

## Check the project you are in

`diesis` without a file name checks the Lean project of the current folder. Build it first. There is nothing to export.

```sh
diesis                      # all theorems of the project
diesis MyProject.Sorting    # one module and those below it, or a .lean file
diesis --json -             # the same facts for a program
```

One line says PASS. Otherwise the finding comes first, with file and line, and the next step last. A `sorry` two lemmas down, an axiom,
a source file edited after the build, a theorem Lean had left out because of an error: each is named, and none of them passes. A theorem that means something else
than at the last PASS is named, and so is one that says nothing because its hypotheses contradict each other. The exit status
is 0 for PASS, 1 for a proof the kernel rejects, 2 for no verdict and 3 for a project that is not proved or not built.
[Section 16 of the design](design.md#16-a-project-folder-without-an-export) lists what is compared and what is not.

## Give it to an AI agent

`diesis mcp` is a small server through which an agent such as Claude Code can ask for a second check of its proofs:

```sh
claude mcp add diesis -- diesis mcp /path/to/MyProject
```

It has three tools. `check` checks the project, as above. `try` checks one file beside the project. What the project takes from its packages and
from Lean is checked once and kept while the server runs. `check` asks one kernel, and the second one too if the call says `second=10s`.
`about` says what a theorem states, which axioms it rests on and, if it is not proved, which open proofs below it are missing.
It reads compiled modules in that folder, starts no program and uses no network.

Once, when a proof is done, is enough: while the agent works, `lake build` answers sooner. We have not found that agents
solve more with it. In a small trial of ours they solved the same tasks with and without it, and took longer with it.

## Gate options

Options after the file name ask, for named declarations, what a caller needs beyond "every
declaration is well typed". A plain `--check-export <file>` takes none and is unchanged.

Each command reads an export that `gzip` compressed as it reads the plain one. In reports and manifests the SHA-256 of the export is
then that of the compressed file. `--changed` checks such a file as a whole each time, because only a plain one can have a record.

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
argument and its assumptions are in [docs/design.md](design.md#9-the-gate-axiom-report-fingerprints-and-manifests).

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
run from a `policy-refused` target (exit 3). An export without a declaration is accepted with the reason
`no-declarations`. To admit a certificate, require exit 0,
`verdict: accepted`, `policyJudged: true`, the expected passing target, and the expected
export and build digests. See [the report contract](design.md#94-exit-status).

## Compare two versions of a library

A proof can pass every check and still prove less than it did yesterday. If someone, or an AI
agent, weakens a definition, every theorem about it reads as before and means something else.
`--compare` checks the new export in full and then tells you which theorems of the old one still
mean the same, rest on no new axiom, and, for the others, which definition is to blame.

```
diesis --compare before.ndjson after.ndjson
```

For the two versions of a small sorting library in
[tests/fixtures/compare](../tests/fixtures/compare) it prints (exit 3):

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
more change than there is, is in [docs/design.md](design.md#12-comparing-two-exports).

## Check again after an edit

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
Why this cannot let a wrong proof through is in [docs/design.md](design.md#14-checking-only-what-changed).

## Find out which proof to finish first

Lean and the gate can tell you that a theorem rests on `sorryAx`. They do not say how it gets there, or
which unfinished proof to work on. `--why` checks the export in full and then answers both, for `sorryAx`
or any other axiom.

```
diesis --why sorryAx compiler.ndjson --target simplify_correct
```

For the small unfinished compiler in [tests/fixtures/why](../tests/fixtures/why) it prints (exit 0):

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
[docs/design.md](design.md#13-why-a-theorem-rests-on-an-axiom).

## Which proofs need a definition to unfold?

Before changing a definition, try hiding its body from the kernel. A theorem may
mention `sort` in its statement without caring how it works. A proof of
`sort [a] = [a]` by reflexivity needs the implementation of both `sort` and `insert`.

```sh
diesis --seal sort before.ndjson --seal insert --json seals.json
```

On the [sorting example](../tests/fixtures/compare/before.lean), the trial for `sort`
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
See [how the trials work](design.md#15-which-proofs-need-a-definition-to-unfold).

## Exit codes

When the check runs to its end, the last line of
output is `VERDICT accepted`, `rejected` or `declined` (or, for the commands above, `refused`), and the
exit code follows the Lean Kernel Arena's convention. Every other outcome has a status from the
`sysexits` range, so it cannot be read as a verdict, and prints no `VERDICT` line:

| Exit code | Meaning |
|---|---|
| 0 | Accepted: every declaration was checked. A file without a declaration is accepted too, because nothing in it is wrong. Then the last line says `VERDICT   accepted: the file has no declaration, so nothing was checked`. |
| 1 | Rejected: the kernel found a declaration ill-typed, or the file is not a well-formed export (bad JSON, a record cut short). |
| 2 | Declined: no verdict. The two kernels of Diesis contradict each other ([the second kernel](second.md)), or a declaration ran into a limit the caller set or the stack, or the file is not in a format this checker reads (unknown format version, no header), or it is from Lean 4.34.1 or older and Lean could [run compiled code](lean-versions.md#lean-4331-to-4350) for it, or it has more distinct terms than the term table holds (2^30 − 1). |
| 3 | Refused: only with gate options, `--compare`, `--why` or `--seal`. The kernel accepted every declaration. A target broke the policy or is missing, a theorem lost its meaning, the manifest or old export cannot be used, or an opacity trial failed or could not finish. |
| 64 | The command line was not understood. |
| 66 | The input file could not be opened or read. |
| 70 | Internal error: the checker itself failed. The declaration being checked and the exception are printed. A defect to report, never a verdict. |
| 75 | The run stopped at a memory ceiling or the machine ran out of memory. No verdict. (Until 10 December 2026 this was 70.) |

Use `--memory-limit BYTES` after the export path to request a positive process memory
ceiling. If `DIESIS_MEMORY_LIMIT_BYTES` is also set, the tighter limit applies. Checking
then uses one worker. Sampling can overshoot the requested value. Use an external
memory and time limit where strict containment is required.
