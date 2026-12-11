# Diesis

Diesis is an independent implementation of the Lean 4 kernel in C# on .NET 11. It reads an
environment exported by [`lean4export`](https://github.com/leanprover/lean4export) and checks
every declaration in it: it infers and compares types, derives the recursors of every inductive
type itself, and reports whether it accepts the file, rejects it, or could not decide.

It is one of many external checkers for Lean, and neither the first on .NET nor the most complete.
[docs/positioning.md](docs/positioning.md) says where it stands and what it is for. This page says
what it does, what was measured, and what is known to be missing.

## What it checks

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

Declarations marked `unsafe` or `partial` make the file ill-formed. The rules, the order in which
they are applied and the places where they differ from Lean's own kernel are described in
[docs/design.md](docs/design.md).

## Build and run

Requires the .NET 11 SDK (pinned in `global.json`). No other dependencies.

```
dotnet build src/Diesis.Cli -c Release
dotnet test tests/Diesis.Tests -c Release
dotnet src/Diesis.Cli/bin/Release/net11.0/diesis.dll --check-export <file.ndjson>
```

The input must be `lean4export` format 3.1.0. When the check runs to its end, the last line of
output is `VERDICT accepted`, `rejected` or `declined`, and the exit code follows the Lean Kernel
Arena's convention. Every other outcome has a status from the `sysexits` range, so it cannot be
read as a verdict, and prints no `VERDICT` line:

| Exit code | Meaning |
|---|---|
| 0 | Accepted: every declaration was checked. |
| 1 | Rejected: the kernel found a declaration ill-typed, or the file is not a well-formed export (bad JSON, a record cut short). |
| 2 | Declined: no verdict. A declaration ran into a limit the caller set or the stack (see below), or the file is not in a format this checker reads (unknown format version, no header), or it has more distinct terms than the term table holds (2^30 − 1). |
| 64 | The command line was not understood. |
| 66 | The input file could not be opened or read. |
| 70 | Internal error: the checker itself failed. The declaration being checked and the exception are printed. A defect to report, never a verdict. |
| 75 | The run stopped on memory: the ceiling set with `DIESIS_MEMORY_LIMIT_BYTES`, or the machine's. No verdict. (Until 10 December 2026 this was 70.) |

## Measured results

All measurements below were made on 10 December 2026 on Linux x86-64 with .NET SDK 11.0.100, on
a shared and heavily loaded machine, so the times are upper bounds and not benchmarks. Inputs were
exports of Lean 4.36.0 libraries made with `lean4export` 3.1.0. The kernel measured is commit
`f4e8214` unless a paragraph says otherwise.

**Unit tests.** `dotnet test tests/Diesis.Tests -c Release`: 538 passed, 0 failed.

**Lean Kernel Arena tests.** The [Arena](https://arena.lean-lang.org/) publishes 278 tests and
each checker's result on them. 268 were run here with a time limit of 180 seconds each: the
downloadable test archive plus the corner cases built from the Arena's repository. The other
columns are the Arena's own published results of 10 December 2026 for the same 268 tests. The
Diesis row is the kernel without default step limits (evening of 10 December 2026); "Error" for
it, as for Lean's kernel, is the time limit.

| Checker | Correct | Wrong | Declined | Error | Tests where either answer is right |
|---|---|---|---|---|---|
| **Diesis** | 238 | 0 | 0 | 2 | 28 |
| Lean's kernel (`official`) | 238 | 0 | 0 | 2 | 28 |
| `tenet` | 238 | 0 | 0 | 0 | 30 |
| `nanoda` | 234 | 0 | 4 | 2 | 28 |
| `lean4lean` | 233 | 5 | 0 | 0 | 30 |
| `con-ron` | 230 | 0 | 8 | 0 | 30 |
| `con-leche` | 230 | 0 | 8 | 0 | 30 |

"Wrong" means accepting a file that must be rejected or rejecting one that must be accepted.
Diesis does neither on these tests. On 2 it gives no answer within the time limit:

- two corner cases where either answer is right, `corner-cases/eta-struct-major-no-whnf` and
  `corner-cases/eta-struct-major-and-no-whnf`. Diesis reduces a recursor's major premise to weak
  head normal form before trying structure eta on it, as Lean 4.36's kernel does, and that
  reduction does not end on these files. Lean's kernel times out on both on the Arena. Run for
  ten minutes each, Diesis kept one core busy at a steady 51 MB resident memory, so it runs until
  it is stopped and its memory does not grow. Until the step limit was removed both were
  declined.

Against commit `b34260c` on the same day, six tests went from no verdict to the right answer
(`perf/magma-list-deep-n21`, `perf/unfold-before-literal-fallback`, `perf/ite-taken-branch-bad`,
`perf/proj-applied-struct-arg-bad`, `perf/proj-applied-struct-bad`,
`perf/unfold-before-literal-bad`) and no other result changed. Some tests got slower because
Diesis now evaluates what Lean's kernel evaluates: `perf/unfold-before-literal`,
`perf/proj-applied-struct` and `perf/ite-taken-branch` took 64 to 70 seconds here, against 24 to
32 seconds for Lean's kernel on the Arena and under 5 seconds for Diesis at `b34260c`.

At `c2dd0e0`, which adds Lean's unfolding, `whnf_core` and unchecked-inference behaviour (see
[docs/performance.md](docs/performance.md)), `perf/magma-list-deep-n36` went from stopped by the
step budget to accepted in 66 seconds (Lean's kernel takes 68 on the Arena) and no other result
changed. Those three tests took 38 to 50 seconds, and the 269 runs together 910 seconds instead
of 1,122.

The 10 tests not run are the large libraries and the two largest performance tests: `init`,
`std`, `mathlib`, `cslib`, `cedar`, `con-leche`, `navier-stokes-euler`, `reachability`,
`perf/magma-string-n4` and `perf/magma-string-pair-n9`. This table is a local run, not an entry on
the Arena. Diesis has not been submitted there.

**`Init`, Lean 4.36.0** (58,547 export records). Accepted: 57,938 definitions, theorems, opaque
and quotient constants checked, 4 axioms, 0 failures, 0 undecided. 605 inductive families checked.
Of their recursors, 604 are identical to the exported ones and 3 differ in one binder annotation
and are definitionally equal; the export, not the kernel, is the cause
([docs/design.md](docs/design.md#5-the-driver)). On 11 December 2026, on the loaded machine: 149
seconds wall clock, 147 seconds of CPU time and 438 MiB peak resident memory, 75,400,296 reduction
steps. At `c2dd0e0`, run side by side with `185c0ca` (the commit before the changes in
[docs/performance.md](docs/performance.md)'s December section) on the same loaded machine: 106
seconds wall clock and 109 seconds of CPU, against 151 and 153 for `185c0ca`, 435 and 436 MiB peak
resident memory, 74,953,316 reduction steps against 233,157,063, with the same verdicts. At `b34260c` the same run took 261 seconds, 284 seconds of CPU and 960 MiB; the kernel's
deterministic work counters went from 285,238,247 to 233,157,063 reduction steps and from
663,692,074 to 501,548,323 substitution node visits. Without the default step limits (evening of
10 December 2026) the result and both counters are unchanged; run side by side with the kernel
before the change, both took 3 minutes 7 seconds and 189 seconds of CPU on the loaded machine
(458 and 488 MiB peak resident memory).

**Mathlib, Lean 4.36.0** (721,845 declarations, Mathlib revision `fc4f59e5`, the Arena's).
Accepted, in one complete run at `2e000c7` on 11 December 2026: 714,712 definitions, theorems and
opaque constants checked, 4 axioms, 0 failures, 0 undecided. 7,162 inductive declarations checked;
of their 7,283 recursors, 7,246 are identical to the exported ones and 37 differ in one binder
annotation and are definitionally equal. 1 hour 47 minutes wall clock on the loaded machine (6,050
seconds of checking after loading), 6,277 seconds of CPU and 7.7 GiB peak resident memory. That is
too slow for the Arena, which allows 4,120 seconds; Lean's kernel takes 3,029 seconds there. The
slowest declaration, `AlgebraicGeometry.Proj.awayι_comp_map`, took 101 seconds. Earlier runs the
same week were rejected: until `2e000c7` the checks on inductive types refused valid declarations
whose indices are hidden behind a definition (43 root failures at `b34260c`; see
[docs/findings.md](docs/findings.md)).

Earlier results on Lean 4.33 (July and August 2026) are in
[docs/performance.md](docs/performance.md) and [docs/findings.md](docs/findings.md). They describe
an earlier kernel and are kept as history.

## Known gaps

**No limit on how long a declaration may take.** Like Lean's kernel, Diesis runs a declaration
until it is decided, the stack or the memory runs out, or the caller stops it. A file whose check
does not end therefore runs until it is stopped. Until 10 December 2026 the kernel declined any
declaration that took more than 350,000,000 reduction steps or 32,000,000,000 substitution node
visits, and any universe comparison that took more than 1,048,576 steps; those values were taken
from the largest need seen, not from any rule, and are gone. A caller who wants a declaration cut
short can still ask for it with `DIESIS_FUEL` (steps) or `DIESIS_WORK` (node visits): a
declaration that reaches the ceiling is declined, never accepted or rejected. Recursion depth is
bounded by the actual stack of the checking thread, the largest the .NET thread API accepts
(2 GiB), and numerals by Lean's own rule of 128 MB; a declaration that reaches either is declined.
The complete table is in [docs/design.md](docs/design.md#8-limits).

**The unfolding strategy follows Lean's.** Since commit `2f3bc49` (10 December 2026) definitional
equality applies its rules in the order of Lean 4.36's `is_def_eq_core` and lazy delta reduction,
uses the reducibility hints in the export, and computes numeral arithmetic where Lean's kernel does.
Two guards on numeral reduction, a depth limit on a normalise-both-sides fallback and a `Nat.add`
shortcut, which the earlier strategy needed, are gone. `Int32.instRxcHasSize_eq` in `Init`, which
was accepted only because one of those guards stopped a walk of 2^31 steps, now checks in 1,686
steps. The difference that remains is listed in [docs/design.md](docs/design.md#3-the-checker): the
equality memo keeps negative answers.

**Built-in constants are recognised by name.** `Nat.add` and the other accelerated operations,
`Nat`, `String`, `Char.ofNat` and `String.ofList` are identified by name, and nothing checks that
the file defines them as Lean's core library does. Lean's own kernel has the same property. Some
other checkers validate these definitions first, and Diesis should.

**Universe levels.** Level inequality is decided completely, where Lean's comparison is
incomplete. Diesis can therefore accept a universe constraint that Lean's kernel rejects.

**Not done or not measured.**

- Mathlib is accepted but takes longer than the Arena allows (see above). The Arena's other
  large tests (`std`, `cslib`, `cedar`, `con-leche`, `navier-stokes-euler`, `reachability`) have
  not been run with this kernel.
- The reference checker `Diesis.Ref` has not been run over a full library since the December
  2026 changes.
- Speed has not been measured on a quiet machine since July 2026. It was about four times slower
  than Lean's kernel on `Init` then, and Tenet reports all of Mathlib in about six minutes.
- Checking is single-threaded and the whole export is held in memory.
- Windows and macOS: the code is portable and CI is configured for all three systems, but the
  results above are from Linux only.
- `.olean` files are not read. There is no NuGet package and no library API promise.

## Relation to other checkers

- **Lean's kernel** is the reference. Diesis follows its rules, and where the two differ the
  difference is listed in [docs/design.md](docs/design.md) as a difference, not as a correction.
- **`lean4checker`** re-runs Lean's own kernel on compiled files. It guards against tampering
  with those files and is not a second implementation.
- **`nanoda`, `lean4lean`, `con-ron`, `con-leche`** are independent checkers shipped with the Lean
  toolchain. All of them check Mathlib within the Arena's time limit, which Diesis does not. On
  the 268 small tests run here their published results are in the table above.
- **Tenet** is an independent Lean kernel on .NET, also in C#. It checks Mathlib, reads `.olean`
  files, and gives a right answer on every Arena test compared above. Diesis shares no code
  with it. Anyone who needs a .NET checker for Lean today should use Tenet.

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
| [docs/performance.md](docs/performance.md) | Speed and memory against Lean's kernel as measured in July and December 2026 |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Build rules and conventions |

## Licence

Apache-2.0. See [LICENSE](LICENSE).
