# What Diesis checks, and known gaps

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
  and the driver requires each exported recursor to be the derived one, binder names and annotations
  aside. Reduction always uses the derived recursors.
- **Quotients.** `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` are admitted only at their
  canonical types, and only once `Eq` has its canonical definition.
- **Axioms** are admitted after their type is checked, and counted.
- **Built-ins.** `Nat`, `Bool`, the accelerated `Nat` operations, `Char.ofNat`, `String.ofList` and
  the four annotation gadgets (`optParam` and its relatives) are admitted only as the declarations
  Lean's core library gives them. The kernel computes with them, and gives a literal a type, only
  after that.

Declarations marked `unsafe` or `partial` make the file ill-formed. The rules, the order in which
they are applied and the places where they differ from Lean's own kernel are described in
[docs/design.md](design.md).

Since 15 December 2026 there are two implementations of typing, equality and reduction in the
kernel. Definitions, theorems, opaque constants and axioms are checked by the newer one, which
works on interned values and closures (`ValueChecker`, the default). Inductive types, quotients
and the built-ins are admitted by the older one, which works on terms (`TypeChecker`); the
newer one also hands it some comparisons of a closed term with `Bool.true` or `Bool.false`.
`DIESIS_VALUE_CHECKER=0` checks everything with the older one. Both follow the same rules in
the same order, and the tests run on both.

## What it tells you, and what it does not

It tells you:

- whether every definition, theorem and inductive type in the export is well typed, by rules written
  down in [docs/design.md](design.md). A run that cannot decide says so and never counts as a pass
- which axioms a theorem rests on
- whether a theorem still [states what you read](commands.md#gate-options), by a fingerprint of the statement and of
  every definition under it

It does not tell you:

- whether the statement says what you meant. A person has to read it
- whether what Lean compiled is what the source says. In a project folder Diesis compares the files with Lake's record of the
  build, which finds a build that is out of date and not one that somebody forged. An export has no such record
- anything about `unsafe` or `partial` code, which no proof can use

Most of the code was [written by AI assistants](../README.md#how-this-was-written), and nobody who had written a proof
kernel before has audited it. The [known gaps](#known-gaps) are listed. Use it beside Lean's kernel, not in its place.

One of its shortcuts is [proved safe in Lean](../proofs/reuse/README.md), in a model of Lean's rules. That covers the
rule, not the code, and Diesis as a whole is not proved correct.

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
The complete table is in [docs/design.md](design.md#8-limits).

**The unfolding strategy follows Lean's.** Since commit `2f3bc49` (10 December 2026) definitional
equality in the default build applies its rules in the order of Lean 4.36's `is_def_eq_core` and lazy delta reduction,
uses the reducibility hints in the export, and computes numeral arithmetic where Lean's kernel does.
Two guards on numeral reduction, a depth limit on a normalise-both-sides fallback and a `Nat.add`
shortcut, which the earlier strategy needed, are gone. `Int32.instRxcHasSize_eq` in `Init`, which
was accepted only because one of those guards stopped a walk of 2^31 steps, now checks in 1,686
steps. The differences that remain are listed in [docs/design.md](design.md#3-the-checker): the
equality memo keeps negative answers, and the arguments of two applications of the same definition
or theorem are compared before the other rules are tried, which Lean's kernel does later and for
fewer definitions. That comparison can only find two terms equal, by congruence; each declaration
has an allowance of steps for the ones that do not, after which it is checked in Lean's order
alone, and `DIESIS_EARLY_ARGUMENT_STEPS=0` turns the comparison off.
For a structure recursor whose branch ignores all fields, Diesis can also avoid reducing its
major premise.
Another difference came on 13 December 2026: where the arguments of two applications of one
constant are compared, an argument that the constant's own type says is a proof is not compared,
because the arguments before it already make the two proofs equal by proof irrelevance.
In a constructed case this accepts an equation that holds in the type theory and that Lean's kernel
does not find ([design.md](design.md) gives it).
`DIESIS_PROOF_ARGUMENTS=0` compares them as before.

**Built-in constants are checked, where Lean's kernel trusts them by name.** Until 11 December
2026 Diesis recognised `Nat.add` and the other accelerated operations, `Nat`, `String`,
`Char.ofNat`, `String.ofList` and the annotation gadgets by name alone. A file that declared `Nat`
as a proposition could then prove it with a numeral (F-016 in
[docs/findings.md](findings.md)). Now each of these names is reserved. Its declaration is
admitted only if it is Lean's, checked as Lean4Lean checks it, and the kernel uses it only after
that. Lean's own kernel does not check these names, so a file that declares one of them some other
way, which cannot import Lean's `Init`, is accepted by Lean and rejected by Diesis. The default
build admits all 24 in the `Init` exports of Lean 4.33.1, 4.34.0, 4.34.1 and 4.36.0. Both 4.37 builds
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
  (7,340,032 with the value kernel), the ones
  behind `DIESIS_POLY_CACHE`, `DIESIS_FORK_CHUNK` and `DIESIS_FORK_RUN_TERMS`
  ([docs/design.md](design.md), section 5), the collector's young generation of 32 MB a
  heap, and the eight batches of 4,096 lines between the two reading threads.
- The value kernel is new code under every verdict on a definition or theorem: about 8,900 lines
  written by language models on 14 and 15 December 2026, then corrected. It was reviewed by other models,
  not by a person. Those reviews found a wrong acceptance in it that a file could reach (a
  stated recursor rule naming the wrong variable matched the derived one after a closed Boolean
  comparison; no Arena test or library reaches it), a refusal that could depend on the number of
  threads, and an internal error in the parallel decoder; all three are corrected with tests
  that fail without the correction. The equality rules (`ValueChecker.DefEq.cs`) were read in
  full during merging and the rest was not. What the reviews found and left is listed at the
  end of [docs/performance.md](performance.md): among them, the value kernel runs out of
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
- The [published Mathlib results](arena.md#published-mathlib-results) use the Arena runner.
  Local timings and Cachegrind measurements use a different machine.
- Checking is single-threaded unless `--jobs N` is given, and the whole export is held in memory.
  With `--jobs` only the accepted verdict comes from the threads; anything else is checked again on
  one (docs/design.md, section 11). A run with a manifest or a memory limit uses one thread from the
  start. With hardware-accelerated 256-bit vectors the default bulk reader scans and enters records
  on one thread. Other parallel checks can use spare threads for decoding. One thread enters all
  records in file order.
- Windows and macOS: the code is portable and CI is configured for all three systems, but the
  [Arena results](arena.md) are from Linux only.
- `.olean` files are read for a project folder only, and only those of the supported Lean versions. In the library package only the types of the
  `Diesis.Kernel` namespace are an interface. The other assemblies change without notice.
