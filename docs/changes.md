# Changes

The newest come first. Lines about speed are explained in [performance](performance.md).

## Changes in 1.7.4

**This version repairs wrong verdicts. Please update.** Version 1.7.3 accepts some files made by hand that
Lean's own checker refuses. We know of no false statement that can be proved with one. Lean does not
write such files.

A string literal is checked by Lean 4.38's rule, in builds for that version. There it stands for its
UTF-8 bytes and no longer for its characters. The two are the same in Lean's library. In a file that
declares another `Char.ofNat` or `String.ofList` they can differ, and such a file could be accepted
although Lean refuses it. The fingerprint of a declaration with a string literal is another than
before in builds for 4.38. A byte array literal is now another term than its bytes written out, so a
recursor that has one in place of the other is refused. An inductive type is refused if a byte array
literal in one of its constructors stands for a term in which the type is nested.

A type is refused, as Lean does, if it is nested in a type with a constructor that does not begin with
its type's name. A private constructor is one. Lean refuses such a type because of the way it names its
own copies; nothing false could be proved with it.

A constructor with the name of a nested recursor of its own family (`Tree.rec_1`) is refused. It ended the
program with an internal error before.

## Changes in 1.7.3

**This version repairs wrong verdicts. Please update.** Every earlier version accepts some files that
Lean's own checker refuses. They state something that the checker derives itself and state it wrongly
or in other words. The checker used what it had derived and never what the file said, so no false
statement could be proved with them, and the verdict on Mathlib is the same as before. Lean does not
write such files. The checker now refuses:

- a constructor stated with a wrong number of fields, and from Lean 4.38 a type stated as recursive
  that is not, or the other way round;
- a recursor or one of its rules that is equal to the derived one after computing but written
  differently, or whose universe parameters have other names;
- a quotient constant written differently from Lean's, a quotient in a file without the right `Eq`,
  and another declaration under the name of a quotient constant;
- a type or constructor that uses a name below `_nested`, which Lean reserves;
- an inductive type, recursor, quotient constant or `Eq` whose universes are equal but written
  otherwise, such as `max u u` for `u`;
- a text that Lean's own reader refuses: a key twice in one object, a member left out (such as
  `levelParams` or `isUnsafe`), a blank line, a number literal with a sign or a space, a bound variable
  numbered 1048575 or higher, and from Lean 4.38 table numbers that are not consecutive.

Some files were refused although Lean accepts them, and are now accepted: names with a number of 2^63
or more, definitions with a height of 2^31 or more, and for Lean 4.35 to 4.37 numbers with an
exponent, such as `1e0`, and number literals with underscores.

Small files that share one part many times could take minutes and gigabytes. Such a file writes a
chain of `let` expressions or universes in which every step names the one before it twice, or compares
universes with many `imax`. Each shared part is now worked through once. A full check of Mathlib takes
about 0.3% more instructions for this and the other repairs.

A record of an inductive group without types was refused. It declares nothing, and like Lean the checker
now passes over it.

A projection from a value of a type with an index was refused although Lean accepts it up to 4.37, and is
now accepted for those versions. Lean 4.38 refuses it, and so does the checker.

A file with an annotation (`mdata`) inside an inductive type or a quotient constant is now left
undecided, with exit code 2. Lean looks at annotations there and this checker does not keep them. Only
`leanexport --export-mdata` writes annotations.

The size of a numeral is counted as Lean counts it, in whole words of eight bytes. Lean refuses to
compute a power whose base times the exponent takes more than 128 MB, so `2 ^ (2 ^ 24 + 1)` is now left
undecided. It was computed before.

A declaration that writes a universe like `max u u` has another fingerprint than before.

[Findings](findings.md), F-018, has the details.

## Changes in 1.7.2

This version repairs two faults. Neither makes a verdict wrong.

- A small invalid file could keep the checker busy for minutes and take gigabytes. A file states the
  type and the rules of a recursor, and they are compared with those that the checker derives. If one
  of them named a variable without a binder, the comparison did work for every number up to that of the
  variable. Such a recursor is now refused at once.
- `Whnf`, `Infer` and `IsDefEq` of a fork look at the environment as of the declaration that the fork
  checked last. If a program switched the value checker off, checked an earlier declaration and
  switched it on again, a question could be answered from a constant that comes after that
  declaration. This concerns only programs that use the kernel's own classes and do this. The command line and
  the library package do not.

The speed is unchanged.

## Changes in 1.7.1

**This version repairs wrong verdicts. Please update.** Every earlier version accepts some invalid
files, among them proofs of `False`. The Lean Kernel Arena added tests for this on 24 December 2026.
The files are made by hand. Lean does not produce such declarations from ordinary source, and the
verdict on Mathlib is the same as before.

- A constant may have the anonymous name. The checker used this name for every built-in constant
  that a file does not declare, such as `Bool.true`, `Nat.ble`, `Quot.lift` or `optParam`, and so took
  a constant with the anonymous name for the built-in. It accepted three invalid files of the Arena
  and refused a valid one.
- A file that gives the anonymous name to the universe of a recursor's motive ended with an internal
  error instead of a verdict.
- A recursor stated with the same universe parameter twice was accepted. We know of no proof of
  `False` from this.

1.7.0 could also run almost without end on a small valid file for Lean 4.38, where functions that call
several functions of the same kind are nested about twenty deep. That is repaired too. Earlier
versions and the builds for other Lean versions do not have this fault.

The speed on Mathlib is unchanged.

## Changes in 1.7.0

The native build takes 16.1% fewer instructions on full Mathlib than 1.6.0 in a local measurement
with eight workers, 105.44 in place of 125.70 billion, and 11% less time. The workers of a large
file keep what they have found for longer, related declarations are checked closer together, and most
steps of the checker became shorter. Some comparisons that never seemed to end are now short: 444
small Arena inputs together take 65% fewer instructions.

This costs memory on large files. Mathlib needs 9.0 GB in place of 6.4, and 9.5 in place of 6.8
with the NuGet tools. Those take 6% less time on Mathlib than before, 10% less on `Init` and about
the same on the first 100,000 declarations of Mathlib.
See the [release measurements](performance.md#diesis-170).

`diesis --why AXIOM EXPORT` says how theorems come to rest on an axiom, and
which unfinished proof frees the most of them. See
[Find out which proof to finish first](../README.md#find-out-which-proof-to-finish-first).

`diesis --seal NAME EXPORT` finds the proofs that fail when a definition can no longer
unfold. See [Which proofs need a definition to unfold?](../README.md#which-proofs-need-a-definition-to-unfold).

`diesis --changed EXPORT` checks an export again after an edit and leaves out what is still the same.
On Mathlib, a changed proof near the end took 3.8 s instead of 41 s. A change that a
large part of the library rests on gains nothing. See
[Check again after an edit](../README.md#check-again-after-an-edit).

`--jobs N` now also speeds up a check with `--target`, `--all-theorems`, `--allow-axioms`,
`--expect-kind`, `--expect-statement` or `--json`. All theorems of `Init` took 8 s with four threads in
place of 25 s, and the report is the same. Before, such a check ran on one thread. With a manifest or a
memory limit it still does.

A comparison that failed in one declaration can no longer be the reason to refuse a later one. The
checker keeps results from one declaration to the next, and a term that stayed stuck after such a
failure was kept too. We know of no export where this happened, and it could not make the checker
accept anything. A refusal after an earlier failure is now checked again from the start, so some
invalid files take longer to be refused.

The build for Lean 4.36 also checks exports of Lean 4.35.0, and it now treats a proof given to a
recursor as Lean 4.36 does. See [Lean versions](lean-versions.md).

A GitHub Action checks the proofs of a Lean project on every push and pull request. It marks an
unfinished proof or a new axiom at its line. See [the action](github-action.md).

The package `Diesis.Kernel` offers the checker to .NET programs. See [the library](library.md).

## Changes in 1.6.0

The native build takes 15.1% fewer instructions on full Mathlib than 1.5.0 in
a local measurement with eight workers, 126.40 in place of 148.84 billion.
Workers now go through a large file by the tree of names, so that each one
meets related declarations together and repeats less. Checking an
application, reading compiled argument types and handling universe levels
take fewer steps. The compiler of the native build also uses counts from a
training run.

The NuGet tools run on the .NET runtime. With its workers on one processor
socket, 1.6.0 took 7% less time than 1.5.0 there on Mathlib, 2% less on its first
100,000 declarations and 9% more on `Init`. Files of the size of the last two need
8 to 12% more memory. On our server with two sockets, runs spread over both took
8 to 22% longer. The notes of 1.6.0 gave only those figures.
See the [release measurements](performance.md#diesis-160).

## Changes in 1.5.0

Full Mathlib takes 12.6% fewer instructions than with 1.4.0 in a local
measurement of the native build with eight workers. Decisions by
`Decidable.decide` are now reduced with values, the end of a chain of
projections is remembered, and the reader works out once which variables a
term uses. The 480 small Arena inputs together take 56.5% fewer. Version
1.5.1 has the same checker and brings the Arena results above to the NuGet
pages.

Fewer instructions are not always less time. With `--arena-export` the first
thread does more of the early work alone, and that mode took longer than 1.4.0
on our shared machine. `--check-export` shares that work as before. One
stress test with deeply nested decisions, `magma-list-pair-n21`, now needs
about 2 GB of memory in place of 0.35 GB.
See the [release measurements](performance.md#diesis-150).

## Changes in 1.4.0

`diesis --compare OLD NEW` checks a new export and tells you which theorems of
the old one still mean the same, and which definition is to blame for the
others. See [Compare two versions of a library](../README.md#compare-two-versions-of-a-library).

The eight workers of a check no longer repeat so much of each other's work.
They share finished checks and compiled code, and each takes a longer run of
neighbouring declarations. Files with more than 100 million terms are read on
the fast path to the end. In a local measurement of the native build, full
Mathlib took 12.8% fewer instructions than with 1.3.2 and 8.9% less memory.
See the [release measurements](performance.md#diesis-140).

An impredicative proposition may now be nested in a structure, as in the
Arena's `renovation/105_NPImpTree`. Lean 4.38.0-rc1 still refuses this. Lean
has since [changed the rule](https://github.com/leanprover/lean4/pull/17366),
and Diesis follows the new one.

A constructor that uses a nested field through its container, for example by
projecting out of `b : Box T` while it defines `T`, is now rejected as in Lean.
Earlier versions accepted some such declarations.

## Changes in 1.3.2

The reader now names every term by its first copy in the file, so the checker
no longer has to find copies while it works. A declaration that repeats an
earlier one under another name is answered by the check of the same terms.
Fields read from a record are remembered, and the hottest paths of the checker
do less bookkeeping. On the first 100,000 declarations of Mathlib this uses
8.58% fewer instructions than 1.3.1 in a local measurement.

1.3.2 also finishes a valid file that made 1.3.1 run out of memory, on sums
such as `x + 2^64`. Its Arena entry runs a native build, compiled ahead of
time from the same source. The NuGet tools run on the .NET runtime.
See the [release measurements](performance.md#diesis-132).
