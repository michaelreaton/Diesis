# Where Diesis stands among Lean kernels

Written 10 December 2026, revised 11 December 2026. Every statement about another project was read from that project's
public repository or from the Lean Kernel Arena on that date, and may be out of date later.

## What already exists

Diesis was started in July 2026 on the premise that there were four independent Lean kernels and
none on .NET. That premise no longer holds.

- The [Lean Kernel Arena](https://arena.lean-lang.org/) lists 41 checkers and 278 tests. It runs
  each checker on each test and publishes whether the checker accepted, rejected or declined.
- [Tenet](https://github.com/keithadler/tenet) is an independent Lean 4 kernel written in C# on
  .NET. It reads both `lean4export` files and `.olean` files, derives recursors itself, and its
  README reports checking all of Mathlib (765,497 declarations) in about six minutes on a laptop
  with no failures. On the Arena it has no wrong answer and declines nothing.
- `nanoda`, `lean4lean`, `con-ron` and `con-leche` ship with the Lean 4.36 toolchain itself.

So Diesis is not the first Lean kernel on .NET and it is not the fastest. In a local run of the
Arena's tests it gave no wrong answer and accepted every library, Mathlib included, each inside
the Arena's time limit on the machine used, but it has no entry on the Arena and has not been run
on the Arena's runner. The README gives the
measured numbers.

## What a second .NET kernel is worth

A second implementation is evidence only to the extent that its mistakes are independent of the
first one's. For Diesis that holds in part.

- **Independent code.** Diesis shares no source with Tenet or with any other kernel. Its term
  store, substitution, caches and inductive checking were written separately. It differs from
  Lean's kernel in the ways listed in [design.md](design.md): it decides universe level
  inequality completely where Lean's comparison is incomplete, and it derives every recursor and
  its reduction rules itself and compares them with the ones the export states.
- **Not an independent reading of the theory, and since December 2026 not an independent
  strategy.** The rules follow Lean's C++ kernel. Until December 2026 Diesis chose what to unfold
  and when by a strategy of its own; it now applies reduction and definitional equality in the
  order of Lean 4.36's kernel, uses the same reducibility hints, and checks inductive types as
  Lean's `inductive.cpp` does. Those changes were made by reading that source directly, with the
  Arena's tests and Mathlib showing where Diesis was wrong. A misunderstanding shared with Lean's
  kernel would be shared here too, and a term on which Lean's strategy is slow is slow here.
- **Not independent authorship in the usual sense.** Diesis was written with heavy use of AI
  coding assistants, and so, by its author's own account, was Tenet. Two programs produced with
  similar tools can share blind spots that two programs by unrelated people would not. We know of
  no measurement of that effect and do not claim it is small.

What this adds up to: when Diesis and another kernel agree on a file, that is a second data point
from separately written code, on the same runtime as Tenet and a different one from the rest. It
is weaker evidence than an agreement between kernels written by different people from the theory.

## The second, naive checker

Diesis carries a second checker, `Diesis.Ref`, that implements reduction and definitional equality
with no caches, no lazy unfolding and no built-in arithmetic, and can re-check what the main
kernel admitted. It shares the main kernel's inductive metadata, so it can catch a wrong fast path
and cannot catch a wrong recursor. It is off by default and has not been run over a full library
since the December 2026 changes.

## What nobody appears to publish yet

All the comparisons we found between kernels are made per file or per declaration:

- The Arena records one verdict per checker per test file.
- Tenet's `DiffTest` and a closed `lean4lean` pull request compare kernels declaration by
  declaration, including the constants each one adds.
- [Pestycyd](https://github.com/jasisz/pestycyd) mutates export files and runs about ten checkers
  on them. Its README says: "Kernels answer once per document, so a disagreement says _that_
  checkers split, not _where_."

Below the declaration there are traces from single kernels. Tenet has a `--trace` option that
records the successful derivation steps of a check, and an independent replayer for them. A patched
copy of Lean's kernel (LeanDemoLogging) logs its inference, reduction and equality events for one
chosen theorem. Neither sends the recorded questions to a different kernel.

We found no project that records the individual questions a kernel asks while checking a
declaration ("are these two terms definitionally equal?", "what is the weak head normal form of
this term?") and puts the same questions to other kernels, keeping the cases where the answers
differ. That would say where two kernels part ways, including where both reach the same verdict
by different routes or where one of them gives up.

The search behind this was a reading of the repositories and documents above on 10 December 2026.
It did not cover the Lean Zulip after February 2026, and it cannot show that nobody is doing this
privately.

## What Diesis has and has not done about it

Diesis does not record or replay queries. An earlier design document in this repository described
such a protocol in the present tense, with a results table. None of it was built, and that
document has been removed.

What exists is the starting material: a kernel that follows Lean's procedures in separately
written code, a second checker inside the same process, and a driver that can already put the two
failing terms of a declaration to both. Building the recording and the replay against
other kernels is the work this project proposes to do next. Until it exists, Diesis is one more
checker with a measured score and a list of known gaps.

## Claims this project does not make

- It is not the first .NET kernel for Lean, and .NET is not a runtime the others lack.
- It has no "conformance map" of the Lean kernels.
- It has not found a bug in Lean's kernel or in any other checker.
- Its agreement with Lean's kernel on a library is evidence about that library and that version
  of Diesis, not a proof of anything about the kernel.
