# The second kernel

Diesis contains two kernels for Lean 4. The first one is fast and does all the work. The second one, in
[`src/Diesis.Second`](../src/Diesis.Second), is slow, small and plain. It is there to contradict: a verdict counts
only if both kernels agree. If they do not, Diesis gives no verdict on the file.

The reason is the wrong verdicts of the past. Diesis 1.7.0 accepted proofs of `False` because a shortcut of the fast kernel
took one name for another ([changes](changes.md)). Such faults sit in what makes the kernel fast, so a
kernel without shortcuts, written by itself, does not share them.

## What you see

```
FIRST     accepted: every declaration was checked (a second kernel looks at it now, at most 10 s)
SECOND    accepted too: a second kernel, written apart from the first, checked all 2,296 declarations
VERDICT   accepted: every declaration was checked
```

The first line comes before the second kernel begins, so nobody has to wait for that to see what the first one says.

If the two do not agree, the exit status is 2 (declined). The report names the declaration and what each says:

```
SECOND    the two kernels of Diesis do not agree:
  first     accepted: every declaration was checked
  second    rejected: N.s: 'N.s' differs in numbers from what its declaration gives
VERDICT   declined: the two kernels of Diesis do not agree
```

Then one of the two has a fault. Please report it with the file.

Diesis asks more of a file than Lean does. A declaration may not use one that comes after it, and none
may be `unsafe` or `partial`. The recursors of a type and the four quotient constants must all be there, and what the file states about
a type must be right, even where Lean 4.36 and 4.37 do not look at it. A record holds the types of one family, in the order in which they
list each other. From Lean 4.38 on `UInt8.ofNat` stands before `String.ofList`, because strings are written out with it. A constant that the kernel knows by name, such as `Nat.add`,
must be declared as in Lean's own library. If the first kernel refuses a file in which one of these is broken, and the second finds nothing else wrong, the file stays
rejected. The report then says that Lean allows it and which rule was broken.

If the second kernel has no answer, the verdict of the first one stands, and the report says that nobody has checked
it twice and why. The library tells the same in `CheckResult.CheckedTwice` and `CheckResult.SecondOpinion`.

## What is checked twice, and what is not

The second kernel checks whole files or nothing. It gets a certain processor time, 10 seconds unless you say otherwise.
The option `--second` sets it:

| Option | Meaning |
|---|---|
| `--second 10s` | At most 10 seconds, or any other whole number. This is what happens without the option |
| `--second all` | No limit |
| `--second off` | The second kernel is not asked, and the report does not mention it |

Why 10 seconds: of 24 real files up to 20 MB, exports of small projects and of single proofs, the second kernel finishes 22 in
that time and all in 15 seconds, half of them in less than 3 (native build, one processor). The first kernel
takes 0.02 to 0.75 seconds for each. A limit that is a multiple of the first kernel's time would have to be the 30-fold to
reach the same files.

**Some proofs need more than that, in Lean too.** A sum or product of a variable and a large number, as in `(x * 146097 + 197913) % 2^32`,
is taken apart one by one if the kernel has to look at its value. One theorem about .NET's calendar has 3.5 million unfoldings by Lean's own count.
Lean 4.36.0 needs 91 billion instructions for its file, 71 of them for this theorem, and the second kernel 159. The usual limit ends it, and then the
verdict is that of one kernel. Four proofs of this kind were checked by both after they had been split into small lemmas.

A large file is not checked twice. In a second the second kernel gets through 1.2 to 3.7 MB of a file with real proofs. So with the usual limit a file above 40 MB
is not begun, and costs nothing more. **An accepted Mathlib is therefore the verdict of one kernel.** The rule is the same for
every file. It looks at the size of the file and at the time, never at names or content.

Since the limit is a time, whether a file near the limit is checked twice can differ from run to run. The verdict
cannot differ by that, unless the two kernels disagree.

The entry in the Lean Kernel Arena does not ask it (`--second off`). With the usual limit it would answer for the small
tests and not for Mathlib, and the tests of correctness would then run in another configuration than those of speed. There one kernel
decides every test.

`diesis` in a project folder asks it in the same way. A PASS says "two kernels checked them" or "one kernel checked them", and
`--json` says why the second one had no answer.
The server for agents, `diesis mcp`, asks it only for a `check` with the argument `second`, such as `10s`, and says so in the answer.

The time is the processor time of the process from the start of the second kernel. Each check in a process gets all of it. If a program does other work at the same time, that
counts as well.

Checks of a part of a file (`--changed`), and files that come through a pipe and can be read only once, are not checked twice.

A [`ProofSession`](library.md#ask-many-questions-about-one-library) asks the second kernel about its library, by the
same rule as for any file, and `Base.CheckedTwice` tells the result. **It does not ask it about a question.** The answer to
a question is that of the first kernel alone, and `CheckedTwice` is false in each. To have both kernels judge what a search has found, export
it with everything it rests on and run `diesis --check-export FILE --second all`. `ProofChecker.Check` asks the second
kernel too, but within the usual limit.

## The rules it follows

It is written from Lean's own source and from nothing else: `src/kernel`, `Lean/Replay.lean`, `Lean/Level.lean` and
`LeanExport` of Lean 4.36.0, 4.37.1 and 4.38.0-rc1. Every rule in the code names the function of Lean that it comes from. The project
references no other project of this repository, and a test keeps it that way. **Do not copy code from the first
kernel into it, and do not look there for how to do something.** Two kernels with the same mistake are worth one.

The version of Lean that wrote the file decides which rules apply, whatever build of Diesis runs. Files of older
versions get the rules of 4.36. If their Lean may [run compiled code](lean-versions.md#lean-4331-to-4350) for one of the declarations, there is
no answer. The second kernel finds that out by itself.

It differs from Lean in these points:

- **Arithmetic.** Lean trusts that `Nat.add` adds. A file can define it differently, so here an operation is
  computed only after the file's own definition was found to give the same, either by its equations with variables or because the
  definition is word for word one that Lean ships. Otherwise the definition is unfolded, which is slow and always right.
- **Names of binders** are not kept. For Lean 4.38 they matter in one place, when the copies of nested inductive types are
  told apart. If a difference could come from that, the second kernel gives no answer.
- **Universe levels** are compared by Lean as they are written, and how it writes a maximum after a substitution can
  depend on what it shares in memory. If a file states one of the other possible spellings, the second kernel gives no answer.
- **The first line.** It must say the format and the version of Lean, and have each key once. Lean 4.36 and 4.37 do not read it, and 4.38
  only skips over it. No exporter writes another one. If the line cannot be read at all, the second kernel gives no answer.
- **Literals.** Lean 4.38 gives a string literal the type `String` and does not look at how the file declares that. Here a string or a
  byte array needs a `String` and a `ByteArray` of the same shape as in Lean's library. If the file's `String` asks something
  else of its bytes than to be UTF-8, `String.ofList` of the characters must be a string with these bytes. Then the file has
  the value itself. Otherwise the second kernel does not accept: it refuses what Lean refuses, and to the rest it gives no answer.
- **A proposition nested in a structure** is accepted. Lean 4.38.0-rc1 refuses it, and has
  [changed the rule](https://github.com/leanprover/lean4/pull/17366) since. Both kernels follow the new one.
- **Limits.** Lean stops at a depth of recursion and at a memory limit. Here a stack of 1 GB is the only limit, and
  using it up gives no answer.
- **Sums and products with a variable.** To see that `x + 197913` is no numeral, Lean takes it apart in 197,913 steps, each a call
  inside the one before. The steps and their order are the same here, but the sums that wait are in a list. The collector of .NET walks through
  all open calls each time, and that took half of the work on such a proof.

## How it is tested

| Compared with | Result |
|---|---|
| Lean's own answers to 2,964,108 comparisons of small terms, a third for each version | the same |
| Lean's own answers to 4,233 declarations around the shortcuts of the first kernel | the same |
| 1,104 files that break or just keep a single rule, with Lean's answers | the same |
| 159 files made by chance from valid ones, on which a version of Diesis and Lean differ | the same as Lean |
| The rule book of the tests: a file that breaks and one that keeps each condition of Lean, 3,082 for four versions | the same |
| 142 ways to write a line, such as `1e0` for 1, for the version of each build | taken or refused as by Lean |
| 952 files in which one member of one line is changed, or the text is damaged | the same |
| The tests of the Lean Kernel Arena | every expected outcome, see below |

All but the last run with the tests of this repository
([`SecondKernelTests`](../tests/Diesis.Tests/SecondKernelTests.cs)).

## What it would have stopped

1,163 files whose answer by Lean is known were given to the released versions and to the second kernel:

| Version | Accepted, though Lean refuses | Refused, though Lean accepts | Of these the second kernel contradicts |
|---|---|---|---|
| 1.7.1, 1.7.2 | 73 files, 19 rules | 18 files, 8 rules | all 91 |
| 1.3.2 to 1.7.0 | 77 files, 23 rules | 19 files, 9 rules | all 96 |

These figures say what a second opinion is worth where it is asked, which `--second` decides. They count only faults
that somebody has found.
