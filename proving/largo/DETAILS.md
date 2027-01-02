# Diesis Largo in detail

[README.md](README.md) has the claim in short. This page says how the checker works, what exactly is proved, what is trusted, and what the checker accepts.

## How it works

con-leche is a Lean checker, written in Lean, with a proof that it accepts no contradiction. It has two parts that matter here. Its check of a declaration is a set of Lean functions. And beside them stands a list of single steps, for example "an application of a lambda reduces like this" or "these two terms have the same type, and that is a proposition, so they are equal". con-leche proves that everything that can be put together from these steps is right.

Largo has a machine for each of the two, and they work together:

- **The numbers.** The functions of the check, turned into a program for a small machine with a stack. It can check every declaration alone, but slowly.
- **The steps.** For each step there is a method in C#. It looks at facts that are there already and makes a new fact, such as "this term has this type". These are fast.

### The way of a theorem

1. The reader makes values of the declarations in the file, and hands them to the machine.
2. The [search](Diesis.Largo.Checker/Search.cs) works like an ordinary checker. For each thing that it finds, it asks the machine for a step. **It needs no trust:** the machine looks at the step and refuses a wrong one, and a fact is only ever made by a step.
3. At the end the search hands over the declaration with its facts: the type has a type, that is a sort, the value has a type, and that is equal to the declared one. `Rules.Adopt` looks at these facts. It also goes through the type and the value once: no variable may be free, each level parameter must be declared, and each constant must be there.
4. The numbers check what is left of the declaration, such as its name. Then it is in the environment.

If the search finds no way, the numbers check the declaration alone. They also check each axiom and each inductive type. In Mathlib that is 7,570 of 820,355 declarations ([measured with commit 64fabe85](#what-it-accepts)). The search never rejects anything.

### The parts

1. **The program.** [Translator.lean](Proofs/Translator.lean) turns the functions of con-leche's check into programs of a very small language about trees, and proves for each one: if the program gives anything, it gives what the function gives.
   Six of them are asked from outside: the check of a declaration, the reading of some values that it compares with, whether a declaration is stored, what is left of a check when the questions about types are answered, what is special about a name, and whether a list is the one of the bytes of a text. The last four are ours ([CheckedFunctions.lean](Proofs/CheckedFunctions.lean)).
2. **The numbers.** [Compiling.lean](Proofs/Compiling.lean) writes these programs as 160,367 numbers. They say what to do, where each function begins, how many values it takes, whether its answers are remembered, and which constants there are. They stand in [CheckedProgram.cs](Diesis.Largo.Machine/CheckedProgram.cs) and are compiled into the machine. Nothing is proved about this writing, and nothing needs it: see 6.
3. **The loop.** One loop ([Runner.cs](Diesis.Largo.Machine/Runner.cs)) goes through the numbers. It knows a dozen instructions, such as "make a tree", "call a function" and "go on by the tag of this tree". Its calls stand on a stack of its own.
   Every tree is kept once ([TreeTable.cs](Diesis.Largo.Machine/TreeTable.cs)), so two trees are the same if their places are. What some functions have given is remembered ([AnswerTable.cs](Diesis.Largo.Machine/AnswerTable.cs)). Constants are found by an index ([ListIndex.cs](Diesis.Largo.Machine/ListIndex.cs)). Beside a term stands which variables it can have, and a walk through a term stops where there is nothing to do ([Cutoffs.lean](Proofs/Cutoffs.lean)).
4. **The steps.** [Rules.cs](Diesis.Largo.Machine/Rules.cs), [Structures.cs](Diesis.Largo.Machine/Structures.cs) and [Shapes.cs](Diesis.Largo.Machine/Shapes.cs) have a table of terms, a table of facts, and about ninety methods that add to them. The facts of a declaration go when it is done. Only what the levels of a constant make of a term that stays, such as the constant's type, can be kept in a table of its own, because most declarations ask for the same ones again. Whether a list is the one of the bytes of a text is the one step for which they ask the numbers. [Joined.cs](Diesis.Largo.Machine/Joined.cs) ties the terms to the trees: a term stands for a tree only if it was built beside it, part by part.
   `new Rules()` is the only way to such a machine, and `Machine.Checked()` to the one for the numbers. No other assembly is a friend of this one. After the check, `Acceptance.Of` asks for each declaration that the reader has handed over whether it is stored. There is no other way to an `Acceptance`, and the checker says `accepted` only with one.
5. **The model.** `diesis --model` reads the compiled methods and tables of the machine and writes down in Lean what they do ([Compiled.lean](Proofs/Compiled.lean)). So what the proof is about is the compiled assembly, not the source.
6. **The proof.** Four parts meet:
   - *The numbers are the program.* For each function, Lean's kernel compares the numbers in the compiled tables with the program of this function ([Matching.lean](Proofs/Matching.lean)). It is proved that numbers which pass this comparison run like the program ([ComparedNumbers.lean](Proofs/ComparedNumbers.lean)). One wrong number, and the proof fails.
   - *The loop runs the numbers.* Whatever `Run` returns is what the numbers give ([LoopRight.lean](Proofs/LoopRight.lean)). This includes the tables, what is remembered, and where walks stop.
   - *Every fact is true.* For each method that makes a fact, the proof shows the steps of con-leche behind it ([Proofs/Allegro](Proofs/Allegro)). What they lead to is an answer that con-leche's check may take, and con-leche's own proof, which works for any such answers, says the rest ([Judge.lean](Proofs/Allegro/Judge.lean), [Mixed.lean](Proofs/Allegro/Mixed.lean)).
   - *Nothing gets in between.* Whatever is called, in whatever order and with whatever numbers, all this stays true ([Reached.lean](Proofs/Allegro/Reached.lean)).

## What is proved

`Allegro.accepted_is_stored` in [Stored.lean](Proofs/Stored.lean):

> `new Rules()` gives a machine. Then any of its public methods and `Acceptance.Of` are called, one after the other, in any order, with any arguments, and none of them throws. Then `Acceptance.Of` gets a list of declarations, and does not throw. Then
> - the environment that the machine holds is one that con-leche's check has reached from nothing, declaration by declaration. For a theorem, a definition or an opaque constant its questions about types may have been answered by con-leche's steps, and then not by its own functions,
> - no constant in it has the type `∀ (p : Prop), p`,
> - and each declaration of the list is stored in it.

What *stored* means:

| declaration | what the environment has |
|---|---|
| theorem, opaque constant, axiom, quotient | a constant with the same name, universe parameters and type |
| definition | a definition with the same name, universe parameters, type and value |
| inductive types | for each type, constructor and recursor, a constant with the same name, universe parameters and type |
| `sorryAx` | nothing. The check accepts this axiom and stores it never. Whatever uses it is refused |

So no theorem in the list says `∀ (p : Prop), p` (`Allegro.no_accepted_theorem_says_everything`).

- **Axioms of the proof:** `propext`, `Classical.choice` and `Quot.sound`. Lean 4.37.0 checks it.
- **Assumption:** like con-leche's own theorem, it assumes a model of set theory, `SetTheory V`: extensionality, pairs, unions, power sets, foundation, replacement for every Lean function, and an endless chain of Grothendieck universes, each a member of the next. That there is such a model is a real assumption. It is not one of the three axioms.
- **Axioms in the files it checks** are another matter. con-leche's check stores `propext`, `Classical.choice`, `Quot.sound`, and also `Lean.trustCompiler`, `Lean.ofReduceNat` and `Lean.ofReduceBool`, each only in the exact form for which con-leche has a justification. It accepts a declaration of `sorryAx` without storing it, and refuses whatever uses it. It declines every other axiom.

The theorem does not say that a call succeeds or ends, not even `new Rules()`; that good proofs are accepted is tested only.
It speaks of the declarations that are handed over, not of the file they were read from. It doesn't say that the proof *in the file* is the one that was checked: a theorem stands for its statement, and that has been proved. The kind isn't compared either, so an axiom in the list may be stored as a theorem. Of inductive types it doesn't compare what else is stored, such as the rules of a recursor; con-leche's check makes these itself.

## What is trusted

- **The translation of the compiled methods to Lean.** It is tested, not proved, and this is the largest gap. If `diesis --model` misreads a method or a table, the theorem is about another machine.
- **The models of .NET's own classes.** What `BigInteger`, `List<T>` and arrays do is written by hand in [Dotnet.lean](Proofs/Dotnet.lean). It is compared with .NET by tests only.
- **One condition that the proof leaves out.** See [below](#one-condition-without-a-proof).
- **The compiler and the runtime** of .NET, and the hardware.
- **The caller.** The calls come one after the other, from one thread at a time. A step that is refused gives zero or false, and the machine can be used on. After a call has thrown, the machine checks nothing more and gives no `Acceptance`; the checker only asks it where it has stopped, to say why. Arrays that are handed in are not null, and nobody writes into them during the call. Nobody reaches private members by reflection. The tests do that to give a machine another program, and the theorem does not hold for those machines. A `BigInteger` that is handed in has at most 2,147,483,584 bits. The reader hands over none of more than 2^30 bits, because [Trees.cs](Diesis.Largo.Checker/Trees.cs) declines the file before that, and the search only those that it got from the machine and the ones next to them. That is all that a caller has to keep to: numbers of terms and facts may be any.
- **The reader.** These files turn an export into trees. If one of them misreads it, the machine checks something that is not in the file.
  - [ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs) goes through the lines and knows what each one means.
  - [LineReader.cs](Diesis.Largo.Checker/LineReader.cs) reads the numbers and texts of a line that is written just as lean4export writes it. Those are most lines. The others are read with .NET's own JSON classes, and tests compare both ways.
  - [Trees.cs](Diesis.Largo.Checker/Trees.cs) asks the machine for each tree. All that the reader hands over comes from here.
  - [TreeFile.cs](Diesis.Largo.Checker/TreeFile.cs) takes the place of the first two with `--trees`, for files that hold trees already. It reads `prelude.trees` as well, and for that it needs no trust: the theorem holds whatever is in it.
- **A few lines of [Checker.cs](Diesis.Largo.Checker/Checker.cs) and [Program.cs](Diesis.Largo.Checker/Program.cs).** They hand the list of the reader to `Acceptance.Of` as it is, say `accepted` if there is an `Acceptance` for as many declarations as were read, and print it. In between, only [DeclarationOrder.cs](Diesis.Largo.Checker/DeclarationOrder.cs) gets this list, and it only reads it.

The search needs no trust. We made one that lies: it hands over wrong terms and facts, takes refusals for facts, calls methods that nobody asked for, and offers for wrong declarations every fact that there is. In 1,626 runs over 301 files, 241 of them wrong, it told 22,025 lies and offered 143 million facts for wrong declarations. No wrong declaration was accepted. That was on 31 December 2026, with the checker of [commit d34bf5c3](#what-it-accepts) and this search in place of its own.
The order of the declarations needs no trust. At the end the machine looks for every declaration of the file, and there is an `Acceptance` only if something with its name, its universe parameters and its type is stored, and for a definition with its value, too. For an inductive type that holds for each of its constants. So one that says the same as another one in the file could be left out, and a theorem could be stored with another proof: what it says has been proved all the same. The exception is an axiom with the name `sorryAx`. It is never stored, so the machine can't tell whether it was left out.

### One condition without a proof

A `BigInteger` has at most 2,147,483,584 bits, and .NET throws where another one would need more. But a shift in .NET 11, and in .NET 10 and 11 a long array of bytes, can make a larger one, and the model knows none that large. So `diesis --model` writes a second name that ends in `.when` for the methods that can come to a shift or to such bytes, and asks there for the condition `BigIntegersFit`: neither of them makes such a number. Lean can't prove it. **Our proofs use the names without it**, so this reason is ours, from reading the code:

The machine makes no number from bytes. Two methods shift a `BigInteger`, and both look at its size first. `Calculate` in [Calculator.cs](Diesis.Largo.Machine/Calculator.cs) refuses numbers of more than 2^29 bits, and doesn't shift by more than 2^29. `Result` in [Rules.cs](Diesis.Largo.Machine/Rules.cs) shifts left only numbers of at most 2^29 bits, by at most 2^24. So a shifted number has at most 2^30 bits, and a right shift only makes a number smaller. What `Calculate` refuses throws an exception, and the checker then doesn't accept the file. What `Result` refuses is no step.

### Wrong models that were found, and this machine

In December 2026 wrong models were found and repaired in `diesis --model`. We looked through every instruction of the compiled machine and of `Acceptance` for the patterns behind them. It has none:

- **A generic struct or sealed class that answers an interface** ([#210](https://github.com/michaelreaton/Diesis/issues/210)): the machine calls no method of an interface, and has no generic type. Its own structs are read-only, and none answers an interface.
- **A span that lies in something else** ([#211](https://github.com/michaelreaton/Diesis/issues/211)): it has no span and no `ref` parameter. The address of an element is used at once, to change this element, and given to nobody.
- **A static constructor that is left out** ([#212](https://github.com/michaelreaton/Diesis/issues/212)): the only one is that of `CheckedProgram`, a static class. It fills the tables, and the model reads them.
- **A `Memory<T>` whose place in a struct is taken for a smaller one** ([#213](https://github.com/michaelreaton/Diesis/issues/213)): it has no `Memory<T>`. It also has no address of a field, no boxed value, no lambda and no text put together from values.
- **The same array twice:** no public method takes more than one array, and none keeps one that it gets. Inside, only the constructor of `Runner` takes more, and it reads them and keeps copies. No public method gives an array out, so nobody can hand the machine one of its own. Every array in a field was made by the object that has the field.
- **Null and virtual methods:** no instruction makes a null, and no method of the machine is virtual.

### Proved and tested about the program

- **Proved:** the numbers that the machine starts with are the ones of its compiled tables, and those are the program. A wrong number among the ones that say what is remembered can't make an answer wrong.
- **Tested:** no file can change the program. No file is read for it, and three wrong ones beside the checker change nothing. A machine that gets one changed number by reflection does accept a wrong theorem, so the numbers matter. A fingerprint notices a change of the source without Lean.
- **Neither:** that the assembly you run was built from this source.

`prelude.trees`, the basic declarations and the values that some checks compare with, is still a file. The machine checks it like any other data, and the theorem holds whatever is in it.

## The answers

The checker says `accepted`, `rejected` or `declined`, like con-leche, and how many declarations **the file** has. The basic declarations that come before every file are not counted.

- `accepted` means that every declaration of the file, as it was read, is stored. A `sorryAx` that nothing uses is the exception: it is counted and accepted, but never stored.
- `rejected` means that something in the file is wrong. **It carries no proof.** Mostly it is con-leche's check, run by the numbers, that says so. The search never does. In these cases code of [Checker.cs](Diesis.Largo.Checker/Checker.cs), [ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs), [FileNames.cs](Diesis.Largo.Checker/FileNames.cs) and [DeclarationOrder.cs](Diesis.Largo.Checker/DeclarationOrder.cs) says it instead, and is only tested:
  - the file breaks the rules of the format, or what it says about an inductive type doesn't fit together,
  - a constant, a number or bytes are used that the file does not declare, or only later. The basic declarations such as `Nat` and `Eq`, and what the operations on `Nat` need, may come later, because Largo brings them forward as con-leche does,
  - `sorryAx` is declared twice,
  - a projection asks for something that isn't there. con-leche's check with the proof only says that it has no such projection. The rule that tells wrong from unsupported is the one of con-leche's faster, cached check,
  - a safe declaration uses one that is marked unsafe or partial. A number uses `Nat`, and a text uses `String`,
  - the file has Lean's quotient types and also a declaration of its own with one of their names.
- `declined` means that Largo can't tell. That is so for everything it doesn't support, and for a file that is too large for the machine.
- What the header says is not used, not even the version of the format. A line is judged by what it says.
- A file with a header and no declarations is accepted, and the answer says that it has none. With `--trees`, the same goes for a file that has trees and no declaration.
- A file of 0 bytes is declined, because it may have been cut off, with `--trees` as well. con-leche accepts an empty export.
- With `--trees`, a line declines the file if it has anything but digits and blanks after its first letter, or if it names a line that doesn't come before it.
- con-leche declines a file at the first declaration that says it is unsafe or partial. Largo reads on, and rejects the file if the rest is broken or if a safe declaration uses that one.
- How many declarations a file has is known only if the whole file could be read. Otherwise the answer says 0.

**What con-leche accepts and Lean refuses.** We asked Lean 4.37.1 (`leanchecker --from-export`) about each of these, and Largo refuses them as well: a file that uses a basic constant and never declares it, a second `sorryAx`, a recursor whose counts are wrong but have the right sum where its type says that it has nested types (unless the recursor says it is unsafe, see below), and the name of a variable or a name in `all` that is not in the file. An unknown word for the safety of a definition is declined by con-leche, and rejected by Lean and Largo. The [tests](Diesis.Largo.Tests/FileNamesTests.cs) have an example of each. Apart from these, from unsafe declarations, from the empty file and from the limits below, we know of no difference between the answers of Largo and con-leche.

**What Largo accepts and Lean refuses.** Lean 4.37.1 asks for the members `all`, `hints`, `cidx`, `induct` and `isReflexive`, and refuses a line without them. Largo and con-leche accept it, since nothing depends on them.

**What nobody uses.** What a type says about `numIndices`, `isRec` and `isReflexive` changes the answer of none of the three. Of `numNested` Largo and con-leche only ask whether it is zero, and Lean doesn't ask for it.

**What Lean accepts and Largo rejects.** `leanchecker` looks for what a declaration needs, so it accepts a file whose declarations stand in the wrong order. Largo and con-leche reject it, except for the declarations that they bring forward. It also makes the constructors and recursors of an inductive type itself, and compares them with those of the file, but not with one that says it is unsafe. Largo and con-leche look at these too, and reject the file if the fields of such a constructor or the type, the counts or the rules of such a recursor are wrong. Where the type says that it has nested types, they ask such a recursor only for the sum of its numbers of parameters, motives and minor premises.

Nothing is decided by the clock. The machine forgets what its functions have given when it remembers more than eight million answers after a declaration; that changes the time and the memory, and no answer. The search leaves a declaration to the numbers where it would go too deep for the stack, needs 67,108,863 facts, or makes more than 67,108,864 new terms at a stretch. Every term that the rules make counts, also if there is one like it. The count begins again whenever terms are kept for later: after each part of the constants that were declared before, after the type of the declaration, with the value if it is a definition, and then for the search itself. A part of a constant that doesn't fit isn't known to the search from then on.

## What it accepts

It has the limits of con-leche's check with its own configuration. It has no projections of indexed types, and numbers of at most 134,217,728 bytes. A file with axioms, definitions, opaque constants or inductive types that say they are unsafe or partial is not accepted. The same mark on a constructor, a recursor or a whole block is read and has no effect, as in con-leche: what is checked is what they say, not the mark.
The machine has smaller limits of its own. The numbers that it calculates with, not the results, have at most 536,870,912 bits, 67,108,864 bytes. A left shift goes by at most 536,870,912 places unless the number is zero. For a power of 2 or more, the exponent times the length of the base may be about 2^25 words of 32 bits. The trees have at most 2^30 cells of four bytes, the answers that are remembered at one time as many, and the stack 2^28. A file that needs more is declined.

The rules calculate no further than Lean's own kernel: no exponent of more than 32 bits, even for a power of 1, and no number of more than 128 MiB. Beyond that the numbers decide, with con-leche's limits. A product that isn't zero has as many bits as its two factors together, or one less, and the rules look at its size only when they have it. So the search leaves a product to the numbers if both factors together have more than 1,073,741,824 bits, 128 MiB. With one bit more it might still have fitted, and then the numbers decline the declaration, because one of the two factors is too large for them. That a result is right is proved. That the rules stop where Lean does is only tested.

The answers, the times and the memory in the rest of this section were measured on 31 December 2026. The files are tests of the [Lean Kernel Arena](https://arena.lean-lang.org): the 514 that were published on 27 December, and 50 that were offered in open pull requests. The checker ran with one thread. **551 answers are right, none is wrong, and 13 files are declined.** None ran out of time or memory, but the limits were not the same for all:

- **557 small tests**, three at a time. Each could take as many seconds of processor time as the Arena allows it, or 100 where it has no limit, and .NET could use 14.5 GiB for its objects. The largest process had 5.7 GiB in all. By the clock, six of them took longer than the Arena's limit while the computer was overloaded. We ran these six again, one at a time, and each stayed within it: the two longest took 68 of 110 s and 71 of 120 s.
- **7 large files**, one at a time. Each process could use 16 GiB in all, 14.5 of them for the objects of .NET, and two hours by the clock. Afterwards we compared the times with the Arena's limits, and no file had reached its own, neither by the clock nor in processor time.

They were not all measured with the same commit either:

| commit | measured with it |
|---|---|
| cc086c30, the last one that changed the checker | the 557 small tests, and con-leche's own test files |
| d34bf5c3 | the large files without Mathlib, and [the search that lies](#what-is-trusted) |
| 64fabe85 | Mathlib |

From 64fabe85 to d34bf5c3, the search learned to go on after a constant that it can't read, and no longer asked for products that are far too large. After that it became stricter about products and about its limit on terms, and the reader of `--trees` about damaged lines. We ran 100,000 declarations of Mathlib with each of the three. All three accept them, and the search finds the steps for the same number of them. d34bf5c3 took 0.04% more instructions than 64fabe85, and cc086c30 took 0.36% fewer than d34bf5c3. Of the three, only 64fabe85 was run over the whole of Mathlib.

Libraries that it accepts:

| library | declarations | time by the clock | processor time | limit | most memory | load |
|---|---|---|---|---|---|---|
| init | 68,493 | 83 s | 84 s | 370 s | 1.0 GiB | 202, 210 |
| std | 120,898 | 122 s | 125 s | 600 s | 1.6 GiB | 210, 236 |
| con-leche | 46,386 | 129 s | 132 s | 920 s | 1.8 GiB | 236, 238 |
| cslib | 476,170 | 548 s | 548 s | 1,600 s | 6.1 GiB | 206, 195 |
| navier-stokes-euler | 126,468 | 829 s | 827 s | 1,840 s | 4.4 GiB | 195, 166 |
| mathlib | 820,355 | 1,923 s | 1,898 s | 4,120 s | 12.1 GiB | 385, 288 |

Each row is one run, and no two of the six ran at the same time. The memory is the largest working set of the process. The time by the clock is the one that the checker prints. It begins before the checker reads `prelude.trees`, and ends with the answer. The processor time is that of the whole process, and it can be the longer one because .NET compiles methods on a thread of its own. The computer has two Intel Xeon Gold 6130 with 2.1 GHz, 64 hardware threads in all, and 372 GiB of memory. It ran Linux and .NET 11.0.1, and it was overloaded with other work: the last column is its load, the average of a minute, at the beginning and at the end of the run. We have no times from a quiet computer.

The declined files are `cedar`, which con-leche declines as well, and 12 tests with a changed basic library, `bad-prelude`. For ten of those 12, Lean 4.38.0-rc1 accepts the file.

con-leche's own 706 test files get the same answer as from con-leche, apart from the empty file, which is declined here.

## Making it again

`check.sh remake` writes the program and the model again, after a change of the machine or of the translation. `prelude.trees` is made by [WriteTrees.lean](Proofs/WriteTrees.lean) (`Dump.file`, with the last argument `true`).

con-leche is Apache-2.0 like this repository. [NOTICE](NOTICE) says what comes from it.
