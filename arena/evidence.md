# What is behind each sentence of our entries

[diesis.yaml](diesis.yaml) and [diesis-largo.yaml](diesis-largo.yaml) are our two entries in the [Lean Kernel Arena](https://arena.lean-lang.org/). This page says for each
sentence of their descriptions where it is proved, tested, measured or explained. `python3 scripts/arena-ready.py texts` fails if a sentence is missing here, or if something
that stands here is not in the repository. CI runs it. `--write` takes over sentences that were changed, and leaves the right side empty until somebody fills it.

A step such as `tests` is one of `python3 scripts/arena-ready.py run`, which has to pass for the commit that is submitted. What stands between two `@` comes from that run.

## diesis

| The entry says | Behind it |
|---|---|
| Diesis is an independent Lean checker written in C# on .NET 11. | The project files: [`<TargetFramework>`](../Directory.Build.props), [`Diesis.Core`](../Diesis.slnx). Independent: no code of Lean's kernel or of another checker is in it, see [the design notes](../docs/design.md) |
| There is a build for the rules of Lean 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1, all from one source. | Built by [`for profile in 4.36.0 4.37.0 4.37.1 4.38.0-rc1`](../scripts/arena-native.sh), and described in [Lean versions](../docs/lean-versions.md) |
| The first line of an export chooses between them, and a build declines an export that is not for its rules. | Tested: [the launcher](../scripts/test-arena-launcher.sh), [`Only_the_built_toolchain_is_selected`](../tests/Diesis.Tests/DriverExitStatusTests.cs). Step `tests` fails if more or fewer tests are declined than [`bugs/let-slot-retry`](declined.json), which is from a nightly version of Lean 4.39 |
| It checks definitions and theorems with interned values and closures. | The code: [`class ValueChecker`](../src/Diesis.Core/ValueChecker.cs). Described in [the design notes](../docs/design.md#3-the-checker) |
| It derives recursors, compares the exported rules with the derived ones and checks built-in declarations before using their reduction rules. | Tested: [`Indexed_higher_order_recursive_inductive_matches_expected_recursor_and_rules`](../tests/Diesis.Tests/InductiveBVarGenerationTests.cs), [`A_built_in_cannot_be_registered_unchecked`](../tests/Diesis.Tests/ParallelCheckTests.cs). Measured on the Arena's own wrong recursors and built-ins by step `tests` |
| Every export goes through the same program, the same kernel and the same command, and `diesis --check-export` does the same for everybody. | Tested: [the launcher](../scripts/test-arena-launcher.sh) for files of every size, and [`The_command_of_the_Arena_checks_a_file_as_the_plain_one_does`](../tests/Diesis.Tests/ArenaFirstThreadTests.cs) |
| Up to eight workers share the work. | The command: [`--jobs 8`](../scripts/arena-check.sh) |
| If they do not accept the export, it is checked again on one thread, which decides the verdict. | Tested: [`A_file_that_is_not_valid_is_rejected_exactly_as_on_one_thread`](../tests/Diesis.Tests/ParallelDriverTests.cs), [`A_bad_declaration_in_a_large_round_forces_sequential_replay`](../tests/Diesis.Tests/ParallelDriverTests.cs) |
| How the work is shared depends on the size. | [What depends on the size of a file](../docs/arena.md#what-depends-on-the-size-of-a-file) |
| A small export is finished by the first thread. | Tested: [`A_small_file_is_finished_by_the_first_thread`](../tests/Diesis.Tests/ArenaFirstThreadTests.cs) |
| With more than 1,048,576 terms the workers start at once, and types are admitted ahead of the checks that they rest on. | The code: [`SweptTerms = 1 << 20`](../src/Diesis.Cli/CheckExport.cs). Tested: [`A_valid_file_is_accepted_with_its_last_family_admitted_ahead`](../tests/Diesis.Tests/Round36Slot276DriverTests.cs) |
| With some 13 million, declarations of related names are checked together, too. | The code: [`FewestChunks`](../src/Diesis.Cli/RelatedOrder.cs). Described in [the design notes](../docs/design.md#11-checking-on-several-threads) |
| The Arena's wrong exports are small and never come there by themselves. | Measured by step `large`, which fails if one of them is not small |
| So @large-tests@ of them were put into a right export with @large-terms@ terms, and @larger-tests@ into one with @larger-terms@, at the beginning, in the middle and at the end. | Measured by step `large` with [this program](../tools/Diesis.LargeFiles/README.md) |
| Each was rejected, and the longest right part of each was accepted at the same place. | Measured by step `large` |
| The [design notes](https://github.com/michaelreaton/Diesis/blob/@REV@/docs/design.md) describe the reduction order, universe comparisons and differences from Lean. | [They](../docs/design.md) do |

## diesis-largo

| The entry says | Behind it |
|---|---|
| **Diesis Largo** is a small checker in C# with a proof of consistency in Lean. | What is proved: [`theorem accepted_is_stored`](../proving/largo/Proofs/Stored.lean). Checked by steps `proof` and `second` |
| It is not the kernel of [Diesis](https://github.com/michaelreaton/Diesis), and the proof says nothing about that one. | [The README](../proving/largo/README.md), and the project: [`Diesis.Largo.Machine`](../proving/largo/Diesis.Largo.Checker/Diesis.Largo.Checker.csproj) is all that the checker is built with |
| **What is proved:** for every theorem that the reader hands over in a file that Largo accepts, a constant with the same name, universe parameters and type has passed a check by the rules of [con-leche](https://github.com/leanprover/con-leche) and is stored, and nothing stored has the type `∀ (p : Prop), p`. | Proved: [`theorem accepted_is_stored`](../proving/largo/Proofs/Stored.lean), [`theorem no_accepted_theorem_says_everything`](../proving/largo/Proofs/Stored.lean). Checked by steps `proof` and `second`. That the proof is about the assembly that runs: step `model` |
| The theorem names this one type and no other false one. | The type: [`def everything`](../proving/largo/Proofs/Functions.lean) |
| It does not say that the constant is stored as a theorem, or that the proof in the file is the one that was checked. | What is compared: [`def Stored`](../proving/largo/Proofs/Functions.lean). Explained in [what is proved](../proving/largo/DETAILS.md#what-is-proved) |
| **What the proof does not cover:** the reader of the export format, a few lines of `Checker.cs` and `Program.cs` that hand its declarations over and print the answer, the step from the compiled C# to the Lean model that the proof is about, and what this model says of .NET's own classes. | [What is trusted](../proving/largo/DETAILS.md#what-is-trusted) |
| The step is made by a program of ours, and the classes are described by hand. | The program: [`--model`](../proving/largo/check.sh). The classes: [`BigInteger`](../proving/largo/Proofs/Dotnet.lean) |
| All of this is tested, not proved. | The reader: [`BothWaysSayTheSameAboutALine`](../proving/largo/Diesis.Largo.Tests/ReaderTests.cs). The lines that hand over: [`EveryDeclarationIsAskedFor`](../proving/largo/Diesis.Largo.Tests/AcceptanceTests.cs). The step to Lean and the classes: [how they are tested](../proving/docs/compiled-code.md#what-you-trust). All together: step `tests` |
| One condition is explained and not proved: no number that is handed in or made by a shift has more than 2,147,483,584 bits. | Explained: [one condition without a proof](../proving/largo/DETAILS.md#one-condition-without-a-proof), and for numbers that are handed in [what is trusted](../proving/largo/DETAILS.md#what-is-trusted) |
| The reader hands over none of more than 2^30 bits, and the machine looks at the size before each shift. | The code: [`MostBits = 1 << 30`](../proving/largo/Diesis.Largo.Checker/Trees.cs), [`GetBitLength`](../proving/largo/Diesis.Largo.Machine/Calculator.cs), [`GetBitLength`](../proving/largo/Diesis.Largo.Machine/Rules.cs). Tested: [`ANumberThatIsTooLargeForTheMachineIsDeclined`](../proving/largo/Diesis.Largo.Tests/ReaderTests.cs) |
| Once the machine has thrown an exception, nothing is accepted any more. | The code: [`return Acceptance.Of(machine, file)`](../proving/largo/Diesis.Largo.Checker/Checker.cs) is the one way to an acceptance and comes last. Tested: [`OfIsTheOnlyWayToAnAcceptance`](../proving/largo/Diesis.Largo.Tests/AcceptanceTests.cs), [`ACheckThatStopsEarlySaysSo`](../proving/largo/Diesis.Largo.Tests/CheckerTests.cs) |
| .NET is trusted, and so is con-leche's assumption that there is a model of set theory. | [What is proved, and what is assumed](../proving/largo/DETAILS.md#what-is-proved) |
| [More](https://github.com/michaelreaton/Diesis/blob/@REV@/proving/largo/README.md). | [It](../proving/largo/README.md) is there |
| **What comes from con-leche** (revision `ee811ae`, Apache-2.0): the rules and the proof that they are consistent. | The revision: [`ee811aeff335ada2bad4725111e9693034ed49d8`](../proving/largo/Proofs/lakefile.toml). Whose work is what: [the notice](../proving/largo/NOTICE) |
| Its check of a declaration runs here as data: 160,367 numbers, which Lean's kernel has compared with con-leche's functions. | Proved: [`compareFunctions`](../proving/largo/Proofs/Matching.lean). Checked by step `proof`. Tested: [`TheNumbersAreTheOnesThatLeanHasSeen`](../proving/largo/Diesis.Largo.Tests/ProgramTests.cs) |
| So this is no second opinion on con-leche's rules. | [It is no second opinion](../proving/largo/README.md) |
| Ours are the translation into these numbers, the machine in C# that runs them, and the proof that its compiled code gives only what con-leche's check gives. | [Whose work is what](../proving/largo/README.md#whose-work-is-what) |
| **What makes it fast:** for most definitions and theorems a search without any proof looks for the steps, and small methods in C# check each step. | The code: [the search](../proving/largo/Diesis.Largo.Checker/Search.cs), [the steps](../proving/largo/Diesis.Largo.Machine/Rules.cs). How many declarations it is for Mathlib is in [how it works](../proving/largo/DETAILS.md#the-way-of-a-theorem) |
| It is proved that these methods only make facts that hold by con-leche's rules. | Proved: [`theorem accepted_is_stored`](../proving/largo/Proofs/Stored.lean) rests on it, for any calls in any order. Checked by step `proof` |
| Where the search finds no way, the numbers check the declaration alone. | Tested: [`TheSearchAgreesWithTheNumbers`](../proving/largo/Diesis.Largo.Tests/LevelTests.cs) |
| The search never rejects anything. | [The answers](../proving/largo/DETAILS.md#the-answers) |
| The proof is about "accepted" only. | [What is proved](../proving/largo/DETAILS.md#what-is-proved) |
| "Rejected" carries none: mostly con-leche's check says so, and in a few cases, such as a wrong projection, tested code of ours. | Tested: [`RejectsAProjectionThatIsNotThere`](../proving/largo/Diesis.Largo.Tests/CheckerTests.cs). Measured on the Arena's wrong files by steps `tests` and `large` |
| Like con-leche, it accepts the three standard axioms and fixed forms of `Lean.trustCompiler`, `Lean.ofReduceNat` and `Lean.ofReduceBool`. | Tested: [`AcceptsAFileOfLean`](../proving/largo/Diesis.Largo.Tests/CheckerTests.cs). Described in [what is proved](../proving/largo/DETAILS.md#what-is-proved) |
| It declines all others, except a `sorryAx` that nothing uses. | Tested: [`DeclinesAnAxiomThatItDoesNotKnow`](../proving/largo/Diesis.Largo.Tests/CheckerTests.cs), [`AnUnusedSorryIsCountedAndNotStored`](../proving/largo/Diesis.Largo.Tests/CheckerTests.cs) |
| Like con-leche, it puts the basic declarations such as `Nat` and `Eq` in front of every file. | The code: [`prelude.trees`](../proving/largo/Diesis.Largo.Checker/Checker.cs) |
| But a file that uses one of them and does not declare it is rejected, as Lean rejects it. | Tested: [`WhatAFileUsesItDeclares`](../proving/largo/Diesis.Largo.Tests/FileNamesTests.cs). What Lean says is in [the answers](../proving/largo/DETAILS.md#the-answers) |
