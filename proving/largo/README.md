# Diesis Largo

A checker for Lean 4 proofs, in C#, with a proof of consistency in Lean. It is fast enough for whole libraries.

> **The claim:** for every theorem that the reader, which has no proof, hands over in a file that Largo accepts, one with the same name, universe parameters and type has passed a check by the rules of [con-leche](https://github.com/leanprover/con-leche) and is stored, and nothing stored has the type `∀ (p : Prop), p`.

The claim is about what a theorem says. That the proof in the file is the one that was checked is tested, and not part of the claim.

**The proof does not cover** the reader of the file, a few lines that hand its declarations over and print the answer, and the step from the compiled C# to the Lean model that the proof is about. All of these are tested, not proved. The proof is about `accepted` only: `rejected` and `declined` say why Largo doesn't accept a file, and nothing is proved about them.

**It is not the kernel of Diesis.** That is a different program in `src/`, and nothing here says anything about it. It is no second opinion on con-leche either: the rules are con-leche's own.

## Whose work is what

| from con-leche (Apache-2.0, revision `ee811ae`) | ours |
|---|---|
| the rules, in two forms: its check of a declaration, more than 1,200 functions in Lean, and its list of single steps such as "an application of a lambda reduces like this" | the check as 160,367 numbers, compared with the functions by Lean's kernel, and the steps as methods in C#, each one proved |
| the proof that this check and these steps accept no contradiction | the C# machine that runs the numbers and makes the steps, about 3,200 lines, and the Lean proof about its compiled code |
| the basic declarations in `prelude.trees` | the reader, the order of the declarations, and the search that finds the steps |

**The search needs no trust.** It works like an ordinary checker, but all it can do is to ask the machine for one step after the other. The machine looks at each step and refuses a wrong one. If the search finds no way, the numbers check the declaration alone. The order needs no trust either: at the end each declaration that was read must be stored. [How it works](DETAILS.md#how-it-works)

## What you trust

1. **The step from compiled C# to Lean.** [`diesis --model`](../docs/compiled-code.md#what-you-trust) reads the compiled methods and writes down what they do. It is a program of ours, and this is the largest gap. Wrong models of other methods were found and repaired in 2026. [None of the patterns behind them](DETAILS.md#wrong-models-that-were-found-and-this-machine) is in this machine. The models of .NET's own classes are written by hand.
   **One condition stands outside of the theorem:** no number that is made by a shift, or from bytes, has more than 2,147,483,584 bits. The machine makes none from bytes, and it looks at the sizes before each shift, so whoever calls it has nothing to do. That is [explained](DETAILS.md#one-condition-without-a-proof), not proved.
2. **The reader.** [ExportFile.cs](Diesis.Largo.Checker/ExportFile.cs) reads the file, [LineReader.cs](Diesis.Largo.Checker/LineReader.cs) most of its lines, and [Trees.cs](Diesis.Largo.Checker/Trees.cs) builds the values that the machine gets. With `--trees`, [TreeFile.cs](Diesis.Largo.Checker/TreeFile.cs) takes the place of the first two. A few lines of [Checker.cs](Diesis.Largo.Checker/Checker.cs) and [Program.cs](Diesis.Largo.Checker/Program.cs) hand the values over and print the answer.
3. **The C# compiler, .NET and the hardware.**
4. **Set theory:** like con-leche's own theorem, ours assumes a model of set theory with an endless chain of universes. Lean's axioms in the proof are the three usual ones.
5. **How the machine is used:** one thread, no reflection, no number of more than 2,147,483,584 bits handed in, and nothing accepted after it has thrown. The checker here does that. [All conditions](DETAILS.md#what-is-trusted)

## Try it

```bash
dotnet run -c Release --project proving/largo/Diesis.Largo.Checker -- FILE.ndjson
```

It reads what [lean4export](https://github.com/leanprover/lean4export) writes, and says `accepted`, `rejected` or `declined` (exit status 0, 1 or 2). Nothing is decided by the clock. `--why` tells how many declarations the steps were enough for.

## Repeat the proof

```bash
bash proving/largo/check.sh check
```

This makes the model of the compiled machine again, compares it with [Compiled.lean](Proofs/Compiled.lean), and lets Lean check everything. It needs the .NET SDK, elan and git, and about a quarter of an hour on four processors, much of it for con-leche's own proofs. Lean gets con-leche from GitHub. The theorem is `Allegro.accepted_is_stored` in [Stored.lean](Proofs/Stored.lean).

Other checkers than Lean have read the proof, too. On 1 January 2027 we wrote out its three theorems with everything that they rest on, 536 MB, and [Diesis](../../README.md), con-leche and
[nanoda](https://github.com/ammkrn/nanoda_lib) accepted all of it, nanoda with no other axioms than `propext`, `Classical.choice` and `Quot.sound`.
[One command](../../CONTRIBUTING.md#before-an-entry-goes-to-the-lean-kernel-arena) does that again before each entry in the Arena.

## Numbers

Measured on 31 December 2026. The files are the 514 tests that the [Lean Kernel Arena](https://arena.lean-lang.org) had on 27 December and 50 more that were offered to it. The checker ran with one thread, on a computer that was overloaded with other work. The 557 small tests had the Arena's limits as seconds of processor time, or 100 s where it has none, and 14.5 GiB for the objects of .NET. Six of them first took longer than that by the clock, and not when they ran alone. The 7 large files had 16 GiB for the whole process, and we compared their times with the Arena's limits afterwards. The small ones ran with the checker of commit cc086c30, the last one that changed it, and the large ones with earlier ones of the same day: Mathlib with 64fabe85, the others with d34bf5c3. [What changed after them](DETAILS.md#what-it-accepts)

| | |
|---|---|
| right | 551 of 564 |
| wrong | 0 |
| declined | 13 |
| out of time | 0 |
| Mathlib, 820,355 declarations | accepted in 1,923 s by the clock and 1,898 s of processor time, with 12.1 GiB; limit 4,120 s |

The 13 declined files are `cedar` and 12 tests with a changed basic library. con-leche declines them as well. [All numbers, and why files are declined](DETAILS.md#what-it-accepts)
