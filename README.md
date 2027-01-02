<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/banner-dark.svg">
  <img alt="Diesis. QED, PDQ. Prove your C# code right for every input." src="docs/images/banner-light.svg" width="816">
</picture>

[![NuGet](docs/images/badge-nuget.svg)](https://www.nuget.org/packages/Diesis)
[![CI](https://github.com/michaelreaton/Diesis/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/michaelreaton/Diesis/actions/workflows/ci.yml)
[![Lean 4.33.1 to 4.38](docs/images/badge-lean.svg)](docs/lean-versions.md)
[![Licence: Apache-2.0](docs/images/badge-licence.svg)](LICENSE)
[![AI and agents welcome](docs/images/badge-agents.svg)](#ai-is-welcome-here)
[![Sponsor Diesis](docs/images/badge-sponsor.svg)](https://github.com/sponsors/michaelreaton)

**[Proof Driven Development](#proof-driven-development)** ·
**[Prove a C# method](#prove-a-c-method)** ·
**[Bugs it found](#bugs-found-with-diesis)** ·
**[Progress](#what-it-can-read)** ·
**[Check a Lean project](#check-a-lean-project)** ·
**[Speed](#speed)** ·
**[What it does not tell you](#what-it-does-not-tell-you)** ·
**[Documentation](#documentation)** ·
**[Discussions](https://github.com/michaelreaton/Diesis/discussions)**

</div>

```sh
dotnet tool install --global Diesis    # needs the .NET 11 SDK
```

A test tries some inputs. A proof is about all of them, and `dotnet test` checks it against the compiled
method it has loaded. This method rounds to five cents, and its test tried two billion amounts and passed.
Diesis finds an amount for which it is wrong, and proves it right for every amount from -2,147,483,645 on:

<p align="center">
  <img src="docs/demo-csharp.svg" width="816" alt="A C# method that rounds to five cents. Its test tries two billion amounts and passes. Diesis answers that it is wrong for int.MinValue, and proves it right for every amount from -2147483645 on.">
</p>

<p align="center"><sub>The output of a real run (<a href="proving/scripts/record-demo.py">script</a>)</sub></p>

Diesis is two things in one tool: **a prover for C# methods**, and the **independent proof checker for
[Lean 4](https://lean-lang.org/)** that it stands on, which checks all of Mathlib in 14 seconds.

> [!IMPORTANT]
> Please update to 2.3.0. Some models of C# methods in all versions before it [did not say what .NET does](docs/changes.md#changes-in-230). Versions 2.0.0 to 2.1.1 can also accept a proof of `False` from a
> large file made for it, [when several workers check it](docs/changes.md#changes-in-220). Versions before 1.7.4 accept [other invalid files made by hand](docs/changes.md#changes-in-171).

<a id="proof-driven-development"></a>

## Proof Driven Development, for the C# you already have

**Red, green, QED.** In Test Driven Development you write an example, see it fail, and make it pass. In Proof Driven
Development you write a rule, a machine looks for an input that breaks it, and you are done when there is a proof
for every input that the rule allows.

| | With tests | With proofs |
|---|---|---|
| **Say what is right** | An example: 12 cents become 10 | A rule, in C#: every amount goes to the nearest five cents |
| **Red** | The example fails | Diesis names an amount that breaks the rule: `int.MinValue` |
| **Green** | The examples pass | You repair the code, or say from which amount on the rule holds. Then there is a proof for all of them |
| **Change it later** | Run the examples again | The proof counts only for the compiled code that it was made for, and `dotnet test` notices the change |

The Diesis way of doing it has four rules:

1. **Start with one method.** Your language, your project and `dotnet test` stay as they are. Nothing is rewritten.
2. **Prove what runs.** Diesis reads the compiled method, not its source, and `dotnet test` compares the proof with the
   method that it has loaded.
3. **Take nobody's word.** You or an AI agent may write the code, the rule and the proof. A kernel checks the proof, and so does a
   second one that shares no code with it, when it can finish in time. A person reads the rule.
4. **A test leaves last.** Diesis reads which methods of yours an old test calls. The test stays until a proof speaks about each of
   them, or you say that one is only a helper. [It cannot see every call](proving/docs/compiled-code.md#from-an-old-test-to-a-proof-with-one-command).

A proof of the wrong rule proves the wrong thing, so read the rule as you would read a test. And Diesis cannot read
most methods of a large program yet. It says which, and [we count how far we are](#what-it-can-read).

<sub>The name is not ours. Ben Goodspeed [used it in 2015](https://arxiv.org/abs/1512.02102) for programs with dependent types, and
Microsoft Research [described it for Rust](https://www.microsoft.com/en-us/research/blog/formally-verifying-agent-written-full-stack-web-apps-with-pdd-kit/)
in November 2026. This is our way of doing it in C#.</sub>

<a id="is-your-c-method-right-for-every-input"></a>

## Prove a C# method

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/how-it-works-dark.svg">
  <img alt="From your compiled C# to a model and a proof in Lean, checked by two kernels, and compared by dotnet test with the code it has loaded." src="docs/images/how-it-works-light.svg" width="816">
</picture>

<br>

**1. Ask.** Name a method that returns `true` when all is well. Diesis reads the *compiled* code, looks for a
value that breaks it, and if there is none, tries to prove it.

```sh
dotnet add Cash.Tests package Diesis.Proving
diesis --propose Cash.Tests.dll Cash.Tests.RoundingTests.IsNearest \
    --given "-2147483645 <= cents" --out Cash.Tests/Proofs
```

**2. Paste.** `diesis --prove Cash.Tests/Proofs` checks the proof and prints a test:

```csharp
[Fact]
public void IsNearest_holds() => Proofs.Verify(new CodeClaim
{
    Theorem = "IsNearest_holds",
    States = "∀ (cents : BitVec 32), -2147483645 ≤ cents.toInt → …",
    AboutTypes = [typeof(Cash.Tests.RoundingTests)],
    Otherwise = _ => Every_amount_is_rounded_to_the_nearest_five_cents(),
    …
});
```

**3. Run `dotnet test`,** as ever. When somebody changes the method, the proof no longer counts: the old test
runs, with a warning, and on a build server the test fails until the new code is proved. Whoever runs the
tests needs no Lean.

### ➜ [Your first proof](proving/docs/first-proof.md), step by step

Would you rather not set anything up? [diesis.dev](https://diesis.dev) runs Diesis for you, as a paid service.
What is in this repository stays free and complete, under Apache-2.0.

<a id="what-it-can-read"></a>

### What it can read

Before Diesis can prove anything about a method, it needs a *model* of it: what the compiled code does, written in Lean.
We want one for all C# code that has a definite meaning. This is how far we are, in 99 public .NET libraries:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/progress-dark.svg">
  <img alt="Methods with a model, of 202,185 in 99 public .NET libraries. Version 2.0.0: 30,648, 15 %. Version 2.1.1: 39,636, 20 %. Version 2.2.0: 47,873, 24 %. Version 2.3.0: 48,030, 24 %." src="docs/images/progress-light.svg" width="816">
</picture>

**[The progress report](proving/docs/progress.md)** has the count for each library, what stops the other methods, and what comes next. We count again for
each release.

| | What has a model |
|---|---|
| **Numbers** | Integers of every size, `BigInteger`, `decimal` digit by digit, enums and flags, counts of bits. Of `double`, which calculations are made, not how near the result is |
| **Texts and memory** | `string` and its characters, `Span<T>`, `Memory<T>`, `stackalloc`, `BinaryPrimitives` |
| **Collections** | Arrays, `List<T>`, LINQ over both and over a `string`, a dictionary that is written to by key |
| **Your own types** | Classes, structs, records, generic types, interfaces in generic code, and null where C# writes a `?` |
| **The way through** | Loops, recursion, `try` with `catch` and `finally`, your own exceptions |

[The guide](proving/docs/compiled-code.md) says what is covered of each, and what is not.

**It does not work for** most methods of a large program: nothing with files, a network, a database, the clock or threads,
and no text that depends on the culture. Diesis then says by name what it cannot read, and the test stays a test.

**Why believe a model?** The step from compiled C# to Lean is tested, not proved. So we run each kind of method in .NET and in
its model and compare the answers, and we let AI models of other makers write methods that try to break it. That is how most of
the wrong models of 2.0.0 were found. A method whose model is not known to be right gets none.

<details>
<summary><b>What such a proof says, and what not</b></summary>
<br>

- It covers the claim as it is written, about the compiled code of this method and what it calls. Whether the
  claim is what you mean, only you can say.
- The translation from compiled code to Lean is ours. It is
  [tested and not proved](proving/docs/compiled-code.md#what-you-trust).
- It does not look at the lines around the call. Keep [a cheap test](proving/docs/compiled-code.md#how-it-works)
  of these. In a trial on a real program the first proofs missed planted faults there, and with such a test
  they missed none that the old tests had found.
- By itself Diesis proves claims about arithmetic and bits, and
  [some about loops](proving/docs/compiled-code.md#from-an-old-test-to-a-proof-with-one-command), such as that
  a calculation never looks ahead in its input. For other loops, you or an AI agent have to write the proof.
- A short test runs faster than any proof.

</details>

<a id="bugs-found-with-diesis"></a>

### Bugs found with Diesis

We wrote down what methods of public .NET libraries should do, going by their names, and asked `diesis --propose`. For these
eight libraries it answered NO by itself, with an input for which the method is wrong, and .NET then gave the same wrong answer:

| Library | What happens |
|---|---|
| DNTPersianUtils.Core | [The next Tuesday, or any other day, is always a Saturday](https://github.com/VahidN/DNTPersianUtils.Core/issues/120) |
| moment.net | [Adding five business days to a Saturday or Sunday gives a day on a weekend](https://github.com/bolorundurowb/moment.net/issues/34) |
| DateTimeExtensions | [Rounding up moves a time that is already round](https://github.com/joaomatossilva/DateTimeExtensions/issues/296) |
| Exceptionless.DateTimeExtensions | [The same, in another library](https://github.com/exceptionless/Exceptionless.DateTimeExtensions/issues/184) |
| Horseshoe.NET | [An age is one year too low on the birthday itself](https://github.com/route595/Horseshoe.NET/issues/1) |
| Orbital7.Extensions | [The closest weekday is never found, and rounding up to a quarter of an hour can go back in time](https://github.com/orbital7/orbital7.extensions/issues/3) |
| Math.NET Numerics | [A remainder is wrong for large divisors, because a sum overflows](https://github.com/mathnet/mathnet-numerics/issues/1176) |
| essentialMix | [The least common multiple of 1 and 6 is 1, and four more. Diesis found four of the five](https://github.com/asm2025/essentialMix/issues/9) |

These eight were reported on 27 December 2026. DNTPersianUtils.Core and Orbital7.Extensions had a repaired version out the next day, and the
maintainers of Exceptionless.DateTimeExtensions confirmed theirs. Two bugs in the blockchain Neo, which an AI agent saw in the models that
Diesis writes, are repaired as well: Neo merged [both](https://github.com/neo-project/neo/pull/5018)
[repairs](https://github.com/neo-project/neo/pull/5017) within six hours.

**[All 21 reports, and what became of them](proving/docs/bugs-found.md)**, also those that came out of the same search without Diesis. Nine are
repaired so far.

<a id="know-thyself"></a>

### Know thyself: Diesis on its own kernel

The kernel that checks the proofs is C# as well. We want to prove one day that it never accepts a proof of `False`. For that Diesis has to read every one of its methods first, and then
the proofs have to be written. This is how far we are:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/kernel-dark.svg">
  <img alt="Of the 2,632 methods of Diesis's own kernel, 536 have a model in Lean, 20 %, and 7 have a proof about their answers." src="docs/images/kernel-light.svg" width="816">
</picture>

- **Proved so far:** [four small calculations](proving/kernel/README.md) in seven methods, for every input that the kernel can give them. Among them are the keys under which the kernel remembers answers. Every test run compares these
  proofs with the compiled kernel, and Lean's own kernel checks them too, so Diesis is not its own judge.
- **What stops most of the others:** the kernel is written for speed. Several names lead to one piece of memory, and it reads the same bytes in more than one way. We are
  building a kind of model that can say this ([255](https://github.com/michaelreaton/Diesis/issues/255)).
- **What this does not say:** that Diesis is proved correct. It is not, and the proofs are the longer part of the way.
  [Diesis Largo](proving/largo/README.md), our slower checker, does have a proof of consistency.

## Check a Lean project

**Your AI wrote a proof. Is it real?** Lean built it without an error, but that is the word of one program,
and a build does not mention an axiom that slipped in three files away. Diesis checks every step again and
names every axiom your theorem rests on, unfinished proofs (`sorry`) included.

<p align="center">
  <img src="docs/demo.svg" width="816" alt="Lean builds a theorem without a warning. Diesis refuses it and names the axiom it rests on, which stands in another file.">
</p>

<p align="center"><sub>The output of a real run (<a href="scripts/record-demo.py">script</a>). Lean shows the axiom too, if you ask it with <code>#print axioms</code>.</sub></p>

In the folder of a Lean project that is built, there is nothing to set up:

```console
$ diesis
PASS  4 theorems in Demo, Demo.Basic and Demo.Thms: two kernels checked them and all they
rest on, 2,296 declarations. Only Lean's own axioms: Classical.choice, Quot.sound, propext.
```

It refuses to say PASS when a file was edited after the build or a proof is unfinished. It checks
projects of Lean 4.33.1, 4.34.0, 4.34.1, 4.35.0, 4.36.0, 4.37.0, 4.37.1 and 4.38.0-rc1, each by the rules of its version.

<a id="check-every-pull-request"></a>**On every pull request**, with the [GitHub Action](docs/github-action.md), also on the
[Marketplace](https://github.com/marketplace/actions/check-lean-proofs-with-diesis).
A wrong proof, a `sorry` or a new axiom fails the run and is marked at its line:

```yaml
    steps:
      - uses: actions/checkout@v7
      - uses: michaelreaton/Diesis@v2.3.0
```

<a id="give-it-to-an-ai-agent"></a>**From an AI agent** such as Claude Code, through a
[small server](docs/commands.md#give-it-to-an-ai-agent). Once, when a proof is done, is enough:

```sh
claude mcp add diesis -- diesis mcp /path/to/MyProject
```

<a id="use-it-from-a-net-program"></a>**From a .NET program**, with the [`Diesis.Kernel` package](docs/library.md):

```csharp
CheckResult result = ProofChecker.Check("proof.ndjson",
    new CheckOptions { Names = ["my_theorem"] });
```

<a id="what-else-it-can-do"></a>

### More questions it answers

| Question | Command |
|---|---|
| <a id="check-the-project-you-are-in"></a>Does everything in this project hold? | [`diesis`](docs/commands.md#check-the-project-you-are-in) |
| <a id="gate-options"></a>Does this theorem state what I expect, on the axioms I allow? | [`diesis --check-export`](docs/commands.md#gate-options) |
| <a id="compare-two-versions-of-a-library"></a>Do my theorems still mean the same after a change? | [`diesis --compare`](docs/commands.md#compare-two-versions-of-a-library) |
| <a id="check-again-after-an-edit"></a>What has to be checked again after an edit? | [`diesis --changed`](docs/commands.md#check-again-after-an-edit) |
| <a id="find-out-which-proof-to-finish-first"></a>Which unfinished proof should I finish first? | [`diesis --why`](docs/commands.md#find-out-which-proof-to-finish-first) |
| <a id="which-proofs-need-a-definition-to-unfold"></a>Which proofs need a definition to unfold? | [`diesis --seal`](docs/commands.md#which-proofs-need-a-definition-to-unfold) |

## Speed

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/images/mathlib-dark.svg">
  <img alt="Seconds to check all of Mathlib. Lean's kernel with one thread: 649. Diesis: 59 of processor time over eight threads, and 14 on the clock." src="docs/images/mathlib-light.svg" width="816">
</picture>

<a id="lean-kernel-arena-benchmarks"></a><a id="published-mathlib-results"></a><a id="measured-results"></a>

<!-- the Arena: written by scripts/update-reports.py -->
Both are official results of the [Lean Kernel Arena](https://arena.lean-lang.org/) for the same exported file, on
Lean 4.38.0-rc1 and the same type of machine, from runs on different days:
[Diesis 2.3.0](https://github.com/leanprover/lean-kernel-arena/actions/runs/53167043392/job/164645439625) on 1 January 2027,
[Lean's kernel](https://github.com/leanprover/lean-kernel-arena/actions/runs/50504251074/job/155834633679) on 19 December 2026.

In that Arena, **Diesis 2.3.0 placed 5th of 45** on 2 January 2027 and gave the expected verdict on 504 of the 505 tests that have one. It declined one test from a version of Lean newer than 4.38.0-rc1.
The first four have no wrong verdict either and use fewer instructions; by time on the clock, ten other checkers without a wrong verdict are faster.
[The ranking and all figures](docs/arena.md)
<!-- end of the Arena -->

<a id="what-it-tells-you-and-what-it-does-not"></a>

## What it does not tell you

- **Whether a statement says what you meant.** A person has to read it, in C# as in Lean.
- **Whether Diesis itself is right.** Most of the code was [written by AI assistants](#how-this-was-written),
  and nobody who had written a proof kernel before has audited it. One of its shortcuts is
  [proved safe in Lean](proofs/reuse/README.md), in a model of Lean's rules; Diesis as a whole is not proved
  correct. Use it beside Lean's kernel, not in its place.
- **Whether what Lean compiled is what the source says.** In a project folder Diesis compares the files with
  Lake's record of the build. That finds a build that is out of date, and not one that somebody forged.
- **Anything about `unsafe` or `partial` Lean code,** which no proof can use.

<a id="what-it-checks"></a><a id="known-gaps"></a>[What it checks, step by step, and the known gaps](docs/what-it-checks.md)

## Documentation

| | |
|---|---|
| **Prove C#** | [Your first proof](proving/docs/first-proof.md) · [Compiled code and its models](proving/docs/compiled-code.md) · [How much C# it can read](proving/docs/progress.md) · [A calendar proved for every tick](proving/docs/calendar.md) · [Two example projects](proving/example/README.md) |
| **Check Lean** | [All commands](docs/commands.md) · [GitHub Action](docs/github-action.md) · [Lean versions](docs/lean-versions.md) · [The tools on NuGet](docs/nuget.md) |
| **For AI agents** | [llms.txt](llms.txt), to use Diesis · [AGENTS.md](AGENTS.md), to work on it |
| **Build on it** | [.NET library](docs/library.md) · [Build from source](docs/building.md) · [Contributing](CONTRIBUTING.md) · [Changes in each release](docs/changes.md) |
| **Trust it** | [What it checks, and known gaps](docs/what-it-checks.md) · [The second kernel](docs/second.md) · [A proof about reuse](proofs/reuse/README.md) · [How the adversarial tests are written](docs/calibration.md) · [Defects found while scaling](docs/findings.md) |
| **How it works** | [Design](docs/design.md) · [The type theory and the export format](docs/kernel-spec.md) · [Performance](docs/performance.md) · [Tracing the kernel](docs/kernel-tracing.md) |
| **Results** | [Bugs found in other libraries](proving/docs/bugs-found.md) · [Lean Kernel Arena](docs/arena.md) · [Libraries on Lean 4.36.0](docs/results.md) · [How it got faster](docs/history/README.md) |
| **Around it** | [Other checkers and projects](docs/related-projects.md) · [A certificate for one .NET method](docs/dotnet-gate.md), with [an example](examples/dotnet-gate) |

## AI is welcome here

We are very pro AI. Most of Diesis was [written by AI assistants](#how-this-was-written), directed and reviewed by a person.

- **Your agent writes the proof, and you need not take its word.** Two kernels check every step. What is left for
  you is to read the claim. Agents begin with [llms.txt](llms.txt).
- **Pull requests from agents are welcome,** as those from people are, and the bar is the same: a repair comes with a
  test that fails without it. Agents begin with [AGENTS.md](AGENTS.md).
- **Please cross-check with more than one frontier model.** Let one write and another, best from a different maker,
  look for what is wrong. They miss different things.

## Take part

Ask, show what you proved, or suggest something in the [Discussions](https://github.com/michaelreaton/Diesis/discussions). Found a method
that Diesis cannot read, or a right proof that it refuses? [Open an issue](https://github.com/michaelreaton/Diesis/issues/new/choose), and if it
*accepts* something wrong, please [tell us in private](SECURITY.md). To change something yourself, begin with
[CONTRIBUTING.md](CONTRIBUTING.md) and the [good first issues](https://github.com/michaelreaton/Diesis/issues?q=is%3Aissue+is%3Aopen+label%3A%22good+first+issue%22).

<a id="sponsor-the-work"></a>**[Sponsor the work](https://github.com/sponsors/michaelreaton).** Diesis is free for everybody, companies too, under Apache-2.0. If it saved
you a bug, or if you want more C# code to become provable, a sponsorship helps us to go on.

## How this was written

Most of the code, tests and documentation in this repository were written by AI coding assistants
(Anthropic's Claude models throughout, and OpenAI's Codex for part of the August 2026 work),
directed and reviewed by the author. The commit history records part of this in its trailers. The
kernel has not been audited by anyone who has written a proof kernel before. Treat its verdicts
accordingly: the [measurements](docs/arena.md) are the evidence there is.

<a id="build-and-run"></a><a id="relation-to-other-checkers"></a>

## Licence

Apache-2.0. See [LICENSE](LICENSE). Whoever passes on Diesis or parts of it keeps the text of
[NOTICE](NOTICE) with it, as section 4 of the licence asks.

<a id="credit"></a>

### Did Diesis help you find a bug?

Then please name it in your report, advisory or commit, whether a person or an agent writes it. We would be grateful. **It is a request and not a
condition:** the licence does not ask for it, and you may use Diesis for all your work and never mention it. One line is enough:

> Found with [Diesis](https://github.com/michaelreaton/Diesis), which proves what a compiled C# method does, for every input.

It does good beyond the thanks:

- **Your report gets stronger.** With the claim and the command beside that line, the maintainers can see the bug for themselves, and ask again
  when they have repaired it.
- **The next bug is found before it ships.** Whoever reads the line learns that their own code can be checked like this.
- **Diesis gets better.** It is free and made by a small project. People can find it through reports like yours, and their questions show us what it has to learn next.

Please write it only where Diesis did help, and keep to the rules of the project you report to. A security hole is reported in private first, and
the public hears of it when the repair is out. We would love to hear of your find then, in the
[Discussions](https://github.com/michaelreaton/Diesis/discussions).
