# LeanSharp

Planning repository for an independent Lean proof kernel in C#, and the first conformance map of the
Lean kernel ecosystem.

## Read this first

**[`CSHARP-KERNEL-PLAN.md`](CSHARP-KERNEL-PLAN.md) is the live plan.**

| Document | What it is | Status |
|---|---|---|
| [`CSHARP-KERNEL-PLAN.md`](CSHARP-KERNEL-PLAN.md) | C# kernel + cross-kernel conformance programme | **Live** |
| [`docs/conformance-protocol.md`](docs/conformance-protocol.md) | KCP wire protocol, conformance ladder, disagreement taxonomy, disclosure policy | **Live** |
| [`docs/csharp-kernel-design.md`](docs/csharp-kernel-design.md) | Arena representation, GC strategy, parallel checking, TCB accounting, verification tooling | **Live** |
| [`docs/kernel-spec.md`](docs/kernel-spec.md) | Language-independent theory: universes, defeq, inductives, quotients, export format | **Live** |
| [`PLAN.md`](PLAN.md) | Original plan for a *full proof assistant* — kernel through tactics — in TypeScript | **Superseded for the kernel.** Layers 2–7 (parser, elaborator, tactics, library, tooling) remain the reference and are language-independent |
| [`docs/roadmap.md`](docs/roadmap.md) | Milestones for the full proof-assistant build | Paired with `PLAN.md` |

## The thesis

> Typechecking in Lean is undecidable, so every kernel is a *sound underapproximation* of the
> declarative judgment, and each one underapproximates differently. Several independent kernels now
> exist. Nobody has mapped how they differ, or measured by how much.

The kernel is the vehicle. The conformance map and the query corpus are the contribution.

## Why that question is live

- Independent Lean kernels have **documented disagreements** — including one *theoretical* divergence
  where trepplein does complete `imax` case-splitting and Lean's normalization is deliberately
  incomplete.
- Carneiro's own assessment of the checkers: they *"are not actually that well tested against things
  other than `mathlib.txt`."*
- Checking Mathlib tests ~10⁵ composite verdicts. It does not test `IsDefEq`, `Whnf` or recursor
  generation at the ~10⁸ call sites where a fast path meant the slow path never ran.

## Why C#

The existing kernels occupy four runtimes. **.NET is absent**, and implementation diversity — not
trusted-base minimality — is where the assurance from an independent kernel actually comes from.

| Kernel | Language | Runtime | Role |
|---|---|---|---|
| Lean C++ kernel | C++ | native | Reference / de facto arbiter |
| Lean4Lean | Lean | Lean RTS | Independent, partially verified, 20–50% slower, checks Mathlib. Primary trace source |
| trepplein | Scala | JVM | Independent |
| nanoda | Rust | native | Independent |
| **LeanSharp** | **C#** | **.NET** | **This project — a runtime nobody has used** |
| LeanSharp.Ref | C# | .NET | Deliberately naive cross-check for optimization bugs |

`lean4checker` is deliberately **not** on this list: it re-runs Lean's own kernel, so it is a tamper
check, not an independent implementation.

A new runtime brings different GC behavior, different codegen, different integer semantics, and a
different author community reading the same under-specified format — a new *class* of latent bug for
the map to find. Trepplein on the JVM is the precedent for a managed-runtime kernel being taken
seriously.

## Status

**M2, mostly complete.** The kernel checks **2,987 of 3,269** declarations from Lean core, generates
recursors identical to Lean's on **188 of 193** inductives, agrees with Lean on **193 of 193** K
flags, and agrees with a naive cross-check kernel on everything it admits.

See [`docs/m2-status.md`](docs/m2-status.md) for the measured state and the two open problems —
nested inductives, and a small set of arithmetic roots — each with its diagnosis. The first
revision and its measured gate are in [`docs/m0-plan.md`](docs/m0-plan.md).

Coverage is the least important figure there: a kernel that checked an entire library while
accepting `Type : Type` would be worthless. The soundness evidence is separate and is described
in that document.
