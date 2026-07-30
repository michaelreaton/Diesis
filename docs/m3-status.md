# M3 status — scale

Measured against **all of `Init`**, 57,977 declarations exported by `lean4export` 3.1.0 from
`leanprover/lean4:v4.33.0-rc1`. `Init.Core`, the M2 corpus, is 3,268 of them.

```
Checked     57,335   definitions, theorems and opaques verified
Assumed         19   axioms, quotients, and inductive machinery
Failed          12   all cascade, from the four below
Budget           4   exceeded their fuel
Depth           93   deepest IsDefEq nesting, against a limit of 100,000
Total       57,370   in 484.3s (118/s)

Inductives     614   checked (mutual or nested, still assumed: 1)
Recursors      592   of 614 generated identically to Lean's own
K flags        614   of 614 agree with Lean's
Tests          106
```

Reproduce with:

```bash
dotnet run -c Release --project bench/LeanSharp.Bench -- --check-export <export.ndjson>
```

---

## What scale was for

The M2 result — every declaration in `Init.Core`, zero failures — was a coverage result for
one module, and the document recording it said so. M3 tested whether it generalized.

It did not, and that is the point. A 17× larger corpus found **three defects that 3,268
declarations could not**, one of them unsound:

| Defect | Visible at 3,268? | Cost at 57,977 |
|---|---|---|
| Large elimination admitted a field buried inside an index | no | 19,706 cascaded failures |
| `Env.AxiomClosure` quadratic in library size | no | most of the runtime, ~12 GB peak |
| String literals never expanded to constructors | no | 2,813 cascaded failures |

The first is [F-002](conformance-protocol.md#f-002--large-elimination-admitted-a-field-buried-inside-an-index)
and is the one worth reading: a proposition may eliminate into any universe when every non-proof
field is pinned down by the indices, and this kernel tested whether the field *occurred inside*
an index rather than *was* one. Lean core's `Int.NonNeg` is the case, `Int.ofNat` is injective,
and so nothing false was derivable from it — which is exactly why it survived a full clean run
of the smaller corpus.

That is the argument in [§7 of the protocol](conformance-protocol.md) made concrete. Checking a
library exercises composite verdicts; a rule that is wrong only on shapes the library does not
contain is not tested by checking it.

---

## The method that worked, again

Four hypotheses about which rule was missing were wrong in M2. Three more were wrong in M3.
Every defect was found by building a diagnostic instead.

M3 added two, and they paid for themselves immediately:

- **`--show`** prints what the export says about named constants without checking anything.
  Reading a declaration costs the five seconds of a parse.
- **An early exit on `LEANSHARP_TRACE`**, since nothing after the traced declaration can inform
  it. A thirteen-minute diagnostic loop became a ten-second one.

The string-literal defect is the case study. Lean 4.33 changed `String` from a list of
characters to a byte array with a UTF-8 validity proof, so `String.toByteArray` became a
*projection* that a kernel must reduce on literals. The constructor application cannot be
built directly — its second field is a proof, and its first bottoms out through `ByteArray`,
`Array` and `UInt8` into `Fin.mk`, which needs a proof too. `String.ofList` is the bridge, and
it is in `Init.Prelude`.

The first attempt used `String.mk`, which has the same type and is equally correct, and is a
later alias — so it was **absent from the environment** exactly when the theorems needing it
were checked. A kernel rule may not depend on a library constant having been declared yet. That
distinction is invisible to reasoning and obvious to a diagnostic that prints the environment.

---

## What is checked, and what is not

**Checked.** Everything M2 checked, over 17× the corpus: inductive telescopes, constructor
prefixes and conclusions, strict positivity, universe bounds, subsingleton elimination,
recursor generation compared against Lean's own, and definitional equality with beta, zeta,
delta, iota, projections, quotients, literal acceleration, structure eta, unit-like structures,
K-like reduction and proof irrelevance. Every declaration's axiom closure.

**Trusted, and reported as such.** One nested family, `Lean.Syntax`. Its recursors are taken
from the export rather than generated, and nested positivity is not verified. Every constant
admitted this way appears in the axiom closure of anything that uses it.

---

## Remaining work

### The four that ran out of fuel

Four declarations exhaust their reduction budget and are reported **exhausted**, not rejected —
the distinction the [four-valued answer](conformance-protocol.md#1-the-four-valued-answer)
exists for. They do not enter the environment, so the twelve remaining failures are all
downstream of them.

```
_private.Init.Data.Range.Polymorphic.SInt.0.Int32.instRxcHasSize_eq
_private.Init.Data.Range.Polymorphic.SInt.0.Int64.instRxcHasSize_eq
_private.Init.Data.Range.Polymorphic.SInt.0.Int32.instRxiHasSize_eq
_private.Init.Data.Range.Polymorphic.SInt.0.Int64.instRxiHasSize_eq
```

All four are the size of a polymorphic range over `Int32` or `Int64` — that is, over 2³² or 2⁶⁴
elements. The budget is 50 million reduction steps, which is not a number a well-behaved proof
approaches, so something is being reduced element by element rather than computed.

Raising the budget to find out which — expensive, or wrong — did not produce a slower run. It
produced a stack overflow, and that turned out to be the more important finding:
[F-003](conformance-protocol.md#f-003--a-step-budget-is-not-a-depth-budget-and-exhausted-can-be-a-lucky-crash).
`TryFoldNatLit` collapsed a `Nat.succ` chain with one recursive call per successor, so folding a
unary numeral cost a stack frame per unit of its value. It is a loop now; the same input reports
EXHAUSTED instead of removing the process, and the whole corpus got 32% faster because the fold
is on a hot path.

The four still exhaust their budget. What is now measured about the cause:

```
Unary     980,005   longest Nat.succ chain folded, producer is a App
  while checking _private.Init.Data.Range.Polymorphic.SInt.0.Int32.instRxiHasSize_eq
```

- The chain reaches **980,005 successors**, so this is genuinely unary reduction and not merely
  an expensive proof.
- It is provoked by one of the four already reported, which is the useful half: the pathology is
  **confined to them** rather than lurking under declarations that happened to stay cheap.
- The thing producing successors is `Nat.add`'s `Nat.rec`/`Nat.below` structural form applied to
  the literal 2147482624 — that is 2³¹ less the 1024 successors already walked.

The cause is [F-004](conformance-protocol.md#f-004--the-normalize-both-sides-fallback-buys-5928-declarations-and-costs-4).
The kernel is normalizing `Nat.add 2147483648 (BitVec.toNat 32 (Int32.toBitVec f))` for a free
`f`. Literal acceleration needs **both** arguments to be numerals, so it cannot fire, and the
definition unfolds into structural recursion that iota walks one successor at a time.

Disabling the normalize-both-sides fallback removes all four — and loses 5,928 other
declarations. Both numbers are measured, the trade-off is real, and the repair is left open
rather than guessed at, for the reasons recorded in F-004.

`TypeChecker.FuelPerDeclaration` is settable and the driver reads `LEANSHARP_FUEL`, so the
question stays measurable rather than arguable. Raising it is not the answer: at 2×10⁹ the run
reached a 12.5 GB working set without resolving anything, which is [task #24](#memory) arriving
early.

### 22 recursor differences

Up from five at `Init.Core`. Four are [F-001](conformance-protocol.md#9-findings). The rest
include a **universe** mismatch shape that did not occur in the smaller corpus and is
uncharacterized.

### Memory

**Fixed.** Each declaration's reduction debris is discarded once its verdict is known. Measured
over all of `Init`, every verdict identical:

| | before | after |
|---|---|---|
| Arena nodes | 343,663,556 | **6,372,343** |
| Growth over loaded | 55.0× | **0.04×** |
| Peak working set | 10,697 MB | **1,514 MB** |
| Wall clock | 456.6s | 498.2s |

98% of the arena had been intermediate terms from whnf and defeq that were garbage the moment
their declaration was accepted, kept alive because the arena is append-only and globally
hash-consed. `Init.Core` showed the same shape at 8.6×, small enough to have gone unnoticed.

*An earlier revision of this document said peak memory was "roughly 2 GB" after the axiom-closure
fix. That was a mid-run sample mistaken for a peak. The measured figure was 10.7 GB.*

### What made it delicate

Hash-consing is load-bearing — physical equality *is* the alpha-equality test — so scratch nodes
cannot skip interning, and the intern table is open-addressed with linear probing, whose one weak
operation is deleting a scattered subset. Blanking a slot orphans every entry that probed past
it, after which the arena mints a second node for a term it already holds and physical equality
silently stops being alpha-equality. Deletion is Knuth 6.4 algorithm R.

Two further things were learned by measurement rather than review, both of them mistakes:

- **A retained `ExprId` does not dangle; it aliases.** Rolled-back ids are handed out again, so a
  surviving reference points at a *different* term. The first run with rollback enabled died on
  the arena's bounds check because the kernel's own unary-chain diagnostic held one — a
  hazard documented on `RollbackTo` one commit earlier. `TypeCheckException` held two more.
- **Debris is concentrated in the declarations that do not finish.** Exempting failures to
  protect their diagnostics sounded free at twelve failures in 57,370, and cost almost the entire
  saving: the four that exhaust their fuel had produced 231 million of 237 million surviving
  nodes. A declaration that runs out of room is by definition the one that made the most garbage.

Rollback is on by default and off automatically under `LEANSHARP_TRACE`, which needs the failing
terms kept. The two modes answer different questions.

Mathlib is roughly another order of magnitude. At 0.04× growth that is now a question about the
size of the export rather than about the checker.

### The JIT/NativeAOT differential — done, and not what was expected

M3 asks that "JIT and NativeAOT builds agree". They do. Over all of `Init`, **every verdict line
is identical** — declarations checked, assumed, failed, exhausted, `IsDefEq` depth, arena node
counts, the longest unary chain, all 614 inductives, all 592 matching recursors and all 614 K
flags. Reproduce with [`scripts/aot-differential.ps1`](../scripts/aot-differential.ps1), which
compares only verdict lines and reports wall clock and working set side by side rather than
diffing them.

That is the result the criterion asked for. The performance result is the interesting one, because
it reverses depending on corpus size:

| | JIT | NativeAOT |
|---|---|---|
| `Init.Core` (3,268 declarations) | 3,584/s | **9,401/s** |
| `Init` (57,370 declarations) | **115/s, 498.2s** | 57/s, 1012.7s |
| `Init` peak working set | **1,514 MB** | 2,924 MB |

On a sub-second workload the native build wins by 2.6× because it does not pay for startup or JIT
warmup. On an eight-minute one it loses by 2×, and uses twice the memory for an arena that is
node-for-node identical.

The likely cause of the throughput reversal is that the JIT has tiered compilation and dynamic
PGO and ILC does not: the kernel's hot loops are `Whnf`, `IsDefEq` and the intern probe, executed
on the order of 10⁸ times, exactly where re-optimizing from real profile data pays. The memory
gap is not explained — the logical footprint is identical, so it is runtime retention rather than
anything the kernel allocated. **Both are hypotheses.** What is measured is the table.

Practical reading: publish native for startup-dominated use — a single-file check in CI, a
one-declaration query — and run on the JIT for a library. This is precisely the kind of
runtime-level difference the project exists to surface, and it is the first one found that costs
nothing in correctness.

### Speed against Lean's own kernel — measured, and the gate is missed

The plan asks for **≤1.5× the C++ kernel single-threaded**. Measured against
`leanchecker --fresh Init`, which replays every constant through Lean's kernel, we are **roughly
9×** (median 498s against 53s; both spreads are wide, see
[`performance.md`](performance.md)).

Where that time goes is **largely unidentified**. The run allocates 156 GB against an arena that
retains 130 MB, and four plausible explanations for it — server-versus-workstation GC, `SpineOf`
list growth, and two `BigInteger` hot paths — were each implemented and each measured as no
change. Large unary `Nat` reduction is clearly part of the cost, but it is not confined to the
four exhausted declarations: at least 226 more legitimately walk over ten million successors and
finish inside budget. The next step is a profiler rather than another hypothesis.

Scaling is the deeper problem: Lean goes ~1s → 53s between `Init.Core` and `Init`, we go 0.6s →
498s. We are nominally *faster* on the small corpus, where `leanchecker` is startup-dominated.
Whether anything besides those four is superlinear is not established.

### Throughput

80 declarations per second, against 3,600 on `Init.Core`. Some of that is real — `Init`'s
declarations are larger — and some is not yet accounted for. The M3 targets are stated against
the C++ kernel and have not been measured.

---

## What this status is not

57,335 checked is still a coverage result, not a soundness claim, and M3's own headline finding
is the reason to distrust it: this kernel checked 3,249 declarations with an unsound
elimination rule and reported nothing wrong.

The soundness evidence is separate and none of it is a percentage — the unsoundness corpus is
rejected check by check with the specific check named, a second kernel written without any of
the optimizations agrees on everything it can express, every generated recursor and every K flag
is compared against Lean's, and `Level.Leq` is checked against a brute-force semantic model.
