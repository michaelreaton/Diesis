# The full `Lean` environment

`Init` was the corpus through M2 and M3. This is the next one up, and it is available with the
installed toolchain — no Mathlib checkout, no multi-gigabyte cache download:

```bash
cd <scratchpad>/lean4export && lake env ./.lake/build/bin/lean4export.exe Lean > lean.ndjson
```

13.5 minutes, 713 MB. `Lean` imports `Init`, so this is a strict superset.

## What it is

| | `Init` | `Lean` | |
|---|---|---|---|
| declarations | 57,977 | **163,396** | 2.8× |
| terms | 6,136,571 | **12,103,699** | 2.0× |
| names | 295,297 | **960,753** | 3.3× |
| export size | 332 MB | **713 MB** | 2.1× |

## Result

```
Checked   159,638   definitions, theorems and opaques verified
Assumed       607   axioms, quotients, and inductive machinery (M2)
Failed        892
Budget         34   exceeded their fuel
Depth         253   deepest IsDefEq nesting (limit 100,000)
Whnf       65,536   deepest Whnf nesting (limit 65,536)
Arena     12,556,286   nodes (12,103,699 loaded, 452,587 created while checking, 0.0×)
Memory      2,493   MB working set
Total     161,171   in 396.1s wall, 390.9s CPU

Inductives checked    2,776   (mutual or nested, still assumed: 45)
Recursors matched     2,670
Recursors differing     106
K flag disagreements      0
```

**Memory did not scale with the corpus.** 2,493 MB against `Init`'s 2,345 MB, for 2.8× the
declarations — because the arena still grows 0.0× past what was loaded, so the footprint is the
size of the export rather than a multiple of the work. This is the property the rollback work
bought, and it is the reason a corpus this size is runnable at all.

**Throughput held.** 407 declarations/second against `Init`'s 359, and CPU scaled at 2.6× for 2.8×
the declarations. Nothing in the checker degrades superlinearly at this size.

**Zero K-flag disagreements across 2,776 inductive families**, up from 614.

## What it found that `Init` could not

### A stack overflow that killed the whole run

The first attempt did not produce a verdict at all: `Whnf`/`WhnfCore`/`TryIota` recursed 179,316
frames deep and the process died. See
[F-005](conformance-protocol.md#f-005--reduction-nests-on-the-machine-stack-and-the-fuel-budget-cannot-see-it).
Fixed, and the fix is what makes the numbers above exist.

The depth limit **binds** on this corpus — 65,536 reached — where on `Init` the deepest nesting is
2,052. So the affected declarations are reported EXHAUSTED rather than checked. That is the sound
answer, not a satisfying one, and the number to watch is `Budget`: 34 here against 4 on `Init`.

### Mutual inductives are the dominant defect, and now they are priced

892 failures, and they are not 892 problems. 816 are explicit cascades — a declaration whose
dependency already failed — and the roots are a handful of families:

```
816  depends on a declaration that failed earlier (cascade)
 76  other
     Lean.Meta.Grind.Arith.CommRing.EqCnstr.sugar  #46143 is not a single-constructor
                                                    type and has no projections
     Lean.Meta.Grind.Arith.CommRing.CommRing.toRing #46292 ...same...
```

`EqCnstr`, `Queue`, `CommRing` and `Struct` in `Lean.Meta.Grind` are **mutually recursive**. The
projection failure is downstream of the family not being admitted as a structure, which is
downstream of [#22](../README.md) — mutual inductives falling to the trusted path.

`Init` contained **one** family this applied to. `Lean` contains **45**, and they cost roughly
**892 declarations**, or 0.55% of the corpus. That is the first time #22 has had a number attached
to it, and it makes mutual inductive support the clear next piece of work rather than a matter of
principle.

### 106 recursor differences, up from 22

Same shapes as before — `kind App vs Const`, `binder annotation Implicit vs InstImplicit` — plus
`kind Const vs App` and `kind App vs ForallE`, which are new. Uncharacterized; conformance-map
material.

## What this does not settle

This is not Mathlib. `Lean` is the compiler's own frontend, so it is heavy on monad transformers,
elaborator state and tactic infrastructure. Mathlib is heavy on algebraic hierarchies and long
instance chains, which stress different parts of the kernel — particularly lazy delta, which is
where [F-004](conformance-protocol.md#f-004--the-normalize-both-sides-fallback-buys-5928-declarations-and-costs-4)
lives. Both corpora are worth having and neither substitutes for the other.
