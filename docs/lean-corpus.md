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

**Both corpora now check completely, with stock defaults and no environment overrides:**

| | `Init` | `Lean` |
|---|---|---|
| checked | **57,351** | **160,562** |
| failed | **0** | **0** |
| budget exceeded | **0** | **0** |
| exit code | **0** | **0** |

Getting there took four separate limits, each of which had to be attributed by measurement
because all four report identically as *"exceeded their fuel"*. In order: the numeral guard had to
**decline rather than raise** (F-004), the successor-run guard likewise, `MaxWhnfDepth` was
**binding rather than guarding** at 65,536, and `MaxTraverseStepsPerDeclaration` was a billion when
one declaration legitimately needs 3.3 billion. Twelve times the fuel changed nothing, twice.

The historical numbers below are kept because the path is the useful part.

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

### Mutual inductives were the dominant defect — 594 of them were one condition

The first run failed 892 declarations. 816 were explicit cascades, and the roots were a handful of
families:

```
816  depends on a declaration that failed earlier (cascade)
 76  other
     Lean.Meta.Grind.Arith.CommRing.EqCnstr.sugar  #46143 is not a single-constructor
                                                    type and has no projections
```

`EqCnstr` is **0 params, 0 indices, 1 constructor, 4 fields** — a textbook structure — and is
mutually recursive with `EqCnstrProof`, so the block went down the trusted path. That path then
registered a structure only under:

```csharp
if (types.Length == 1 && ctors.Length == 1 && types[0].NumIndices == 0)
```

which reads as "one constructor" and means "the whole family is a single type". **Being a
structure is a property of a type, not of the block it was declared in.** `Init` has exactly one
trusted family and it is one type, so the two conditions coincide there and nothing distinguished
them. Registering per member instead:

| | before | after |
|---|---|---|
| Checked | 159,638 | **160,232** |
| Failed | 892 | **296** |

**594 declarations, one condition.** Every remaining failure is a pure cascade — the `other`
bucket is now empty — and they all descend from the 34 declarations that exhaust their fuel
(`Std.Time.*.Offset.*` and `Std.Tactic.BVDecide.blastUdiv/blastUmod`). So **no remaining failure
on this corpus is a rule defect**; what is left is the budget boundary, which is
[F-003](conformance-protocol.md)/[F-004](conformance-protocol.md)/F-005 territory and honestly
reported.

This does not close [#22](../README.md). 45 families are still admitted on the exporter's word,
their recursors are not generated and nested positivity is not verified — every one of them still
appears in the axiom closure of anything that uses it. What it does is remove the part of #22 that
was costing declarations, and leave the part that costs *trust*.

### And #22 is misnamed: the blocker is nesting, not mutual recursion

The 45 were one number, and the trusted path is taken for three independent reasons that are not
the same work. Split out:

| | | |
|---|---|---|
| **35** | **nested** | `Lean.Syntax`, `Lean.IR.IRType`, `Lean.PersistentHashMap.Node`, `Lean.Meta.DiscrTree.Trie` |
| 7 | mutual, no nesting | `Lean.Meta.Grind.Arith.Linear.EqCnstr` (7 types), `RingIneqCnstr` (2) |
| 3 | both | `Lean.Meta.Grind.Arith.Cutsat.EqCnstr` (12 types), `Lean.Compiler.LCNF.Alt` (4) |

**Nesting is 78% of it.** "Implement real mutual inductive support" would move 7 families of 45.

That does not make mutual support the wrong thing to build first — compiling a nested declaration
to auxiliary types *produces a mutual block*, so mutual generation is the prerequisite either way.
It makes the ordering a means rather than the goal, and it means the honest progress metric for
that work is families-still-trusted, not whether mutual is "done".

### 106 recursor differences, and none of them is a disagreement

Every one of the 106 is **definitionally equal** to Lean's, and so are all 22 on `Init`. The
breakdown is a handful of fold/unfold pairs and binder annotations — see
[F-001](conformance-protocol.md#f-001--recursor-parameter-domains-are-not-reproducible-from-the-export),
which predicted exactly this and now has the measurement.

The five binder-annotation cases are the honest remainder: annotations do not affect definitional
equality, so `IsDefEq` cannot see them and reports equal whatever they are. Those are unexamined.

## What this does not settle

This is not Mathlib. `Lean` is the compiler's own frontend, so it is heavy on monad transformers,
elaborator state and tactic infrastructure. Mathlib is heavy on algebraic hierarchies and long
instance chains, which stress different parts of the kernel — particularly lazy delta, which is
where [F-004](conformance-protocol.md#f-004--the-normalize-both-sides-fallback-buys-5928-declarations-and-costs-4)
lives. Both corpora are worth having and neither substitutes for the other.
