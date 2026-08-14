# KCP — the Kernel Conformance Protocol

The point of this document: make "do these kernels agree?" a question that can be *executed*, by
anyone, reproducibly, against any pair of kernels, at the granularity of individual primitive
operations rather than whole-library verdicts.

---

## 1. The four-valued answer

The single most important design decision in the protocol.

Typechecking in Lean is undecidable and the implemented algorithms are incomplete heuristics.
A two-valued `true`/`false` answer therefore **manufactures phantom disagreements**: a kernel that
exhausts its budget and gives up is not asserting `false`, and recording it as `false` would report a
divergence that does not exist.

Every query answers in:

| Answer | Meaning |
|---|---|
| `TRUE` | The kernel asserts the relation holds |
| `FALSE` | The kernel asserts it does not hold |
| `EXHAUSTED` | Budget (fuel / depth / wall-clock) ran out — **no assertion made** |
| `ERROR` | Malformed query, missing constant, internal failure — carries a machine-readable reason |

Agreement is then defined over this lattice:

- `TRUE` vs `FALSE` → **hard divergence.** Always a finding.
- `TRUE`/`FALSE` vs `EXHAUSTED` → **completeness gap.** Not a bug; it is a *measurement* of how much
  more the answering kernel can decide. This is the number nobody currently has.
- `EXHAUSTED` vs `EXHAUSTED` → agreement, and a flag that the corpus item is hard.
- Anything vs `ERROR` → protocol or environment problem; fix the harness before drawing conclusions.

Every query carries an explicit budget so `EXHAUSTED` is reproducible rather than machine-dependent.
Budgets are counted in **fuel units (delta unfoldings + whnf steps)**, not wall-clock, because
wall-clock makes results irreproducible across machines.

**Fuel is not comparable across kernels, and pretending otherwise manufactures findings.** Each
kernel counts its own steps its own way; identical budgets do not mean identical effort. The
protocol handles this in three parts:

1. Fuel guarantees reproducibility *within* a kernel — the same query and budget always give the
   same answer. That is what it is for.
2. Cross-kernel budgets are **calibrated**, not equal: each adapter's budget is tuned so that a
   shared reference query set completes on all of them, then multiplied by a generous safety factor.
3. Any `EXHAUSTED` that would be recorded as a completeness gap is **automatically re-run at 10×
   budget first.** Only a gap that survives that is reported. This turns "different accounting" into
   noise instead of into a published claim.

---

## 2. Wire protocol

NDJSON over stdio. One request per line, one response per line. Adapters are thin binaries wrapping
each kernel; the harness drives them.

### Session

```jsonc
→ {"cmd":"hello","kcp":1}
← {"kernel":"leansharp","version":"0.4.1","kcp":1,"runtime":"dotnet-10-aot",
   "ops":["defeq","whnf","infer","check_decl","regen_recursor"],
   "emulates":["lean-cpp","trepplein","maximal"],
   "lean_format":"ndjson-2026-03"}

→ {"cmd":"load","path":"mathlib.ndjson","emulate":"lean-cpp"}
← {"ok":true,"decls":312044,"exprs":91233871,"ms":48210}
```

Terms are addressed by **index into the loaded export file's expression table**. No term ever crosses
the wire in a kernel-specific encoding — this is what makes adapters cheap to write.

### Queries

```jsonc
→ {"cmd":"defeq","a":88213,"b":88219,"lctx":[1044,1045],"fuel":1000000}
← {"ans":"TRUE","fuel_used":8123}

→ {"cmd":"whnf","e":88213,"fuel":1000000}
← {"ans":"TRUE","hash":"b3:9f2c…","fuel_used":204}

→ {"cmd":"check_decl","name":4471}
← {"ans":"FALSE","check":"positivity","detail":"occurrence left of arrow in ctor 2 arg 1"}

→ {"cmd":"regen_recursor","ind":"Nat"}
← {"ans":"TRUE","hash":"b3:41ab…"}
```

### Term identity across kernels

Results that *are* terms (`whnf`, `regen_recursor`, `infer`) are compared by a **canonical hash**, not
by shipping the term:

- α-normal: binder names erased entirely.
- No `mdata`: stripped.
- Levels normalized by a **specified** algorithm (given in `docs/kernel-spec.md`) — deliberately
  *not* each kernel's internal one, so that level-normalization differences show up as term
  differences instead of hiding inside them.
- Canonical byte encoding, hashed with BLAKE3, printed as `b3:<hex>`.

On mismatch the harness re-requests the full term (`"cmd":"fetch","hash":…`) so the minimizer has
something to work with. Adapters that cannot serialize terms may decline `fetch`; they still
participate in hash comparison.

---

## 3. The conformance ladder

Ascending strength. Each level subsumes the ones below.

| Level | Property | Corpus | Finds |
|---|---|---|---|
| **L0** | Verdict agreement on declarations | Mathlib | Gross breakage only. Table stakes. |
| **L1** | Rejection *reason* agreement | Unsoundness corpus | Missing checks masked by coincidental rejection |
| **L2** | `is_def_eq` agreement | Instrumented traces (~10⁸ queries) | **The real bugs.** Heuristic and fast-path divergence |
| **L3** | `whnf` result agreement (by canonical hash) | Instrumented traces | Reduction-order and literal-acceleration bugs |
| **L4** | Generated-artifact agreement | Every exported `RecursorVal` | Recursor generation, nested inductives — the hardest code, exactly matched |
| **L5** | Resource conformance | All of the above | Where one kernel `EXHAUSTED`s and another answers — the completeness map |

**L4 is the cheapest high-value level and should be built first** (M2). The NDJSON export ships
recursors; regeneration is deterministic; the bar is exact α-match; and it covers every nested
inductive in Mathlib with no corpus construction at all.

**L2 is the centerpiece.** Checking Mathlib exercises ~10⁵ declaration verdicts. Instrumented traces
exercise ~10⁸ primitive queries, *including every call where a memo hit or a fast path meant the slow
path never ran.* That is a difference in kind, not degree.

---

## 4. Classifying a difference

Every observed difference is assigned exactly one class. **An unclassified difference is the only
failure state of this project.**

| Class | Definition | Action |
|---|---|---|
| **BUG** | A kernel is unsound (accepts a non-theorem), or violates its own stated semantics | Minimize, triage, disclose (§6) |
| **KNOWN-INCOMPLETE** | Both sound; one is a strictly better approximation of the declarative judgment | Document, add to the emulation matrix, add a regression test |
| **UNDER-SPECIFIED** | The export format or informal spec does not determine the answer | Propose a spec change upstream; do not "fix" either kernel silently |
| **HARNESS** | Adapter, budget, or format-version artifact | Fix the harness, re-run, do not report |

### Who arbitrates

Three arbiters, and every classification must record which one was used — conflating them is how
differential testing turns into folklore.

1. **Normative:** the declarative type theory (Carneiro's LeanTT; Lean4Lean's formalization).
   Undecidable, so it settles only cases we can reason about by hand — but it is the *only* authority
   on what is actually true.
2. **De facto:** Lean's C++ kernel. It defines what Lean users experience, so a divergence from it is
   always *interesting* even when our kernel is the more correct one.
3. **Approximate:** our `--emulate=maximal` mode — the most complete approximation we can implement,
   and the slowest. Useful for triage and as the yardstick for *measuring* incompleteness; never
   authoritative on its own. Note the name: it is not "declarative." The declarative judgment is
   undecidable and therefore cannot be a mode, and calling it one would be the exact overclaim this
   document exists to prevent.

A worked example, from the historical record: trepplein does complete `imax` case-splitting; Lean's
normalization is deliberately incomplete. Normative arbiter says trepplein is right. De facto arbiter
says Lean is the standard. Class = **KNOWN-INCOMPLETE**, not BUG, and the correct output is a
documented entry plus an `--emulate` strategy — *not* a patch to either kernel.

---

## 5. Minimization

Raw Mathlib terms are unreadable; an unminimized reproducer is not a finding, it is a rumor.
The minimizer is a required deliverable, not a nicety.

Delta-debugging over terms, preserving the disagreement as the invariant:

1. Replace a subterm with a smaller closed term of a defeq type.
2. δ-unfold a constant, or re-fold it.
3. Drop unused `lctx` entries; generalize an `fvar` to a fresh one.
4. Shrink `Nat` literals toward zero; shrink universe levels toward `0`.
5. Collapse an inductive to its smallest constructor set that still reproduces.

Stop when no single step preserves the disagreement. **Acceptance bar: every reported finding ships a
reproducer under 20 lines that a human can read**, plus the KCP transcript that produced it.

---

## 6. Disclosure policy — defined now, before it is needed

A differential harness aimed at a proof assistant, run over 10⁸ queries, will eventually find
something real. Deciding what to do at that moment is a decision to make in advance, calmly.

- **Unsoundness in any kernel** (a proof of `False` is accepted) is handled as a **security-class
  event**, not a GitHub issue. Report privately to that project's maintainers first — for Lean, the
  Lean FRO's security contact.
- **90-day coordinated disclosure**, extendable by agreement if a fix is in progress.
- The public conformance matrix supports **embargoed entries**: the *existence* and *class* of a
  finding may be published, the reproducer withheld until the embargo lifts.
- **CI must never publish an embargoed reproducer.** This is a concrete engineering requirement on
  the harness — embargo state is a field on the finding, and the publisher filters on it.
- Non-soundness divergences (incompleteness, spec gaps, format strictness) are public immediately.
  These are the overwhelming majority and are the normal output of the project.

---

## 7. Corpus provenance, and the bias nobody mentions

A trace corpus captured from one kernel contains **the questions that kernel's heuristics chose to
ask.** A kernel with different heuristics asks different questions. Replaying only C++ traces
therefore tests "same question → same answer" while systematically under-sampling the questions every
*other* kernel would generate — and those are exactly the regions where the kernels differ.

Three consequences, all binding on the harness:

- **Capture from every kernel we can instrument, and union the corpora.** Lean4Lean is written in
  Lean and is the easiest to hook, so it is the *primary* trace source, not a fallback.
- **Tag every query with its source kernel** and report per-source coverage. A finding drawn from a
  single-source corpus is weaker evidence and must be labelled as such.
- **Mathlib is the output distribution of Lean's elaborator, not the distribution of terms.** Whole
  regions of the term space appear in no library. Type-directed generation of well-typed terms is
  not optional garnish; it is the only source that reaches them.

**Deduplication must not assume transitivity.** Definitional equality in Lean is known to be
non-transitive, so collapsing `(a,b)` and `(b,c)` into an equivalence class and dropping `(a,c)`
would silently discard exactly the queries that expose the most interesting behavior. Dedup on the
hash-consed *pair*, never on a derived equivalence class.

### The corpus is a deliverable

The deduped, minimized, reference-answered query set is versioned, hashed and published as a
first-class artifact — not as harness scaffolding. It is reusable by every current and future
checker, and it is the piece most likely to outlive the project: it turns "write a Lean kernel" from
a multi-year exercise in re-deriving folklore into something with a test suite on day one.

---

## 8. The published artifact

A conformance matrix, regenerated by CI, reproducible from pinned inputs:

```
              leansharp-jit  leansharp-aot  leansharp-ref  lean4lean      trepplein      nanoda         lean-c++
  runtime:    .NET/JIT       .NET/AOT       .NET/JIT       Lean           JVM            Rust           C++
leansharp-jit —              ✓ 100%         ✓ 100%         2K  98%        1B/4K 71%      n/a            3K  99%
leansharp-aot ✓ 100%         —              ✓ 100%         2K  98%        1B/4K 71%      n/a            3K  99%
leansharp-ref ✓ 100%         ✓ 100%         —              2K  98%        1B/4K 71%      n/a            3K  99%
lean4lean     2K  98%        2K  98%        2K  98%        —              5K    70%      n/a            2K  99%
...
✓ = no differences   nB = n BUG   nK = n KNOWN-INCOMPLETE   nS = n UNDER-SPECIFIED
n/a = not assessed (adapter unavailable for this Lean version)
%   = coverage: share of the corpus both kernels actually answered (neither ERROR nor EXHAUSTED)
```

**The runtime row is not decoration.** Assurance from independent kernels comes from implementation
diversity, so the map is only meaningful if it records *what* is diverse. Two kernels sharing a
runtime share its integer semantics, its codegen and its memory model, and their agreement is
correspondingly weaker evidence.

Note that `leansharp-jit` and `leansharp-aot` are the *same source* under two compilation strategies.
They are listed separately on purpose: a disagreement between them is a codegen or runtime bug, it
costs nothing to test for, and it is the kind of finding no single-implementation project can make.

**Coverage is printed in every cell, always.** "No differences over 71% of the corpus" and "no
differences" are wildly different claims, and a matrix that omits the denominator invites the reader
to conflate them.

Accompanied by, for every cell: the findings with class, arbiter, trace source, minimized reproducer
(or embargo marker), and the pinned inputs that produced them.

**`n/a` means "we could not run it," and must never be rendered as agreement.** A conformance map
that quietly conflates "no differences found" with "not tested" is worse than no map at all.

---

## 9. Findings

The map's entries, as they are established. Each carries a class from §4 and the arbiter used.

### F-001 — Recursor parameter domains are not reproducible from the export

**Class:** UNDER-SPECIFIED · **Arbiter:** de facto (Lean's exported recursors) · **Status:** open upstream

Lean normalizes *some* parameter domains when generating a recursor and leaves others folded.
A class declared with `outParam (Type u)` keeps that in the inductive's own telescope but its
recursor carries plain `Type u`; `Lean.TSyntax`'s parameter stays as `SyntaxNodeKinds` rather
than unfolding to `List SyntaxNodeKind`.

The natural explanation is that Lean unfolds only `@[reducible]` definitions here. That is
consistent with the observed behaviour — `outParam` is reducible, `SyntaxNodeKinds` is not —
but it **cannot be reproduced from the export**, because both carry identical reducibility
hints (`{"regular": 1}`) and the `@[reducible]` attribute is not part of the format.

Measured consequence: generating with full normalization matches 188 of 193 recursors and
misses the four non-reducible cases; generating with no normalization misses roughly forty
`outParam` classes instead. Neither is a correct rule, and no rule expressible over the
exported data is.

**Upstream action:** the export format should carry the reducibility attribute, or the
exporter should emit recursor parameter domains in the form Lean generated them. Until then
an independent checker can regenerate recursors that are definitionally correct but not
syntactically identical, and any conformance claim at level L4 has to say so.

#### Measured: every difference is spelling, on both corpora

"Definitionally correct but not syntactically identical" was the expectation. It is now the
measurement. Comparing each regenerated recursor type against the exported one *twice* — once for
syntactic identity, which hash-consing makes a pointer compare, and once for definitional
equality:

| corpus | recursors | syntactically identical | differing | **of those, defeq** | **not defeq** |
|---|---|---|---|---|---|
| `Init` | 614 | 592 | 22 | **22** | **0** |
| `Lean` | 2,778 | 2,672 | 106 | **106** | **0** |

**There is no recursor disagreement on either corpus.** The differences are all presentation, and
they fall into a handful of shapes — ours first, Lean's second:

```
41  kind ForallE vs App          Std.Sat.AIG.rec, Std.Sat.AIG.Ref.rec
34  kind App vs Const            Lean.SourceInfo.rec, Std.Format.rec
11  kind Const vs App            Rat.rec, Float.Model.Format.rec
 5  kind Proj vs App             Std.Do.SPred.Tactic.HasFrame.rec
 4  kind App vs ForallE          LawfulGetElem.rec, Lean.Grind.Ring.rec
 4  binder annotation Default vs Implicit
 4  kind App vs LetE             Std.Packages.LinearOrderOfLEArgs.rec
 1  binder annotation Implicit vs InstImplicit
 1  kind App vs BVar             Lean.MonadTrace.rec
 1  different constants          Lean.Quote.rec
```

Every one is a fold/unfold pair or a binder annotation — exactly the signature of a domain that
was normalized on one side and not the other. Nothing here is a different *type*.

Two things this does **not** establish, both of which matter for a conformance claim:

- **The judge is this kernel.** `IsDefEq` returning true is our own verdict, so a defeq
  implementation that was too permissive would report exactly this. The check that would close
  that gap is the naive reference kernel, which normalizes fully and shares no strategy with the
  fast one; running it over these 106 pairs is the honest next step.
- **The binder-annotation differences are not defeq questions at all.** Annotations do not affect
  definitional equality, so `IsDefEq` cannot see them and reports equal regardless. Those five
  cases are genuinely unexamined, and the number to quote for them is five, not zero.

*The earlier note that these included "an uncharacterized universe mismatch" was wrong: there is
no universe shape in either breakdown. The shape histogram was being collected and never printed,
so 106 differences read as one number for as long as nobody looked.*

---

### F-002 — Large elimination admitted a field buried inside an index

**Class:** BUG (this kernel) · **Arbiter:** the theory · **Status:** fixed, 5df02e3

A proposition with one constructor may still eliminate into any universe when every non-proof
field is *pinned down by the indices* — that is what lets `Eq` and `And` eliminate largely
while `Exists` may not. This kernel tested whether the field **occurred inside** an index.
Lean's kernel tests whether the field **is** one.

The difference is not stylistic. For

```lean
inductive Foo : Nat → Prop | mk (n : Nat) : Foo (n % 2)
```

`mk 0` and `mk 2` both prove `Foo 0`, so they are definitionally equal by proof irrelevance,
and a recursor eliminating into `Type` would extract `0` from one and `2` from the other. The
occurrence test admits it. A kernel cannot know whether the function wrapping the field is
injective, so only a field that is literally an index is determined by the index.

`Int.NonNeg`, whose constructor is `mk (n : Nat) : NonNeg (Int.ofNat n)`, is the case in Lean
core — and `Int.ofNat` *is* injective, so the declaration is morally a subsingleton and nothing
false could actually be derived from it. That is precisely why it survived: the bug shows up
first as a *recursor universe mismatch* against Lean, not as an accepted falsehood.

**The point worth recording is the corpus size.** The defect was invisible across 3,268
declarations of `Init.Core` and appeared immediately in the 57,977 of `Init`, where it was the
head of a cascade of 19,706 dependent failures. This is the concrete form of the argument in
§7: checking a library exercises composite verdicts, and a rule that is wrong only on shapes
the library happens not to contain is not tested by checking it. It also supports Carneiro's
assessment quoted in the README — a kernel can check a substantial corpus with an unsound
elimination rule and report nothing.

*Discovered by scaling the corpus, not by reasoning about the rule.*

---

### F-003 — A step budget is not a depth budget, and EXHAUSTED can be a lucky crash

**Class:** BUG (this kernel) · **Arbiter:** the implementation · **Status:** fixed, fed419e + follow-up

§1 makes EXHAUSTED a first-class answer: a kernel that ran out of room has not decided anything,
and saying so is different from saying the terms differ. That is only true if exhaustion is
actually *reported*.

Four declarations in `Init` — the size of a polymorphic range over `Int32` or `Int64`, so over
2³² or 2⁶⁴ elements — exhausted a 50-million-step budget. Raising the budget twentyfold to find
out whether they were merely expensive did not produce a slower run or a different verdict. It
produced `Stack overflow.` and a 3.3-million-frame trace, with the process gone and no verdict at
all.

The kernel recurses on the CLR stack, so its real bound was the thread's 512 MB stack, and
StackOverflowException cannot be caught in .NET. **The step budget had been standing in for a
stack guard by accidentally running out first.** Every EXHAUSTED this kernel had ever reported
was, to that extent, a statement about which of two limits happened to be hit — not the answer
§1 defines.

**The first diagnosis was wrong, and how it was wrong is the useful part.** The visible tail of
the trace was `IsDefEq` frames, so the depth of definitional equality was bounded — a real
improvement, and not the cause. Counting the frames rather than reading the end of them gave the
answer immediately: **3,355,227 of the 3,355,272 frames were `TryFoldNatLit` calling itself**,
against six frames of `IsDefEqCore`. A stack trace is a histogram, not a narrative, and reading
its last page is reading the wrong end.

`TryFoldNatLit` collapses a `Nat.succ` chain back into a numeral with one recursive call per
successor, so folding a unary numeral cost a stack frame per unit of its *value*. The four
declarations are the size of a range over `Int32` or `Int64`; nothing bounded by 2³² can survive
that. It is now a loop, burning the ordinary fuel, so the same input reports EXHAUSTED instead of
removing the process.

Both guards are kept. The depth limit is defence in depth against the next such recursion, and it
costs nothing: the deepest `IsDefEq` nesting in `Init.Core` is **18** against a limit of 100,000.

**Generalizes past this kernel.** Any checker whose recursion runs on the host stack has two
limits and usually reports only one. A conformance suite that records EXHAUSTED without
distinguishing *which* resource ran out is recording the accident of their relative sizes, and
those sizes differ per runtime — which is exactly the class of divergence a managed-runtime
kernel exists to surface.

*Discovered by testing whether a budget was too small, rather than raising it.*

---

### F-004 — The normalize-both-sides fallback buys 5,928 declarations and costs 4

**Class:** UNDER-SPECIFIED (a strategy choice, not a rule) · **Arbiter:** measurement · **Status:** repaired for the unary family — `Init` checks completely; `Lean` has 30 left from a different cause

The clearest instance so far of the thesis in §0: every kernel is a sound underapproximation, and
this is a knob that moves *which* one, with both sides measured.

Lazy delta chooses a side to unfold by definition height. It is a heuristic, and on long chains
of class projections it can walk one side past the point where the two would have met, so this
kernel falls back to plain weak head normalization of both sides. That fallback is bounded in
**depth** — four — but a single invocation is unbounded in **cost**.

On `Init`, with everything else held fixed:

| | fallback on | fallback off |
|---|---|---|
| Checked | 57,335 | 51,427 |
| Failed | 12 | 5,928 |
| Exhausted | 4 | 0 |
| Longest `Nat.succ` chain | 980,005 | 2,048 |
| Wall clock | 444.9s | 266.3s |

The four exhausted declarations are the size of a polymorphic range over `Int32`/`Int64`. What
the fallback normalizes there is

```
Nat.add 2147483648 (BitVec.toNat 32 (Int32.toBitVec f))
```

with `f` a free variable. Literal acceleration requires **both** arguments to be numerals, so it
cannot fire; the definition unfolds into its `Nat.rec`/`Nat.below` structural form, and iota then
walks 2³¹ successors one at a time.

Neither mechanism is wrong. Literal acceleration is necessary — unary arithmetic is unusable at
scale. Structural unfolding is the correct fallback when acceleration does not apply. The cliff is
in their *interaction*, and it is reachable by any kernel that has both, which is every kernel on
the map.

**Why it is left open rather than fixed.** The obvious repairs each trade a measured good for an
unmeasured one. Removing the fallback loses 5,928 declarations. Giving it a sub-budget and
returning *false* on exhaustion conflates EXHAUSTED with FALSE, which is the failure §1 exists to
prevent and would manufacture false rejections. Capping the literal that iota may expand is sound
— refusing to reduce always is — but silently changes which terms are comparable, and the right
cap is not something to guess at.

#### Measured: not budget-tunable, and the cap belongs on a different quantity

Three things were unknown here and are now measured.

**1. More budget does not help.** One of the four was given **40x the fuel** (2,000,000,000). It
still exhausted, and the successor chain grew from 961,505 to **7,246,319** — linear in the fuel,
because the walk simply continues. Printing the term rather than reasoning about it shows why:

```
(Nat.rec motive base step 2147482624).0 (BitVec.toNat 32 (Int32.toBitVec f))
```

`Nat.add` is compiled to `brecOn`, which recurses on its **second** argument — and here that is
the literal. Reaching the base case means building a `Nat.below` tower of depth 2^31. No budget
reaches that, and no kernel should try. Lean does not, because Lean has no normalize-both-sides
fallback to force it.

**2. A cap on the literal's VALUE cannot work, which is why the guessed one failed.** Expanding a
numeral one constructor deep is a single cheap step whatever its size; the cost is repeating it.
`Int64.toBitVec_maxValue` is an **accepted** declaration that expands
**27,670,116,110,564,327,423** — larger than 2^64 — and then resolves at once. Any value cap that
stops the failing cases also rejects that one. The cap guessed at ten million broke 4,031
declarations for exactly this reason: it bounded a quantity uncorrelated with the work.

**3. The quantity that works is the chain length, and it separates cleanly.** The longest run of
successors any *accepted* declaration walks is **32,768**, in `Int16.instRxcHasSize_eq` — and the
four that exhaust are its `Int32` and `Int64` siblings, needing 2^31 and 2^63. The same declaration
shape at three widths, one feasible and two not. Because the shapes come in integer widths there
is nothing between 2^15 and 2^31 to get wrong.

`MaxNatChain` is set to 2^18: 8x above anything that works, and below the 961,505 the failing runs
actually reach before fuel stops them. That second bound matters — a first attempt at 2^20 sat
above everything that ever happens and was dead code, with fuel burned, traversal steps and the
longest chain all returning byte-identical.

Verdicts are unchanged on both corpora, and the waste removed is substantial:

| | `Init` before | `Init` after | `Lean` before | `Lean` after |
|---|---|---|---|---|
| fuel burned | 455,391,715 | **309,925,329** | 750,701,009 | **607,224,331** |
| traversal steps | 2,042,666,673 | **1,656,621,309** | 8,282,295,324 | **7,911,394,827** |
| peak memory | 2,436 MB | **976 MB** | 2,493 MB | **1,688 MB** |

Fuel and traversal are deterministic counters, so this is work removed rather than machine noise.

#### The repair: decline, do not raise

The reasoning above concluded that a guard could only make these fail *faster*, never check —
because refusing to reduce and then reporting exhaustion is still exhaustion. That conclusion was
wrong, and the error was in treating "refuse" and "raise" as the same act.

**Raising abandons the comparison. Declining does not.** A term that cannot be reduced is still a
term, and two structurally identical stuck terms are still equal. These declarations are `_eq`
lemmas whose two sides are the *same expression*; they never needed the numeral reduced at all.
The reduction was being attempted only because the normalize-both-sides fallback asks for it, and
raising on the way turned a comparison that would have succeeded into a verdict of "undecided".

Changing the guard from `throw` to `return false` — leaving the numeral where it is — on `Init`:

| | before | after |
|---|---|---|
| Checked | 57,335 | **57,351** |
| Failed | 12 | **0** |
| Budget exceeded | 4 | **0** |

Exactly the 4 that exhausted and the 12 that cascaded from them. `Init` now checks completely.

On `Lean` the same change takes 296 failed / 34 exhausted to **284 / 30** — the whole `Int32` and
`Int64` family, and nothing else, because the remainder there has a different cause (the
`Std.Tactic.BVDecide` bitblasting declarations are large rather than unbounded).

**The soundness argument, stated carefully, because declining is not free.** Refusing to reduce
underapproximates definitional equality, so a TRUE answer stays TRUE. What it can do is turn an
undecided pair into a *reported* FALSE, which is the EXHAUSTED-versus-FALSE conflation §1 exists to
prevent — so the number to watch when tuning this is the **failure** count, not the budget count.
Measured on both corpora it does not happen: failures only ever went down.

The guard is `MaxNatExpansions`, set to 2^18. The window is the same as the chain guard's: above
the **65,545** expansions the largest accepted declaration needs, and below the ~961,505 the
failing ones reach before fuel stops them. A value outside that window is dead code — 2^20 was
tried first and changed nothing at all.

**For the map.** A conformance suite should record *which* strategy a kernel uses here, not only
its verdicts, because two kernels can agree on every declaration in a library and still disagree
about this — and the disagreement only shows up on inputs the library happens not to contain.
That is the same shape as [F-002](#f-002--large-elimination-admitted-a-field-buried-inside-an-index).

*Discovered by printing the term rather than reasoning about it: the producer was guessed to be a
constant, then a literal, and is a recursor application.*

---

### F-005 — Reduction nests on the machine stack, and the fuel budget cannot see it

**Class:** BUG (this kernel) · **Arbiter:** the implementation · **Status:** fixed

[F-003](#f-003--a-step-budget-is-not-a-depth-budget-and-exhausted-can-be-a-lucky-crash) established
that a step budget is not a depth budget, and fixed it for `IsDefEq`. The same statement is true of
`Whnf`, was not fixed there, and `Init` never said so.

`Whnf`'s own loop is iterative. The rules it applies are not: iota reduces the major premise by
calling `Whnf`, projection reduces the structure, literal folding reduces the operands. So the
nesting is bounded by the *term*, not by the loop, and no amount of fuel accounting sees it —
fuel counts steps, and a hundred thousand shallow reductions are cheap while one deep one is
fatal.

On the full `Lean` environment the cycle reached **179,316 frames** and took the process out with
a stack overflow. Not one declaration lost: all 163,396, with no verdict and no diagnostic.

| | `Init` | `Lean` |
|---|---|---|
| declarations | 57,977 | 163,396 |
| terms | 6.1 M | 12.1 M |
| deepest `Whnf` nesting | 2,052 | ≥ 65,536 (the limit binds) |

**A crash is not a verdict.** §1 admits four answers and "the process died" is not among them, so
the repair is a depth limit that raises `BudgetExceededException` and reports EXHAUSTED. Declining
to reduce is an underapproximation and stays sound; dying is not an answer about anything.

**The limit has to be set from measurement, and the first guess was wrong in the dangerous
direction.** It was 4,096, on the assumption that real proofs nest shallowly — then `Init`
reported a deepest nesting of **2,052**, half the limit. A bound with 2× headroom over the largest
thing ever observed is a spurious EXHAUSTED waiting for a slightly deeper proof, and a spurious
EXHAUSTED is a real declaration quietly going unchecked. The limit is 65,536, and the driver runs
the check on a 256 MB stack so that the kernel's limit is the one that binds rather than the
operating system's.

**For the map.** Every kernel with these rules has this shape, and its threshold is an artifact of
the host — stack size, frame size, whether the compiler emitted a tail call. Two kernels can agree
on every declaration in a library and differ on where reduction depth stops being answerable. A
conformance suite should record the limit and the deepest nesting actually reached, because a
kernel that reports neither is indistinguishable from one that has no limit until the day it meets
a term that needs one.

*Found by scaling the corpus, not by reasoning about it — and diagnosed by counting stack frames
rather than reading them. The trace's top frames are `TryProj` and `TryNatOp`, one occurrence
each; the cycle is `Whnf`/`WhnfCore`/`TryIota` at 179,316. Reading the tail would have blamed the
wrong rule, which is [exactly how F-003 went wrong the first time](#f-003--a-step-budget-is-not-a-depth-budget-and-exhausted-can-be-a-lucky-crash).*

---

### F-006 — Recursive structure eta is a termination policy, not projection support

**Class:** KNOWN-INCOMPLETE · **Arbiter:** de facto (Lean 4.33.0-rc1) · **Status:** aligned

Lean has two separate facts about a single-constructor type without indices: its fields may be
projected, and it may be eligible for definitional structure eta. LeanSharp represented both facts
with one constructor registry. That was correct for nonrecursive structures, but it also authorized
eta for recursive singleton inductives such as `PSet`:

```lean
inductive PSet : Type (u + 1)
  | mk (α : Type u) (A : α → PSet) : PSet
```

Pinned Lean accepts `mk x.Type x.Func = x` only after cases on `x`; `rfl` rejects it. The same
experiment accepts `rfl` for a nonrecursive singleton inductive and rejects it for a recursive
structure. A fieldless member of a recursive mutual block is rejected too. The export already
records the exact gate as `isRec` on each inductive type.

The distinction is about implemented definitional equality, not projection validity. Recursive
values still have projections, and removing them would break both inference and reduction. The
repair therefore keeps one structure record with two fields: the sole constructor and whether eta
is allowed. Projection consumers use the constructor unconditionally; all six eta consumers use
the gate: optimized equality, its unit-like case, optimized recursor-major expansion, reference
equality, its unit-like case, and reference recursor-major expansion. Checked ordinary and mutual
families derive the gate from their validated recursion metadata and compare it with Lean's
exported `isRec`; trusted and nested families consume the exported bit directly.

This is **not** classified as an unsoundness bug. Reassembling a recursive value from its
projections is extensionally valid, but Lean deliberately does not use that equality as a
definitional reduction rule because it can expand forever. LeanSharp's broader approximation was
sound yet operationally worse, so the observed `TRUE`/`EXHAUSTED` boundary is a de facto
completeness-policy difference.

`ZFSet.mem_range` exposed the consequence. Raising the definitional-equality depth limit from
100,000 to 150,000 and 200,000 grew work linearly rather than approaching a verdict:

| depth limit | fuel | traversal steps | target time |
|---:|---:|---:|---:|
| 100,000 | 21,835,371 | 42,470,198 | 22.9 s |
| 150,000 | 32,752,239 | 63,703,888 | 57.2 s |
| 200,000 | 43,668,558 | 84,936,572 | 79.4 s |

The stack histogram stayed in a stable `IsDefEqCore` / spine / argument / binder cycle, and the
deepest compared pair grew another projection layer on every pass. With recursive eta disabled,
the same trusted-prefix target answers at depth 40 using 4,384 fuel, 6,941 traversal steps, and
4 ms. A higher global depth limit would only have postponed the same exhaustion.

### F-007 — The runner must bound host memory before checking a corpus

**Class:** OPERATIONAL-SAFETY · **Status:** implemented in the CLI

The task-owned Mathlib replay on 2026-08-13 was stopped after host memory pressure and lost its
final verdict. The existing checker only printed working-set memory after the run; the NDJSON
loader and type-checking loop had no admission or mid-run limit. A large export can therefore grow
the arenas faster than an operator can react.

The CLI now admits every export-reading mode only after computing a conservative reserve and
process ceiling (8 GiB default cap). It rejects an input whose 3x expansion estimate exceeds current headroom, caps a
single NDJSON record at 64 MiB, polls the loader by records and bytes, and samples the arena at
4,096 appends as well as the checker at deterministic logical-step intervals. Temporary reader
maps and pooled line storage are released at the load boundary, and the process sampler reuses one
handle while reading a fresh native process-memory counter rather than a stale cached
`Process` snapshot. It returns resource exhaustion as exit `70` with machine-readable phase, progress, byte,
reserve, and `INCOMPLETE` evidence. Admission also requires an enforceable boundary: Windows installs
an OS Job Object committed-memory limit; Linux requires a finite cgroup limit or installs a POSIX
`RLIMIT_AS` ceiling before loading (and uses both when available). Native macOS and any other host without a recognized hard
boundary refuse to start instead of calling cooperative polling a guarantee. A lower
`LEANSHARP_MEMORY_LIMIT_BYTES` is allowed for diagnostics; no setting can raise the host-safe cap.

The arena also exposes deterministic retained-byte accounting for node chunks, parallel
free-variable chunks, intern slots, side tables, rollback metadata, and the one spare chunk pair.
Large declaration rollbacks release whole chunks and shrink an intern table only with hysteresis;
the report keeps these exact/estimated retained bytes separate from server-GC heap and working-set
measurements. This is an accounting and containment result, not a claim that any particular corpus
has completed.

This is a runner-safety result, not a conformance verdict. A `RESOURCE-LIMIT` line means the
corpus was not fully checked and must be resumed with a smaller scope or a host with more memory.

---

## 10. Reproducibility contract

Every published result carries, and CI enforces the presence of:

- Lean toolchain version and `lean4export` commit
- Mathlib commit
- BLAKE3 of the export file
- BLAKE3 of the query corpus
- Adapter versions for every kernel in the run
- Fuel budgets used
- Harness commit

Without all eight, a differential result is an anecdote. With them, anyone can rerun it — which is
the entire value proposition of the map.
