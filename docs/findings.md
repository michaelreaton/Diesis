# Findings

Defects and behavioural differences found in this kernel while scaling it over Lean's own
libraries. Each entry records what was observed, how it was diagnosed and what was done about
it, including the diagnoses that were wrong first.

**When and on what.** F-001 to F-005 were recorded on 29 and 30 July 2026, F-006 and F-007 on
13 August 2026, F-008 to F-014 on 10 December 2026, F-015 and F-016 on 11 December 2026 (on Lean
4.36.0 exports, as each says). Unless an entry says otherwise, the inputs were `lean4export` NDJSON exports of
Lean 4.33.0-rc1: `Init.Core` (3,268 declarations), all of `Init` (57,977 declaration records)
and all of `Lean` (163,396), checked on .NET 10. The counts, timings and limits quoted are those
of the day they were recorded. Where a limit has changed since, the entry says so; the current
values, and results on Lean 4.36, are in the [README](../README.md) and in [results](results.md).

**What the labels mean.** *BUG (this kernel)*: the kernel was wrong. *UNDER-SPECIFIED*: neither
the theory nor the export format determines the answer, so two correct checkers may differ.
*KNOWN-INCOMPLETE*: a sound choice not to decide something. *OPERATIONAL*: about running the
checker, not about its verdicts. "Judged against" names what the behaviour was compared with.
EXHAUSTED means the kernel stopped at one of its own limits without a verdict; the command line
now reports that as "no verdict" and exits with code 2.

Commit ids refer to this repository's history.

---

### F-001 — Recursor parameter domains are not reproducible from the export

**Class:** UNDER-SPECIFIED, then BUG (this kernel) · **Judged against:** Lean's exported recursors, then Lean 4.36 `inductive.cpp` · **Recorded:** 29 July 2026 · **Status:** resolved, 07bc3e3 (10 December 2026): the rule is reproducible, and the diagnosis below was wrong

Lean normalizes *some* parameter domains when generating a recursor and leaves others folded.
A class declared with `outParam (Type u)` keeps that in the inductive's own telescope but its
recursor carries plain `Type u`; `Lean.TSyntax`'s parameter stays as `SyntaxNodeKinds` rather
than unfolding to `List SyntaxNodeKind`.

The natural explanation is that Lean unfolds only `@[reducible]` definitions here. That is
consistent with the observed behaviour — `outParam` is reducible, `SyntaxNodeKinds` is not —
but it **cannot be reproduced from the export**, because both carry identical reducibility
hints (`{"regular": 1}`) and the `@[reducible]` attribute is not part of the format.

Measured consequence, on `Init.Core` (193 inductives) on 29 July 2026: generating with full
normalization matched 188 of the 193 recursors (a status note of the same day says 189) and
missed the non-reducible cases; generating with no normalization missed roughly forty `outParam`
classes instead. Neither is a correct rule, and no rule expressible over the exported data is.

**What would settle it:** the export format carrying the reducibility attribute, or the
exporter emitting recursor parameter domains in the form Lean generated them. Until then
an independent checker can regenerate recursors that are definitionally correct but not
syntactically identical, and any claim of agreement on recursors has to say which of the two
it means.

#### Measured on 30 July 2026: every difference is spelling, on both corpora

"Definitionally correct but not syntactically identical" was the expectation. On 30 July 2026 it
was measured, on the Lean 4.33.0-rc1 exports. Each regenerated recursor type was compared against
the exported one *twice* — once for syntactic identity, which hash-consing makes a pointer
compare, and once for definitional equality:

| corpus | recursors | syntactically identical | differing | **of those, defeq** | **not defeq** |
|---|---|---|---|---|---|
| `Init` | 614 | 592 | 22 | **22** | **0** |
| `Lean` | 2,778 | 2,672 | 106 | **106** | **0** |

**No recursor disagreement was found on either corpus**, as judged by this kernel (see the two
limits on that below). The differences are all presentation. The 106 on `Lean`, which contains
`Init`, fall into a handful of shapes — ours first, Lean's second:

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

Two things this does **not** establish, both of which matter for any claim of agreement:

- **The judge is this kernel.** `IsDefEq` returning true is our own verdict, so a defeq
  implementation that was too permissive would report exactly this. The check that would close
  that gap is the naive reference kernel, which normalizes fully and shares no strategy with the
  fast one. Running it over these 106 pairs had not been done when this was written, and this
  record does not show it being done since.
- **The binder-annotation differences are not defeq questions at all.** Annotations do not affect
  definitional equality, so `IsDefEq` cannot see them and reports equal regardless. Those five
  cases were unexamined when this was written, and the number to quote for them is five, not
  zero.

*The earlier note that these included "an uncharacterized universe mismatch" was wrong: there is
no universe shape in either breakdown. The shape histogram was being collected and never printed,
so 106 differences read as one number for as long as nobody looked.*

**Since December 2026** the kernel derives every recursor itself, for nested and mutual families
as well, and uses only its own. The driver then requires each exported recursor to be identical
or definitionally equal to the derived one (same universe parameters, counts, K flag and rules),
and rejects the family otherwise. On `Init` of Lean 4.36.0, measured on 10 December 2026 before
nested families were derived: 582 identical, 22 definitionally equal, 0 neither. The judge is
still this kernel, so the first caveat above stands.

#### Resolved on 10 December 2026: Lean strips annotations, it does not unfold

The diagnosis above, that Lean unfolds `@[reducible]` definitions in a recursor's parameter
domains, was wrong. `inductive.cpp` builds every local of a recursor and of its rules with
`mk_local_decl_for`, which applies `consume_type_annotations` to the local's type: it removes
`optParam` and `autoParam` (two arguments) and `outParam` and `semiOutParam` (one argument) from
the head of the type, as often as they occur there, and unfolds nothing. That is why
`outParam (Type u)` becomes `Type u` and `SyntaxNodeKinds` stays folded. The four names are
fixed, so the rule is reproducible from the export after all. The binder annotations come from
`infer_implicit(rec_ty, strict = true)` over the whole recursor type: an explicit binder becomes
implicit when its variable occurs in the type of a later explicit binder, or of a later binder
that does so in turn. Diesis had made every parameter and index implicit instead.

With both (07bc3e3), on Init of Lean 4.36.0: 604 of 607 recursors are the exported term, and
the other 3 are definitionally equal and differ in one binder annotation inside a field's type,
which `infer_implicit` does not visit (`Lean.Order.PartialOrder.rec` and the two
`NonnegCoeffs.below.rec`). They differed in the same way before this change. Their cause is not
yet known.

---

### F-002 — Large elimination admitted a field buried inside an index

**Class:** BUG (this kernel) · **Judged against:** the theory · **Recorded:** 29 July 2026 · **Status:** fixed, 5df02e3 (29 July 2026)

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
head of a cascade of 19,706 dependent failures (both exports from Lean 4.33.0-rc1, 29 July 2026).
Checking a library exercises whole-declaration verdicts, and a rule that is wrong only on shapes
the library happens not to contain is not tested by checking it. A kernel can check a substantial
corpus with an unsound elimination rule and report nothing.

*Discovered by scaling the corpus, not by reasoning about the rule.*

---

### F-003 — A step budget is not a depth budget, and EXHAUSTED can be a lucky crash

**Class:** BUG (this kernel) · **Judged against:** the implementation · **Recorded:** 29 July 2026 · **Status:** fixed, fed419e (29 July 2026) and a follow-up

A kernel that ran out of room has not decided anything, and reporting that (EXHAUSTED, "no
verdict") is different from saying the terms differ. That is only true if exhaustion is actually
*reported*.

Four declarations in `Init` — the size of a polymorphic range over `Int32` or `Int64`, so over
2³² or 2⁶⁴ elements — exhausted the 50-million-step budget that was the default then. Raising the budget twentyfold to find
out whether they were merely expensive did not produce a slower run or a different verdict. It
produced `Stack overflow.` and a 3.3-million-frame trace, with the process gone and no verdict at
all.

The kernel recurses on the CLR stack, so its real bound was the thread's 512 MB stack, and
StackOverflowException cannot be caught in .NET. **The step budget had been standing in for a
stack guard by accidentally running out first.** Every EXHAUSTED this kernel had ever reported
was, to that extent, a statement about which of two limits happened to be hit.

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
cost nothing on the corpus of the day: the deepest `IsDefEq` nesting in `Init.Core` was **18**
(29 July 2026) against a limit of 100,000. That number was chosen to be reached before the worker
stack ran out, and was not a bound derived from anything. It was removed on 10 December 2026:
the kernel now asks the runtime whether enough stack remains and declines the declaration when
it does not, so the bound is the stack itself.

**This is not specific to this kernel.** Any checker whose recursion runs on the host stack has
two limits and may report only one. A test suite that records "gave up" without distinguishing
*which* resource ran out is recording the accident of their relative sizes, and those sizes
differ per runtime.

*Discovered by testing whether a budget was too small, rather than raising it.*

---

### F-004 — The normalize-both-sides fallback buys 5,928 declarations and costs 4

**Class:** UNDER-SPECIFIED (a strategy choice, not a rule) · **Judged against:** measurement · **Recorded:** 29 and 30 July 2026 · **Status:** repaired for the unary family on 30 July 2026 (fa05d5e); the guards it relies on are calibrated guesses and are still in the kernel. Superseded on 10 December 2026 (2f3bc49): see the note at the end of this entry

Definitional equality in Lean is not decidable in practice, so every kernel decides a sound
underapproximation of it. This is a setting that moves *which* one, with both sides measured.

Lazy delta chooses a side to unfold by definition height. It is a heuristic, and on long chains
of class projections it can walk one side past the point where the two would have met, so this
kernel falls back to plain weak head normalization of both sides. That fallback is bounded in
**depth** — four — but a single invocation is unbounded in **cost**.

On `Init` (Lean 4.33.0-rc1) on 29 July 2026, with everything else held fixed:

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
in their *interaction*, together with the normalize-both-sides fallback that asks for the
reduction in the first place. No other kernel was tested for it.

**Why it was first left open rather than fixed.** The obvious repairs each trade a measured good
for an unmeasured one. Removing the fallback loses 5,928 declarations. Giving it a sub-budget and
returning *false* on exhaustion conflates EXHAUSTED with FALSE and would manufacture false
rejections. Capping the literal that iota may expand is sound
— refusing to reduce always is — but silently changes which terms are comparable, and the right
cap is not something to guess at.

#### Measured: not budget-tunable, and the cap belongs on a different quantity

Three things were unknown here and were measured on 30 July 2026.

**1. More budget does not help.** One of the four was given **40x the fuel** (2,000,000,000). It
still exhausted, and the successor chain grew from 961,505 to **7,246,319** — linear in the fuel,
because the walk simply continues. Printing the term rather than reasoning about it shows why:

```
(Nat.rec motive base step 2147482624).0 (BitVec.toNat 32 (Int32.toBitVec f))
```

`Nat.add` is compiled to `brecOn`, which recurses on its **second** argument — and here that is
the literal. Reaching the base case means building a `Nat.below` tower of depth 2^31. No budget
reaches that, and no kernel should try. Lean's kernel accepts these declarations without doing
so; the explanation assumed at the time was that it has no normalize-both-sides fallback to force
the reduction, and that was not checked against Lean's source.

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

`MaxNatChain` was set to 2^18, and still is: 8x above anything that worked on these corpora, and
below the 961,505 the failing runs actually reached before fuel stopped them. That second bound matters — a first attempt at 2^20 sat
above everything that ever happens and was dead code, with fuel burned, traversal steps and the
longest chain all returning byte-identical.

Verdicts were unchanged on both corpora (30 July 2026), and the waste removed was substantial:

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

Exactly the 4 that exhausted and the 12 that cascaded from them. From this change (30 July 2026)
`Init` of Lean 4.33.0-rc1 checked completely.

On `Lean` the same change took 296 failed / 34 exhausted to **284 / 30** — the whole `Int32` and
`Int64` family, and nothing else, because the remainder there had other causes: the reduction
depth limit of [F-005](#f-005--reduction-nests-on-the-machine-stack-and-the-fuel-budget-cannot-see-it)
and a traversal cap that one large `Std.Tactic.BVDecide` bitblasting declaration exceeded. With
those two raised later the same day (6110df9, 4750f19) the record for `Lean` was 160,562 checked,
0 failed, 0 over budget.

**The soundness argument, stated carefully, because declining is not free.** Refusing to reduce
underapproximates definitional equality, so a TRUE answer stays TRUE. What it can do is turn an
undecided pair into a *reported* FALSE, which is the EXHAUSTED-versus-FALSE conflation again — so
the number to watch when tuning this is the **failure** count, not the budget count. Measured on
both corpora in July 2026 it did not happen: failures only ever went down.

It did happen later, on other inputs. In December 2026 four valid performance tests of the Lean
Kernel Arena were rejected after a guard (one of these two, or the fallback's depth of four)
stopped a reduction short. Since then (ee9e1ec, 10 December 2026) the kernel counts every
reduction a guard declined, and the driver reports a failure in a declaration where one was
declined as "no verdict" instead of a rejection. That removes the false rejection. It does not
make those tests pass; the README lists what is still declined.

The guard is `MaxNatExpansions`. On 30 July 2026 it was set to 2^18, after 2^20 had been tried
first and changed nothing at all. The reasoning recorded then was that the window was the same
as the chain guard's, above "the 65,545 expansions the largest accepted declaration needs". That
figure did not survive: a sweep on `Init` the next day found no failures with the guard at 4,096,
and the default was lowered to 2^14 (31 July 2026, 0ec7401). A Mathlib declaration,
`Char.all._proof_1`, then needed exactly 57,371 expansions, and the default was raised to 2^16
(2 August 2026, 5f001f3), where it is now. Like `MaxNatChain`, it is a value calibrated on the
corpora that happened to be checked, not a bound that follows from anything.

**What a test suite should record.** *Which* strategy a kernel uses here, not only its verdicts,
because two kernels can agree on every declaration in a library and still disagree about this —
and the disagreement only shows up on inputs the library happens not to contain.
That is the same shape as [F-002](#f-002--large-elimination-admitted-a-field-buried-inside-an-index).

*Discovered by printing the term rather than reasoning about it: the producer was guessed to be a
constant, then a literal, and is a recursor application.*

#### 10 December 2026: the strategy replaced, and the guards removed

The question left open above, why Lean's kernel never starts the 2^31-step walk, was answered by
reading its source (`type_checker.cpp` of Lean 4.36.0) rather than by assuming. Lean's
`is_def_eq_core` tries proof irrelevance before any unfolding and treats its answer as final; it
orders lazy delta by the reducibility hints the export carries, and unfolds both sides on equal
heights; it computes numeral arithmetic in `whnf` and, inside a comparison, only on terms without
free variables; and it has no normalise-both-sides fallback. Diesis differed on all four. Since
commit `2f3bc49` it follows that order, and the fallback, its depth limit of four, `MaxNatChain`,
`MaxNatExpansions` and the `Nat.add` literal-tail shortcut are gone, with the counters and the
driver rule that reported a failure after a guard as undecided.

Measured the same day on `Init` of Lean 4.36.0, at `b34260c` and at `f4e8214`:

| | `b34260c` (with the guards) | `f4e8214` (without) |
|---|---|---|
| Checked | 57,938 | 57,938 |
| Failed, undecided | 0, 0 | 0, 0 |
| `Int32.instRxcHasSize_eq` | 11,930,220 steps, 11.1 s | 1,686 steps, 2 ms |
| fuel burned | 285,238,247 | 233,157,063 |
| traversal steps | 663,692,074 | 501,548,323 |
| CPU time | 284 s | 168 s |
| peak resident memory | 960 MiB | 518 MiB |

On the Lean Kernel Arena tests run locally (268, 180 seconds each) the declined count went from 9
to 3 with no wrong answer. Whether Mathlib's `Char.all._proof_1`, which needed 57,371 numeral
expansions under the old strategy, still checks has not been measured.

---

### F-005 — Reduction nests on the machine stack, and the fuel budget cannot see it

**Class:** BUG (this kernel) · **Judged against:** the implementation · **Recorded:** 30 July 2026 · **Status:** bounded by the stack actually remaining since 10 December 2026 (before that by a counted depth limit, 9d2c611, 6110df9); reduction still nests on the machine stack

[F-003](#f-003--a-step-budget-is-not-a-depth-budget-and-exhausted-can-be-a-lucky-crash) established
that a step budget is not a depth budget, and fixed it for `IsDefEq`. The same statement is true of
`Whnf`, was not fixed there, and `Init` never said so.

`Whnf`'s own loop is iterative. The rules it applies are not: iota reduces the major premise by
calling `Whnf`, projection reduces the structure, literal folding reduces the operands. So the
nesting is bounded by the *term*, not by the loop, and no amount of fuel accounting sees it —
fuel counts steps, and a hundred thousand shallow reductions are cheap while one deep one is
fatal.

On the full `Lean` environment (Lean 4.33.0-rc1, 30 July 2026) the cycle reached **179,316
frames** and took the process out with a stack overflow. Not one declaration lost: all 163,396,
with no verdict and no diagnostic.

| 30 July 2026, limit at 65,536 | `Init` | `Lean` |
|---|---|---|
| declarations | 57,977 | 163,396 |
| terms | 6.1 M | 12.1 M |
| deepest `Whnf` nesting | 2,052 | ≥ 65,536 (the limit binds) |

**A crash is not a verdict.** The repair is a depth limit that raises `BudgetExceededException`
and reports EXHAUSTED. Declining to reduce is an underapproximation and stays sound; dying is not
an answer about anything.

**The limit has to be set from measurement, and the first guess was wrong in the dangerous
direction.** It was 4,096, on the assumption that real proofs nest shallowly — then `Init`
reported a deepest nesting of **2,052**, half the limit. A bound with 2× headroom over the largest
thing ever observed is a spurious EXHAUSTED waiting for a slightly deeper proof, and a spurious
EXHAUSTED is a real declaration quietly going unchecked. The limit was then set to 65,536.

That value bound on `Lean`: the deepest nesting reported sat exactly on the limit, which means
the limit was choosing the answer. It was raised the same day to **262,144** (6110df9), which
took `Lean` from 284 failures and 30 over budget to 20 and 1, with the deepest nesting settling
at 131,077. The check runs on a worker thread with a 512 MiB stack, so that the kernel's limit
was the one reached rather than the operating system's. The two numbers were tied to each other
and to nothing else. On 10 December 2026 the counted limit was replaced by a check of the stack
actually remaining, made on every call of `Whnf`, `IsDefEq` and inference, in both checkers. A
declaration that runs out of stack is reported as "no verdict".

**What a test suite should record.** A kernel that reduces recursively on the host stack has a
threshold that is an artifact of the host — stack size, frame size, whether the compiler emitted
a tail call. Two kernels can agree on every declaration in a library and differ on where
reduction depth stops being answerable. The limit and the deepest nesting actually reached are
worth recording, because a kernel that reports neither is indistinguishable from one that has no
limit until the day it meets a term that needs one.

*Found by scaling the corpus, not by reasoning about it — and diagnosed by counting stack frames
rather than reading them. The trace's top frames are `TryProj` and `TryNatOp`, one occurrence
each; the cycle is `Whnf`/`WhnfCore`/`TryIota` at 179,316. Reading the tail would have blamed the
wrong rule, which is [exactly how F-003 went wrong the first time](#f-003--a-step-budget-is-not-a-depth-budget-and-exhausted-can-be-a-lucky-crash).*

---

### F-006 — Recursive structure eta is a termination policy, not projection support

**Class:** KNOWN-INCOMPLETE · **Judged against:** Lean 4.33.0-rc1 · **Recorded:** 13 August 2026 · **Status:** aligned with Lean (8fc004f)

Lean has two separate facts about a single-constructor type without indices: its fields may be
projected, and it may be eligible for definitional structure eta. Diesis represented both facts
with one constructor registry. That was correct for nonrecursive structures, but it also authorized
eta for recursive singleton inductives such as `PSet`:

```lean
inductive PSet : Type (u + 1)
  | mk (α : Type u) (A : α → PSet) : PSet
```

Lean 4.33.0-rc1 accepts `mk x.Type x.Func = x` only after cases on `x`; `rfl` rejects it. The same
experiment accepts `rfl` for a nonrecursive singleton inductive and rejects it for a recursive
structure. A fieldless member of a recursive mutual block is rejected too. The export already
records the exact gate as `isRec` on each inductive type.

The distinction is about implemented definitional equality, not projection validity. Recursive
values still have projections, and removing them would break both inference and reduction. The
repair therefore keeps one structure record with two fields: the sole constructor and whether eta
is allowed. Projection consumers use the constructor unconditionally; all six eta consumers use
the gate: optimized equality, its unit-like case, optimized recursor-major expansion, reference
equality, its unit-like case, and reference recursor-major expansion. The kernel derives the gate
from the recursive fields it found while validating the family, and the driver compares the
result with Lean's exported `isRec` and reports any disagreement. When this was written, nested
families were admitted on the exporter's word and took the exported bit directly. Since December
2026 the kernel checks nested and mutual families itself, and no family takes the bit from the
export.

This is **not** classified as an unsoundness bug. Reassembling a recursive value from its
projections is extensionally valid, but Lean deliberately does not use that equality as a
definitional reduction rule because it can expand forever. Diesis's broader approximation was
sound yet operationally worse, so the observed `TRUE`/`EXHAUSTED` boundary is a de facto
completeness-policy difference.

`ZFSet.mem_range`, a Mathlib declaration, exposed the consequence (13 August 2026; the Mathlib
commit of that export was not recorded). Raising the definitional-equality depth limit from
100,000 to 150,000 and 200,000 grew work linearly rather than approaching a verdict:

| depth limit | fuel | traversal steps | target time |
|---:|---:|---:|---:|
| 100,000 | 21,835,371 | 42,470,198 | 22.9 s |
| 150,000 | 32,752,239 | 63,703,888 | 57.2 s |
| 200,000 | 43,668,558 | 84,936,572 | 79.4 s |

The stack histogram stayed in a stable `IsDefEqCore` / spine / argument / binder cycle, and the
deepest compared pair grew another projection layer on every pass. With recursive eta disabled,
the same declaration, checked after the same prefix of the export, answered at depth 40 using
4,384 fuel, 6,941 traversal steps, and 4 ms. A higher global depth limit would only have
postponed the same exhaustion.

---

### F-007 — A large export can exhaust host memory before any verdict

**Class:** OPERATIONAL · **Recorded:** 13 August 2026, revised December 2026 · **Status:** an optional ceiling exists; nothing is imposed by default

A Mathlib replay on 13 August 2026 was stopped under host memory pressure and lost its final
verdict. The checker of the time only printed working-set memory after the run; the loader and
the checking loop had no limit of any kind, so a large export could grow the arenas faster than
an operator could react.

The first response (8bbd16a, 13 August 2026) made the CLI refuse to start without a memory
boundary and impose one itself: an 8 GiB default ceiling that no setting could raise, a reserve
computed from host memory, an admission estimate that rejected an input whose assumed 3× expansion
exceeded the headroom, a 64 MiB cap on a single NDJSON record, and a refusal to run at all on
Linux without a finite cgroup limit or on macOS. **All of that was removed in December 2026**
(c6291f6). None of those numbers was a hardware limit. They were guesses, and they stopped the
checker from starting on ordinary machines and from reading exports that a machine with enough
memory could check.

What exists now:

- **No ceiling by default.** How much memory an export needs is a property of the export; the
  operating system, a container or a `ulimit` already bound the process.
- **An optional ceiling.** Setting `DIESIS_MEMORY_LIMIT_BYTES` to a positive byte count asks for
  one. A value that does not parse, or that is below what the process already uses, is refused
  at start-up.
- **Enforcement** of a requested ceiling is by sampling process memory at intervals during
  loading, arena growth and checking, on every host; additionally by a Job Object memory limit
  on Windows and by `RLIMIT_AS` on Linux where it can be set. On other hosts sampling is the only
  enforcement, and sampling is cooperative, not a guarantee.
- **Reaching the ceiling is not a verdict.** The process exits with code `70` and prints a
  `RESOURCE-LIMIT` line with the phase, progress and byte counts, followed by `INCOMPLETE`. The
  export was not fully checked.
- The single-record limit of the reader is the largest array .NET can allocate, which is a real
  bound of the runtime.

The arena also reports the bytes it retains (node chunks, free-variable chunks, intern slots,
side tables, rollback metadata), separately from GC heap and working-set figures, and releases
whole chunks after a large declaration is rolled back. That is accounting and containment. It is
not a claim that any particular corpus completes in any particular amount of memory.

---

### F-008 — An inductive's indices and universe were read as written, not after reduction

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `inductive.cpp` · **Recorded:** 10 December 2026 · **Status:** fixed, 7fb330b (10 December 2026)

Diesis required an inductive's type to be a manifest telescope of exactly its parameters and
indices, ending in a literal universe. Lean's `check_inductive_types` reads less strictly: it
takes the first type's parameters as written (`get_params` in `elim_nested_inductive_fn`), but
puts the type in weak head normal form before and after every binder, counts the indices it
finds that way, and only then asks for a sort. A later member of a mutual family is read the same
way, and its parameter types need only be definitionally equal to the first member's.

The Mathlib export of Lean 4.36.0 (721,845 declarations) showed it. Mathlib declares

```lean
inductive Presieve.ofArrows ... : Presieve X
```

where `Presieve X` unfolds to `∀ ⦃Y⦄, Set (Y ⟶ X)`, and `Set _` to a function into `Prop`: two
indices, both behind definitions. Diesis rejected it with `BadTelescope: declared 6 parameters
and 2 indices but the type has 6 leading binders`. The roots of this class in the first 70,000
declarations were `Presieve.ofArrows` (50538), `Presieve.map` (50545), `HomRel.CompClosure`
(52423), `MorphismProperty.multiplicativeClosure` (52474), `ofHoms` (52475), `strictMap` (52479)
and `ObjectProperty.ofObj` (65575). Further on the same shape recurs (`Presieve.singleton`,
`SSet.innerHornInclusions`, `Quiver.FreeGroupoid.redStep` and others).
`Precoverage.ZeroHypercover.toPreZeroHypercover` (50543) and five others failed with "is not a
single-constructor type and has no projections"; each projects out of a structure that depends
on one of these inductives, and none fails once they are admitted.

A test in the suite asserted the stricter rule (`def T := Type; inductive I : T` rejected). It
now asserts acceptance, with the lines of `inductive.cpp` that decide it (253, 271, 276).

Admitting these declarations as Lean does exposed one more difference, recorded as F-014.

---

### F-009 — A declaration that failed left some of its constants admitted

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `add_inductive` · **Recorded:** 10 December 2026 · **Status:** fixed, c217c3e (10 December 2026)

Lean checks an inductive declaration against a copy of the environment and keeps the copy only
when every check has passed. Diesis admitted constants into the environment itself as it went:
the type formers before the constructors were checked, each constructor as soon as it was
checked, and in the driver the whole family before the driver's own comparison of the exported
recursors with the derived ones. A declaration rejected part way through therefore left type
formers, and sometimes constructors, admitted. Later declarations could mention them. The
report that this happened was confirmed by reading the code, and by tests that reject a single
inductive on its second constructor and a mutual family on its second member and then find
nothing of either in the environment.

The kernel now records what it admits during a declaration and withdraws it, with everything
kept about it, when the declaration fails. The driver opens an admission around its own checks,
so a family it refuses after the kernel accepted it is withdrawn too. The environment gained the
one removal this needs, and the memo tables are emptied when anything is withdrawn.

---

### F-010 — A constructor type could mention a constructor checked before it

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `declare_constructors` · **Recorded:** 10 December 2026 · **Status:** fixed, c217c3e (10 December 2026)

Lean declares the constructors of a declaration only after all of them have been checked, so
no constructor type can mention a constructor. In the single-inductive path Diesis admitted each
constructor as soon as it was checked, so the second constructor's type could mention the first.
The constructors are now admitted together after the last is checked, in both paths.

---

### F-011 — An occurrence of an inductive with other parameters was not always rejected

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `check_uniform_ind_occs` · **Recorded:** 10 December 2026 · **Status:** fixed, f1c3a83 (10 December 2026)

Lean requires every occurrence of a type being declared, in a constructor type as written, to be
applied to the declaration's own parameters (bound variables in place) and to exactly its
universe parameters; an occurrence applied to more arguments is searched inside. This runs
before the constructors are checked. Diesis checked only the conclusion and what weak head
normalisation leaves of each field, so three kinds of occurrence escaped:

- one that reduction erases, as in a field of type `(fun _ => Nat) (I Nat)`;
- one at other universe arguments;
- one nested in a container at other parameters, whose parameters are dropped when the
  auxiliary member is built. The Arena's `corner-cases/nested-nonuniform-param` is this case;
  Lean rejects it and Diesis accepted it. The Arena counts it as either answer being acceptable.

An existing test of a constructor that changes a parameter now expects this error instead of a
bad conclusion, because Lean raises it first (`inductive.cpp`, lines 118 to 152, called at line
1236).

---

### F-012 — Structure eta followed positivity, not Lean's syntactic recursion flag

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `is_rec` · **Recorded:** 10 December 2026 · **Status:** fixed, 5b75748 (10 December 2026)

F-006 gave eta only to non-recursive structures, and took "recursive" from the recursive fields
positivity found after weak head normalisation. Lean's `is_rec` is syntactic: a declared type
occurring anywhere in the type of a constructor field, as written. For
`structure S where x : (fun _ => Nat) S` reduction erases the occurrence, so Diesis granted eta
that Lean, and the export's own `isRec` flag, withhold. The Arena's
`corner-cases/vanishing-occurrence` has this shape. The flag is now computed as Lean computes it.

---

### F-013 — The right-hand sides of exported recursor rules were never compared

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `leanchecker --from-export` · **Recorded:** 10 December 2026 · **Status:** fixed, 7a32963 (10 December 2026)

The driver compared each rule an export states with the derived recursor's constructor and field
count, and never compared its right-hand side. Reduction uses only rules the kernel builds, so a
forged rule was never used, but an export Lean refuses was accepted: the first 276 lines of the
Arena's `rec-rule-wrong-arg`, which state `W.rec` with one wrong rule and nothing that uses it,
were accepted by Diesis and refused by Lean's checker with "Invalid recursor W.rec". The report
that rule right-hand sides were never compared was confirmed this way.

The kernel now derives each rule as `mk_rec_rules` writes it,
`fun params motives minors fields => minor fields hypotheses`, and the driver requires the stated
one to be the same term, with binder types allowed to differ only up to definitional equality, as
the recursor's own type is compared. Bodies are compared as terms and never by definitional
equality, under which a different rule could pass by proof irrelevance. On Init of Lean 4.36.0,
all 828 stated rules are the derived ones, 817 of them term for term.

---

### F-014 — A projection out of a structure whose sort was stuck was allowed

**Class:** BUG (this kernel) · **Judged against:** Lean 4.36 `infer_proj`, lean4#14807 · **Recorded:** 10 December 2026 · **Status:** fixed, d98a3cc (10 December 2026)

Lean's `infer_proj` asks `is_prop` of the structure's type, and `is_prop` calls `ensure_sort` on
the type of that type: if it does not reduce to a universe, the projection is an error. Diesis
treated such a type as "not a proposition" and allowed the projection, which may take data out of
a proof. The Arena's `bugs/proj-of-subst-prop` builds this. Diesis rejected it only because it
rejected an inductive the test relies on; once F-008 admitted that inductive as Lean does, the
test became a wrong acceptance. The projection now requires the sort, in the structure's check
and in the two field checks beside it. There is no unit test: the case needs a definitional
equality that is not transitive, and the export that builds it is 261 KB. The Arena test is the
regression test.

---

### F-015 — Bytes after a complete record on a line were ignored

**Class:** BUG (this reader) · **Judged against:** the export format, one record per line · **Recorded:** 11 December 2026 · **Status:** fixed (11 December 2026)

The reader parsed a line's record and stopped at its closing brace without looking at what came
next. Stray text after a record was accepted, and so was a second record on the same line, which
was dropped unread: the file was then reported as checked in full although one of its records had
never been looked at. `lean4export` writes neither, so no export it produced was affected, but a
file edited or damaged in that way should be refused. The reader now requires that only white
space follows the record, and refuses the file as malformed otherwise. Eleven unit tests cover each
record kind, the compact application record and trailing white space.

---

### F-016 — Built-in constants were trusted by name

**Class:** BUG (this kernel) · **Judged against:** Lean4Lean's `checkPrimitiveInductive` and `checkPrimitiveDef` (Lean 4.36), Tenet's negative corpus (`literal-type`, `primitive-body`) · **Recorded:** 11 December 2026 · **Status:** fixed, f544df8 (11 December 2026)

The kernel typed a numeral at whatever constant the file named `Nat`. It computed `Nat.add` and
the other accelerated operations on numerals whatever their declared bodies, and it typed and
expanded string literals with whatever `String`, `Char.ofNat` and `String.ofList` the file gave.
It also stripped `optParam`, `autoParam`, `outParam` and `semiOutParam` from recursor binder types
whatever their bodies. The driver bound all of these by name. Tenet's `literal-type` file declares
`def Nat : Prop := False` and then `def boom : False := 3`, and Diesis accepted it: a proof of
`False` with no axioms. A file whose `Nat.add` returns its first argument proved `P 4` from
`P (Nat.add 2 2)`. Lean's own kernel has the same property, as Lean4Lean's `divergences.md`
records: it relies on files importing its prelude.

Each of these names is now reserved before the first declaration. A declaration with a reserved
name is admitted only if it passes Lean4Lean's check, restated in C#: the inductives' exact shape
and constructors, and each operation's defining equations by definitional equality on free
variables. Diesis passes hypotheses where Lean4Lean passes proofs built from named lemmas. Every
other declaration of a reserved name is rejected. The kernel computes with a built-in, and gives a
literal a type, only after it has been admitted. [docs/design.md](design.md), section 3, lists
every name and its check, and where this is stricter than Lean.

Lean 4.36's declarations of all 24 built-ins pass. On Init the checked, failed and recursor counts
are unchanged, and the run burns 6,968 more units of reduction fuel than before (72,581,813 to
72,588,781, 0.01%). Nineteen
export-level tests (`BuiltinExportTests`) give the literal cases, the `2 + 2 = 4` proof, and Lean's
own built-in declarations with one operation's body replaced by another's or by a wrong one of the
right type. All 19 fail on the previous commit: nine of the files were accepted, and in the others
the wrong built-in was admitted and only a later theorem failed. All pass now. A twentieth gives
Lean 4.34's declarations of the 22 built-ins a Lean 4.34 project uses. Lean 4.34 builds
`Decidable` differently, and a first version of the checks, which expected Lean 4.36's
`Decidable.intro`, rejected Lean 4.34's `Nat.div`, `Nat.mod` and `Nat.bitwise`, and with them two
of the six libraries; it never reached a commit.
`BuiltinValidationTests` covers the other ways to declare a reserved name: as an axiom or opaque
constant, with another shape, in a mutual block, before its prerequisites, twice, withdrawn, or
under a look-alike name.

---

### F-017 — Types kept across declarations outlived a withdrawn constant

**Class:** BUG (this kernel) · **Judged against:** the kernel's own all-or-nothing admission · **Recorded:** 11 December 2026 · **Status:** fixed (11 December 2026)

The kernel keeps the type of a constant instance, and since the third round of speed work the
checked type of a closed term, from one declaration to the next. Both rest on the environment only
growing. It shrinks in one place: an inductive declaration that fails is withdrawn. The kept
entries were not dropped then, so a later declaration of the same name was answered with the
withdrawn one's types. No verdict depended on it, because a withdrawal follows a failed
declaration and a file with a failed declaration is never accepted; a caller that went on using
the checker after the failure could have been misled. Withdrawal now empties the kept tables with
the others. One unit test fails before the change and passes after it.

That repair was incomplete. One table was left out: the types of universe instances made since the
open mark. An inductive admission does not roll the term table back, so a family admitted next
under the same name with another type was answered with the withdrawn family's instance type
(`Sort 2` where `Sort 3` is right, in the test). Found on 13 December 2026 during a review of
other work, and repaired the same day: withdrawal empties that table too. A second unit test fails
before that change and passes after it. The reach is the same as above: no file's verdict rested
on it.

---

### F-018 — What a file states was compared more loosely than Lean compares it

Found on 25 December 2026 by breaking every condition of Lean's kernel source in a file of its own
and asking `leanchecker --from-export` of Lean 4.36.0, 4.37.1 and 4.38.0-rc1 about each. Every
version up to 1.7.2 accepted the following, and Lean refuses them:

- a constructor whose stated `numFields` is not its number of fields; with format 3.2.0 also a type
  whose stated `isRec` is wrong;
- a recursor whose type is equal to the derived one after computing and written differently, or whose
  universe is called something else than Lean calls it;
- a quotient constant likewise, an `Eq` that is not the equality type in a file without `Quot.lift`,
  and a file that gives the name of a quotient constant to another declaration;
- a family that mentions a name below `_nested`. That one was a known difference;
- a text that Lean's reader refuses: a key twice in one object, of which one value was taken, a
  member left out, for which the usual value was taken, a blank line, a number literal such as `+5`,
  and in format 3.2.0 table numbers that are not consecutive;
- a constructor, recursor, quotient constant or `Eq` with an equal universe written otherwise. The
  reader simplified `max u u` to `u`, and with it the difference was gone. It keeps levels as written
  now, and fills in parameters by Lean's own rules, because the recursor of a nested type shows them;
- an annotation (`mdata`) around a constructor's type or in a recursor. The reader drops annotations,
  so such a file is now left undecided.

The other way round, every version refused a name with a number of 2^63 or more and a definition with
a height of 2^31 or more. Lean takes any natural number for both.

Every version also refused a projection from a type with an index. Lean's kernel allows one up to 4.37:
its `infer_proj` asks for one constructor and as many arguments as there are parameters and indices. The
fields' types mention the parameters alone, so nothing else changes. Such a type still has no definitional
eta. Lean 4.38 gives it no projections.

None of the wrong acceptances lets a false statement be proved: the kernel uses its own recursors, its
own counts and its own quotient rule, and took none of this from the file. All are refused now, except
that a file with such an annotation is left undecided. The files are the rows of
`tests/Diesis.Tests/Rulebook/`.
