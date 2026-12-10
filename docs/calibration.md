# Calibration

**Rule: every claim about this kernel is calibrated against a synthetic set built to break it,
before it is calibrated against a library.**

A library is not a test suite. It is a collection of things that happened to be proved, and it
contains the shapes its authors needed — not the shapes a kernel gets wrong. Checking one measures
coverage. It does not measure correctness, and on its own it will tell you the kernel works when it
does not.

This project has three measured instances of exactly that. All three were measured on 29–30 July
2026 against exports from Lean 4.33.0-rc1; the counts are the counts of those runs, not of the
kernel as it is today.

| What the corpus said | What was true |
|---|---|
| `Init.Core`: 3,249 of 3,268 declarations checked, **zero failures** | an **unsound** large-elimination rule was live the whole time ([F-002](findings.md)) |
| `Init`: 57,335 checked, with a wall-clock time and a per-declaration average quoted beside it | **one declaration was 92% of all traversal work**, so every average was a measurement of one proof |
| every EXHAUSTED verdict reported up to then | was partly a statement about *which of two limits* was hit ([F-003](findings.md)) |

F-002 is the sharpest. The rule admitted a constructor field that merely *occurred inside* an index
rather than *being* one, which is unsound. Lean core's `Int.NonNeg` is exactly that shape — and
`Int.ofNat` is **injective**, so nothing false was derivable from it and the run above reported no
failure.
The corpus could not expose the bug. A synthetic case with a **non-injective** wrapper exposes it
in one declaration.

---

## What "does not fool us" means, concretely

A calibration set satisfies these or it is not a calibration set.

### 1. Adversarial, not representative

Cases are chosen because they are near a rule's boundary, not because they look like real proofs.
Representativeness is what a library already provides; there is no point buying it twice.

### 2. Both sides of every rule

Every rule gets a **must-accept** case and a **must-reject** case. A kernel that accepts everything
passes any accept-only suite, and a kernel that rejects everything passes any reject-only suite.
Neither is worth running alone.

### 3. Rejection for the *named* reason

A must-reject case asserts **which** check rejected it, not merely that something did. A case that
fails for an unrelated reason is worse than no case: it is green, it looks like coverage, and the
rule it was written for is untested. This is the rule that catches the most self-deception.

### 4. No lucky accidents

A case must not pass for a reason other than the one under test. Where a rule is about a value
being *determined* by something, the surrounding construction must be **non-injective**, so that
"determined" is actually load-bearing.

> `Foo (Int.ofNat n)` cannot distinguish a correct occurs-in-index rule from an incorrect one,
> because `Int.ofNat` is injective and both rules accept it.
> `Foo (n % 2)` distinguishes them, because `mk 0` and `mk 2` both prove `Foo 0`.

### 5. No dominant case

No single case may account for more than a set fraction of the set's total work. When one input is
90% of the measurement, the number reported is a property of that input, not of the kernel, and a
change that improves everything else by half will look like noise.

### 6. Fair sized

Large enough that a rule is exercised across its parameter space — binder depth, universe
polymorphism, index count, literal magnitude — rather than at one arbitrary point. A handful of
cases tests a handful of points and reports as though it tested a rule.

---

## The set must be shown to catch something

A calibration set that has never failed is unvalidated: it may be adversarial, or it may be a
set of cases that all pass for the same trivial reason. So each case is checked against the bug it exists
for, by **reintroducing the bug and confirming the set goes red**.

Done for F-002. Reverting the elimination rule to the occurs-in-index form it had, and running the
set as it stood on 30 July 2026 (68 cases; the transcripts in this document are from that day, and
the set has grown since):

```
Failed  Large_elimination_follows_the_index_not_the_occurrence(wrapper: "wrapped", expectLarge: False)
Failed! - Failed: 1, Passed: 67
```

Exactly one case, and the right one. The same bug had passed the **3,249 checked declarations of
`Init.Core`** (Lean 4.33.0-rc1) with zero failures.

### The validation step earns its keep on the second rule

Reintroducing a bug is worth doing even when you are confident, because what it catches is not
only a weak kernel — it is a **weak case**. The K-reduction group is the measured instance.

K applies to a proposition with one constructor and no fields. This kernel once set it from the
*subsingleton* test instead, which also permits a field that is pinned down by an index, and that
disagreed with Lean's exported K flag on 22 recursors (July 2026, Lean 4.33.0-rc1 exports; the
commit that records the count does not name the corpus). The calibration group opened with a seven-row matrix over
sort × constructor count × field count, including the Prop-with-a-field row that names the bug:

```
{ 0, 1, 0, true  }   // Prop, one constructor, no fields: K applies
{ 0, 1, 1, false }   // Prop, one constructor, WITH a field: it does not
...
```

That matrix looks like thorough coverage of the rule. Reintroducing the subsingleton form:

```
Passed!  - Failed: 0, Passed: 14
```

**All seven rows stay green against the bug they were written for.** The two rules only differ
when a field *is* an index, and every type in the matrix has zero indices — so "no fields" and
"subsingleton" coincide across the whole parameter space, and the matrix cannot see the difference
at any point in it. Adding one indexed proposition, `mk (d : D) : T d`, separates them:

```
Failed  K_does_not_apply_to_a_proposition_whose_field_is_an_index
Failed! - Failed: 1, Passed: 14
```

This is criterion 4 in the place it is hardest to notice. The lucky accident was not in a case
that looked thin — it was distributed across a matrix whose *size* read as rigour. Breadth along
the parameters you thought of is not coverage of the rule; it is coverage of those parameters, and
the discriminating parameter was the one that never varied.

### Two implementations agreeing is not evidence

The iota group compares the numeral path against the unary one — `Nat` literals reduced by native
arithmetic, versus `succ` chains reduced by ordinary iota. `NatOps` calls itself trusted code that
must "agree with the unary interpretation exactly", and nothing checked that, because `Init`
exercises the accelerated path constantly and the unary path almost never. The two are never run
on the same input.

Validating the group measured its blind spot exactly. Reintroducing an off-by-one in numeral
expansion reddens the agreement cases at every value except zero, as intended. But reintroducing a
*different* bug — dropping the induction hypothesis from the reduct — leaves **every agreement case
green**, because both paths route through the same iota and are wrong identically:

```
drop the recursive call  ->  Failed: 1, Passed: 15    (only the case that names the reduct)
```

A differential test can only see disagreement. It is blind, by construction, to anything the two
implementations share — which for two paths through the same kernel is most of the kernel. So the
group also pins one answer down absolutely (`the numeral zero takes the zero branch`) rather than
relating it to another computation. Cross-checking is worth doing and is not a substitute for
knowing what the answer should be.

The same run made the case for breadth again, cheaply: with minor-premise selection broken to
always pick the first minor, the three-constructor theory went red at `c1` and `c2` and stayed
**green at `c0`**. A single case written at the first constructor — the obvious one to write —
would have tested nothing.

Two of the criteria also caught their own author while this was being written. Criterion 3 —
assert *which* check rejected — failed four cases because the assertion expected the word "sort"
and the kernel says "Expected a type"; a weaker `Assert.Throws` would have gone green and tested
nothing. That is the criterion working on the person applying it, which is the only real test of a
methodology rule.

## Writing a case that does not fool you takes more than one attempt

Criterion 4 is easy to state and hard to satisfy, because the accident is usually somewhere you
were not looking. One case — *does proof irrelevance follow the sort, or the shape?* — took three
drafts, and each of the first two **passed for the wrong reason** and would have been recorded as
coverage.

| Draft | Construction | Why it proved nothing |
|---|---|---|
| 1 | two opaque inhabitants of a fieldless single-constructor type | Structure eta makes every inhabitant of such a type definitionally the constructor, in `Type` as much as in `Prop` — `Unit.ext (a b : Unit) : a = b` holds by `rfl`. The case could not tell irrelevance from eta, and reported a **correct** kernel as broken. |
| 2 | a type with one field, field values two opaque constants of a fieldless type | The field discriminates nothing if its *type* has one inhabitant. Same eta, one level down. Still red against a correct kernel. |
| 3 | a type with one field, field values the two constructors of a two-constructor type | The field can now distinguish, so `mk a` and `mk b` differ in `Type` and agree in `Prop`. |

The lesson is that **criterion 4 applies recursively** — to the shape under test, to the types of
its fields, and to the values put in them. A case is only as discriminating as its least
discriminating part.

Both failing drafts are kept in the test's comments rather than deleted, because the next person to
write an irrelevance case will reach for draft 1.

## What this does not replace

The library corpus stays, and stays first in the reporting, because it answers a different
question: *does this kernel handle what people actually prove?* Calibration answers *does this
kernel do the thing it claims when the input is trying to catch it out?*

A green calibration run with a red library run means the kernel is correct and incomplete. A green
library run with a red calibration run means the kernel is wrong and the library did not notice —
which, on the evidence above, is the failure that actually happens.
