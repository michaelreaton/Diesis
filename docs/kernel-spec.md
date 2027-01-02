# Kernel specification

The trusted core, with **no third-party dependencies**. The original target was about 5,000 lines;
`src/Diesis.Core` measures 8,952 lines in 18 files on 11 December 2026, of which 5,559 are
neither blank nor comment-only. Everything in this document sits inside the trust boundary; a bug
here can make the system accept a false theorem.

This document is the **language-independent theory** — universes, definitional equality, inductive
families, quotients, and the export format. It is written to be implementable in any host language,
and it is prescriptive: where this implementation does something different from what a section
recommends, the section says so. Implementation specifics for the C# kernel live in
[`design.md`](design.md); identifiers here follow C# casing for consistency with it.

The theory implemented is the Calculus of Inductive Constructions as used by Lean 4:
non-cumulative universe hierarchy, impredicative `Prop`, definitional proof irrelevance, inductive
families with generated recursors, and quotient types.

---

## 1. Universe levels

```csharp
enum LevelKind : byte
{
    Zero,
    Succ,   // A = operand
    Max,    // A, B
    Imax,   // A, B — equals Zero if B ≡ Zero, else Max A B
    Param,  // A = name index (universe-polymorphic parameter)
    MVar,   // elaboration only; must never reach AddDeclaration
}
```

`Sort 0 = Prop`, `Sort (u+1) = Type u`. `imax` is what makes `Prop` impredicative: the type of
`(x : A) → B` lives in `imax (univ A) (univ B)`, so a `∀` landing in `Prop` stays in `Prop`
regardless of how large `A` is.

**The hard part is deciding `l₁ ≤ l₂`.** It is decidable but the algorithm is not obvious, and it is
easy to get subtly wrong. Structure it as:

1. Normalize: flatten nested `max`, sort and dedup operands, collect the numeric offset (`succ`
   chains) into an integer, apply `max a a = a`, `max a (a+k) = a+k`.
2. `leq(l₁, l₂, diff)` recurses with an integer offset. Cases on `succ`, `max`, `param`, `zero` are
   structural.
3. `imax` on either side requires **case analysis on whether the second argument is zero**: pick the
   `imax`'s second argument `p` (necessarily a `param` or `mvar` once normalized), and check both
   substitutions `p := zero` and `p := succ p`. Both must hold.

`l₁ ≡ l₂` iff `l₁ ≤ l₂ ∧ l₂ ≤ l₁`.

**Testing:** property-test `leq` against a brute-force model — enumerate all assignments of the
level parameters to `0..N`, evaluate both sides as integers, and confirm the symbolic answer matches
the semantic one. Also confirm `leq` never diverges on adversarial nested `imax`.

---

## 2. Terms

```csharp
enum ExprKind : byte
{
    BVar,     // A = de Bruijn index
    FVar,     // A = free-variable id (local context)
    MVar,     // elaboration only
    Sort,     // A = LevelId
    Const,    // A = name index, B = index into the level-list table
    App,      // A = fn, B = arg
    Lam,      // A = name, B = type, C = body   (+ Binder field)
    ForallE,  // A = name, B = type, C = body   (+ Binder field)
    LetE,     // A = name, B = type, C = index into a (value, body) side table
    Lit,      // A = index into the literal side table — Nat or String
    Proj,     // A = struct name, B = field index, C = struct expr
}
```

The kernel is implemented as a flat arena of tagged, pointer-free structs rather than a class
hierarchy — see [`design.md`](design.md). That is a performance decision for exports with a very
large number of nodes, but it also has a semantic benefit: with no discriminated-union
sugar to lean on, every field's meaning is written down here, in one table, which is exactly what an
under-specified interchange format needs.

De Bruijn indices for bound variables; locally-nameless free variables (`fvar`) for anything the
type checker has entered the binder of. Binder names are *hints only* and never affect equality.

### 2.1 Cached data — not optional

Every node carries a precomputed, packed 32-bit field plus a hash. Without these the checker is
quadratic in practice.

| Field | Why |
|---|---|
| `hash` | hash-consing, defeq memo keys, discrimination trees |
| `looseBVarRange` | `Instantiate` can stop descending into closed subterms — the single biggest win |
| `hasFVar` | abstraction/lifting can skip whole subtrees |
| `hasMVar` | instantiation of assigned metas can skip closed-under-mvar subtrees |
| `hasLevelParam` | universe instantiation can skip subtrees |
| `id` | dense integer id from the hash-cons table; use it as a memo key instead of the object |

**Hash-consing** (intern every structurally-identical node to a single object) buys physical
equality as an O(1) fast path in `IsDefEq`, which fires constantly on real terms. Combine with an
interned `Name` table so name comparison is an integer compare.

### 2.2 Instantiation

`Instantiate(body, args)` — substituting for the outermost bound variables — is the hottest
operation in the kernel. Requirements:

- Bail out immediately when `looseBVarRange == 0`.
- Memoize per call by node `id`.
- **Iterative, not recursive.** Library terms nest deeply enough to exhaust a default thread stack
  (1 MB for the main thread on Windows, typically 8 MB on Linux), and most managed and systems
  runtimes give no tail-call guarantee. Use an explicit worklist/continuation stack in
  `Instantiate`, `Whnf`, and `IsDefEq`. This constraint shapes the entire kernel; adopt it from line
  one rather than converting later.

  *This implementation follows the recommendation only in part.* Substitution and the other term
  traversals in `Subst.cs` use explicit worklist stacks. `Whnf` and `IsDefEq` recurse on the machine
  stack: the CLI runs the check on a worker thread with a 512 MiB stack, and the kernel asks the
  runtime on every call whether enough stack remains. When it does not, the declaration gets "no
  verdict" rather than a rejection. Lean's kernel bounds its recursion by stack space in the same
  way. See [F-005](findings.md).

---

## 3. Reduction

`Whnf(e)` reduces to weak head normal form under:

| Rule | Description |
|---|---|
| **β** | `(fun x => b) a  ↝  b[a]` |
| **ζ** | `let x := v; b  ↝  b[v]` |
| **δ** | unfold a `const` to its definition (respecting reducibility) |
| **ι** | recursor applied to a constructor application; likewise `Quot.lift`/`Quot.ind` on `Quot.mk` |
| **proj** | `proj i (ctor a₁ … aₙ)  ↝  aᵢ` |
| **η** | `fun x => f x  ≡  f` (a defeq rule, not a reduction) |
| **struct η** | `s ≡ mk s.1 … s.n` for structures |
| **proof irrelevance** | `h₁ ≡ h₂` whenever both have the same type `p : Prop` |
| **literal** | accelerated `Nat`/`String` operations, § 6 |

Cache `Whnf` results keyed by node `id`, invalidated only when the environment grows.

### 3.1 Definitional equality

**`IsDefEq` is not a decision procedure, and the spec must not be written as though it were.**
Four facts govern everything below, and getting them wrong produces a plan that promises the
impossible:

- **Typechecking in Lean is undecidable.** What a kernel implements is a decidable *underapproximation*
  of the declarative typing judgment.
- **Reduction is not Church–Rosser.** So there is no normal-form route to deciding defeq; the
  algorithm is a heuristic that is sound but incomplete.
- **The implemented relation is not transitive**, and consequently **subject reduction fails**.
- **Strong normalization is false** — there is a counterexample via reduction of proofs (Abel and
  Coquand, "Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant
  Propositional Equality", *Logical Methods in Computer Science* 16(2), 2020), and it affects defeq
  checks even at ordinary types.

The practical consequence: the conformance target is *behavioral* — what the reference kernel accepts
— not "the set of true typing judgments." Two sound kernels may legitimately disagree, and the
algorithm below is a good approximation, not a specification of truth. Because non-termination is
reachable, a checker must be able to stop without an answer: Lean's kernel does so when the stack or
the memory runs out or the caller interrupts it, and so does Diesis. A step ceiling is a choice for
the caller to make, not a part of the type theory.

Given that, `IsDefEq(a, b)` is where the checker spends its time. Order the strategies by cost:

1. Physical equality (free, thanks to hash-consing).
2. Cached `(idₐ, id_b)` result, both directions.
3. Structural comparison without unfolding, recursing on children.
4. Whnf both sides *without* δ, retry.
5. **Lazy delta**: if both heads are constants, unfold the one with the greater definition height
   (more recently defined) first — unfolding both eagerly is the classic performance cliff. If the
   heads are the *same* constant, first try congruence on the arguments and only unfold if that
   fails.
6. η-expansion, structure-η, proof irrelevance, literal normalization.
7. Unit-like and subsingleton special cases.

Proof irrelevance requires inferring the type of both sides and checking it is a `Prop` — do it
lazily, only after cheaper routes fail, since type inference is not free.

---

## 4. Inductive families

Declaring an inductive type is the most intricate kernel operation. Given parameters, indices,
a resulting sort, and constructors:

1. **Well-formedness** — the type former's telescope is a sequence of params then indices ending in
   a `Sort`; every constructor's type ends in the type former applied to the same params and some
   indices.
2. **Strict positivity** — the type being defined may not occur to the left of an arrow in a
   constructor argument, except as the *conclusion* of a nested `→`. Rejecting non-strictly-positive
   definitions is what stops `data Bad = C (Bad -> Bad)` from producing a fixed point of the
   identity, and thence `False`. This check must be exactly right; put adversarial cases in the
   negative corpus.
3. **Universe constraints** — every constructor argument's universe must be `≤` the declared
   resulting universe, with the `Prop` case handled by `imax`.
4. **Recursor generation.** Build the eliminator: motive, one minor premise per constructor, major
   premise, plus the ι-rules. For each constructor argument that is recursive, the minor premise
   gets an extra induction-hypothesis argument.
5. **Elimination restriction.** An inductive in `Prop` may normally only eliminate into `Prop`
   (otherwise proof irrelevance lets you extract data from a proof and derive a contradiction). The
   exception is **subsingleton elimination**: a `Prop` with at most one constructor, all of whose
   non-parameter arguments are themselves proofs or appear in the conclusion's indices, may
   eliminate into any sort. `Eq`, `False`, `And` (of props), and `Acc` rely on this. Computing this
   predicate correctly is essential — too permissive is unsound, too strict breaks `Eq.rec` and
   therefore everything.
6. **Mutual and nested inductives.** Mutual families share params and are eliminated by a family of
   recursors over a common motive telescope. *Nested* inductives (`Tree` containing `List Tree`) are
   compiled down to mutual inductives by generating auxiliary types that specialize the nesting
   container, then transported back.

   *In this implementation* (`AddInductiveFamily` in `TypeChecker.Inductive.cs`, December 2026)
   nesting is handled the way Lean's kernel handles it: each nested occurrence `J As` becomes an
   auxiliary member of the family, found in pre-order from left to right, together with the rest
   of `J`'s own mutual block; the enlarged family is checked as a mutual one, and its recursors
   are derived by the kernel and compared with the exported ones (the auxiliary recursors are
   named `<first member>.rec_1`, `.rec_2`, …). The README records which corpora this path has
   been run against.

---

## 5. Quotients

Four constants, added as a unit and only if `Eq` is already present:

```
Quot       : {α : Sort u} → (α → α → Prop) → Sort u
Quot.mk    : {α : Sort u} → (r : α → α → Prop) → α → Quot r
Quot.ind   : {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} →
             ((a : α) → β (Quot.mk r a)) → (q : Quot r) → β q
Quot.lift  : {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β) →
             ((a b : α) → r a b → f a = f b) → Quot r → β
Quot.sound : ∀ {α r} (a b : α), r a b → Quot.mk r a = Quot.mk r b
```

The ι-rule the kernel must implement: `Quot.lift f h (Quot.mk r a)  ↝  f a`, and likewise for
`Quot.ind`. `Quot.sound` has no computational content — it is the axiom.

---

## 6. Literal acceleration

Unary `Nat` is unusable at scale, and `decide`-style proofs depend on the kernel computing
arithmetic fast. Represent `Nat` and `String` literals as a dedicated `lit` node and special-case a
fixed list of operations in `Whnf`: `add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`, `ble`,
`decEq`, `decLt`, `decLe`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`, `log2`.

Three non-negotiable rules:

1. **Every accelerated operation must be provably equal to unfolding the actual definition.** This
   is trusted code standing in for a definition; a mismatch is an unsoundness. Differential-test each
   one against the unary interpretation on small inputs, exhaustively. "The actual definition" is the
   one in the file, and a file may give the name any declaration. So match a constant by name only
   after its declaration has been checked to be the built-in. Give a literal a type only once `Nat`
   (or, for strings, `Char.ofNat` and `String.ofList`) has passed that check. Reject any other
   declaration of a reserved name. Lean's C++ kernel does not do this; Lean4Lean's
   `checkPrimitiveInductive` and `checkPrimitiveDef` do. The checks Diesis performs, and the names
   they cover, are listed in [design.md](design.md), section 3, "Built-ins".
2. `lit (Nat n)` must be definitionally equal to the corresponding `Nat.succ (… Nat.zero)` term, so
   the kernel converts on demand when a literal meets a constructor pattern.
3. **Hybrid numeric representation:** the overwhelming majority of `Nat` literals in real proofs are
   small. Store a machine word below 2^64 and promote to a bignum above, behind one accessor so the
   rest of the kernel never sees the distinction. Literals live in a **side table**, never inline in a
   term node — a bignum carries an internal array, and an object reference inside a node would defeat
   the arena design.

---

## 7. Environment and declarations

```ts
type Declaration =
  Axiom       (Name, LevelParams, Type)
  Definition  (Name, LevelParams, Type, Value, Hints, Safety)
  Theorem     (Name, LevelParams, Type, Value)
  Opaque      (Name, LevelParams, Type, Value)
  Inductive   (Name, LevelParams, NumParams, NumIndices, Type, Ctors, IsRec, IsNested)
  Quot
```

A kernel needs one entry point per kind of declaration, and none of them may trust its caller. In
this implementation `TypeChecker` has three that a checker uses:

- `AddDeclaration` for axioms, definitions, theorems and opaque constants: checks the universe
  parameters are distinct and that only declared ones are mentioned, checks the declared type is a
  type (a proposition, for a theorem), infers the value's type and checks it is defeq to the
  declared type.
- `AddInductiveFamily` for an inductive block (`AddInductive` is the single-type form): runs the
  checks of § 4, adds the types and constructors, and derives the recursors.
- `AddQuot` for each of the four quotient constants: the stated type must be the canonical one of
  § 5, and `Eq` must already be present with its expected shape.

Each adds to the environment or throws a structured error. `Env.Add` itself checks
nothing. None of this is public: another program checks with `Diesis.Kernel`.

A design with persistent (structurally shared) environments would let checking fork, backtrack and
run on several threads from consistent snapshots. This implementation does not do that: the
environment is a mutable dictionary keyed by name id, and checking is single-threaded.

**Axiom tracking** is a first-class kernel feature, not a tool: for every declaration, compute the
transitive set of axioms it depends on. Users must be able to ask "does this proof use
`Classical.choice`?" and — critically — "does this proof use `sorryAx`?" A proof assistant without
this cannot be trusted in practice.

---

## 8. Import: Lean export format

`lean4export` emits **NDJSON** — one JSON record per line, each defining an entry in
the name, level or expression table. This section describes format version **3.1.0**, the only
version this reader accepts; the exports it has been run on were produced with Lean 4.33.0-rc1
(July–August 2026) and Lean 4.36.0 (December 2026). The file carries a `meta` record naming the
exporter, the format version and the Lean version; a file with no `meta` record, or with a format
version other than 3.1.0, is refused (the reader does not check that the record comes first). The defining index is carried by `"in"` / `"il"` / `"ie"`
respectively; every other reference is an integer index into those tables. (Earlier Lean 3-era
material describes a line-oriented `#NS` / `#EA` format — that is **superseded**; the authority is
`format_ndjson.md` in the `lean4export` repository.)

```jsonc
{"str":{"pre":<name>,"str":"foo"},"in":<idx>}          // Name.str
{"num":{"pre":<name>,"i":<int>},"in":<idx>}            // Name.num
{"succ":<level>,"il":<idx>}                            // Level.succ
{"max":[<level>,<level>],"il":<idx>}                   // Level.max
{"imax":[<level>,<level>],"il":<idx>}                  // Level.imax
{"param":<name>,"il":<idx>}                            // Level.param
{"bvar":<int>,"ie":<idx>}
{"sort":<level>,"ie":<idx>}
{"const":{"name":<name>,"us":[<level>,…]},"ie":<idx>}
{"app":{"fn":<expr>,"arg":<expr>},"ie":<idx>}
{"lam"|"forallE":{"name":…,"type":…,"body":…,
                  "binderInfo":"default"|"implicit"|"strictImplicit"|"instImplicit"},"ie":<idx>}
{"letE":{"name":…,"type":…,"value":…,"body":…,"nondep":<bool>},"ie":<idx>}
{"proj":{"typeName":<name>,"idx":<int>,"struct":<expr>},"ie":<idx>}
{"natVal":"<digits>"} | {"strVal":"…"}                 // Expr.lit
{"mdata":{"expr":<expr>,"data":{…}},"ie":<idx>}        // stripped by the kernel
```

Declarations: **Axiom** (`name`, `levelParams`, `type`, `isUnsafe`), **Definition** (+ `value`,
`hints`, `safety`, `all`), **Opaque**, **Theorem**, **Quotient** (`kind`: type|ctor|lift|ind), and
**Inductive**, which groups `types` (`InductiveVal`), `ctors` (`ConstructorVal`) and `recs`
(`RecursorVal`).

Three consequences worth acting on:

1. **The export ships recursors.** A checker may either trust the exported `RecursorVal` or
   **regenerate it and compare α-equivalence** — which is a free, deterministic, exact-match test
   covering every inductive including the nested ones. Do the latter. It is the cheapest
   high-signal test available and it exercises the hardest code in the kernel.
2. **`mdata` must be stripped** outside inductive types and quotient constants, where Lean sees it, and `letE.nondep` handled; both are easy to overlook and both are
   real records in the current format.
3. **`isUnsafe` / `safety` must be honoured** — unsafe declarations are not to be admitted to a
   checking run as though they were verified.

The format evolves across Lean releases, so a reader is written against one toolchain version and
re-verified against `format_ndjson.md` when it moves. Other independently written checkers are useful
behavioural reference points — the [Lean Kernel Arena](https://arena.lean-lang.org) lists them and
publishes each one's verdict on a shared set of tests; `lean4checker` is **not** one — it re-runs
Lean's own kernel and is a tamper check rather than an independent checker.

**Parser strictness is a conformance surface, not plumbing.** The documented leanchecker/trepplein
divergence included a case where one checker skipped validation of unused lines and accepted
malformed input the other rejected. Validate indices rather than trusting them, reject unknown
records rather than ignoring them, fuzz the reader, and keep a malformed-input suite. Stream the file
— Mathlib's export will not sit comfortably in one heap.

---

## 9. Testing strategy for the kernel

The kernel is the product, so its test plan is the project's quality plan. The list below is what
a kernel should be held to, not an inventory of this repository: the suite here is xUnit tests in
`tests/Diesis.Tests` plus the `Diesis.Ref` cross-check, and it has no random-term fuzzer (item 5)
and no property-testing library.

1. **Positive, at scale:** re-check all of exported Mathlib. This is the acceptance test for a
   kernel that claims to be usable; the README records which corpora this one has been run on and
   with what result. Track wall-clock as a regression metric from the first day it passes.
2. **Negative corpus:** `Type : Type`; Girard/Hurkens paradox encodings; non-strictly-positive
   inductives; large elimination from a non-subsingleton `Prop`; ill-scoped de Bruijn indices;
   recursors with wrong motives; universe-parameter arity mismatches; `Quot.lift` with a
   non-respecting function. Each must be rejected, and the test asserts *which* check rejected it —
   otherwise a coincidental rejection masks a missing check.
3. **Differential:** every accelerated literal operation vs. its unary definition, exhaustively on
   small inputs.
4. **Property-based:** `Level` `≤` vs. brute-force semantics; hash-consing invariants; `Instantiate`
   ∘ `Abstract` round-trips; `Whnf` idempotence on head position.
5. **Fuzzing:** generate random well-scoped terms and assert the checker terminates with a decision
   (no hangs, no stack overflow, no `undefined` escaping).
6. **A second implementation.** Once stable, a deliberately naive, slow, obviously-correct checker
   (no caching, no acceleration, no lazy delta) run in CI over a sample — disagreement between the
   fast and slow kernels is a bug in the fast one, and this catches exactly the optimization bugs
   that the Mathlib run can miss.

---

## 10. Trust base

State it plainly, because users will ask:

- The kernel source (`src/Diesis.Core`, about 5,200 lines of code excluding blanks and comments on
  10 December 2026).
- The host language's compiler and runtime. For the .NET implementation this is the larger entry;
  [`design.md`](design.md) describes the solution layout and what the kernel depends on.
- For imported results: the export-format reader, plus the assumption that Lean's exporter faithfully
  serialized what Lean elaborated. Note that this does *not* require trusting Lean's kernel — we
  re-check every declaration ourselves. That is the whole point of the import path.

Worth being blunt about the last one: this list is what an *independent* checker buys you. Everything
on it is disjoint from Lean's own trusted base except the exporter, which is why a disagreement
between this kernel and Lean's is informative rather than merely embarrassing.
