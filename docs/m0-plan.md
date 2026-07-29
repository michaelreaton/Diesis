# M0 — first revision

The first revision of LeanSharp. Everything here is inside the trusted core or directly tests it.

**Goal of M0:** prove the data layout before anything is built on top of it, and get the one known
theoretically-divergent algorithm (`Level.Leq`) correct and property-tested from day one.

**Pinned:** Lean `4.32.2`, .NET SDK `10.0.300`.

---

## 1. Scope

**In:**

| Component | Project | Why it is in M0 |
|---|---|---|
| Interned `Name` table | Core | Everything references names by index; needed before either arena |
| `Level` arena, normalization, `Leq` | Core | Where the one *known theoretical* kernel divergence lives. Start at the interesting part |
| `Expr` arena: chunked, hash-consed, unmanaged `Node` | Core | The decision the whole project rests on. Must be validated now, not later |
| `Instantiate` / `Abstract`, iterative | Core | Hottest operation; the explicit-stack constraint shapes everything and cannot be retrofitted |
| Strict NDJSON reader | Load | Parser strictness is a documented conformance surface, not plumbing |
| Property/malformed/deep-term test suites | Tests | The acceptance criteria below |
| Arena + `Instantiate` benchmark | Bench | The M0 gate number |

**Out (deliberately):** `Whnf`, `IsDefEq`, `Infer`, inductives, recursors, quotients, literal
acceleration, the environment, KCP, emulation modes. All M1+.

## 2. Correction to the plan's M0 gate

`CSHARP-KERNEL-PLAN.md` states the M0 gate as *"≤2.5× C++ on a reduction microbenchmark."* That is
not checkable at M0, because M0 has no reducer — reduction arrives at M1. Leaving it would mean either
skipping the gate or building `Whnf` early just to measure it, and the whole point of the gate is to
test the **data layout** before more code sits on it.

**Corrected M0 gate**, measuring the thing M0 actually decides:

| Metric | Target | Rationale |
|---|---|---|
| Node construction + hash-cons | ≥ 20M nodes/sec, single thread | Load path throughput; a 10⁸-node export must build in minutes, not hours |
| Hash-cons hit rate on a realistic term mix | ≥ 50% | If interning is not collapsing terms, physical-equality fast paths will not fire later |
| `Instantiate` over a closed subterm | O(1), verified by benchmark shape | The `looseBVarRange == 0` bail-out is the single biggest win; if it does not show up flat, the cached field is wrong |
| `Node` size | exactly 20 bytes, unmanaged | The GC-invisibility property |
| Peak working set for 10M nodes | ≤ 400 MB | Extrapolates to ≤4 GB at Mathlib scale |

The C++ comparison moves to **M1**, where a reducer exists to compare.

## 3. File map

```
LeanSharp.sln
src/LeanSharp.Core/
  Name.cs            NameId, hierarchical interned names (str + num), thread-safe intern table
  Level.cs           LevelKind, LevelId, LevelArena: mk*, Normalize, Leq, Equiv, Instantiate
  Expr.cs            ExprKind, BinderInfo, ExprId, Node (20B unmanaged), ExprFlags
  ExprArena.cs       chunked storage, hash-consing, flag/looseBVar computation, ref readonly indexer
  Subst.cs           Instantiate, Abstract, Lift — all iterative
  Unmanaged.cs       compile-time `where T : unmanaged` guard on Node
src/LeanSharp.Load/
  ExportReader.cs    strict NDJSON reader over Utf8JsonReader
  ExportModel.cs     declaration records as read (axiom/def/theorem/opaque/inductive/quot)
  ExportError.cs     structured errors naming which validation fired
tests/LeanSharp.Tests/
  LevelSemanticTests.cs    brute-force model vs Leq, exhaustive + FsCheck
  LevelNormalTests.cs      normalization idempotence, hash-cons identity
  ExprArenaTests.cs        interning invariants, flags, looseBVarRange correctness
  SubstTests.cs            Instantiate/Abstract round-trips; 10^6-deep term must not overflow
  ReaderTests.cs           valid fixtures round-trip
  ReaderMalformedTests.cs  each malformed input rejected by the *intended* validation
bench/LeanSharp.Bench/
  ArenaBench.cs      construction, hash-cons hit rate, Instantiate shape
```

## 4. Acceptance

M0 is done when all of these are green in one run:

1. **`Level.Leq` matches a brute-force semantic model** over every assignment of ≤4 universe
   parameters to `0..4`, for a generated corpus of level expressions including nested `imax`.
   Evaluate both sides as integers under each assignment; symbolic and semantic answers must agree.
2. **`Leq` terminates** on adversarial nested `imax` — no divergence, bounded time.
3. **`Node` is exactly 20 bytes and unmanaged**, asserted at compile time and again at runtime.
4. **Hash-consing is sound**: structurally identical nodes intern to the same `ExprId`; binder names
   never affect identity (`fun x => x` and `fun y => y` are the same node).
5. **A 10⁶-deep term** survives `Instantiate` and `Abstract` without `StackOverflowException`.
6. **The reader ingests real exported Lean core** and round-trips it.
7. **Every malformed-input case is rejected**, and the test asserts *which* validation fired — a
   coincidental rejection masks a missing check.
8. **Benchmark numbers recorded** against §2.

## 5. Notes carried forward

- `Node` may never contain a managed reference. Names and literals live in side tables. This is
  enforced by `RequireUnmanaged<Node>()`, which fails the build, not by review.
- Binder names are excluded from the hash-cons key. Keep them in a side table, first-writer-wins.
- No recursion over term depth, anywhere, from the first commit.
- Core takes no third-party package reference and enables no `unsafe`.
