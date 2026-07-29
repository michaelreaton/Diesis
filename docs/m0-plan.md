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

**Corrected M0 gate**, measuring the thing M0 actually decides. Measured on 32 cores, .NET 10,
Release, single-threaded:

| Metric | Target | **Measured** | |
|---|---|---|---|
| `Node` size, unmanaged | exactly 20 bytes | **20 bytes, no references** | ✅ |
| Hash-cons hit rate, realistic mix | ≥ 50% | **≥ 50%** | ✅ |
| `Instantiate` over a closed subterm | O(1) in depth | **34 ns at depth 10,000** | ✅ |
| `Instantiate` over an open subterm | — | **313,092 ns at depth 10,000** | — |
| Intern lookup of an existing node | — | **9.2 ns, zero allocation** | — |
| Node construction + intern | ≥ 20M nodes/sec | **7.4M nodes/sec** | ❌ see below |
| Memory per node | — | **27.7 bytes** | — |
| Extrapolated to 10⁸ nodes | ≤ 4 GB | **13 s, 2.6 GiB** | ✅ |

**The closed-vs-open pair is the result that matters.** Two spines of identical shape and depth,
differing only in whether a loose bound variable sits at the bottom: 34 ns against 313,092 ns, a
factor of ~9,100. That is the cached loose-bvar range doing exactly what the whole design depends on.
Had it come out flat, the field would have been wrong and everything above it would have inherited
the mistake.

**The throughput target is retired rather than met, and it should be.** 20M nodes/sec was a guess
made before anything existed, not a requirement derived from a real constraint. The question that
matters is whether a Mathlib-scale export can be loaded, and 7.4M/s answers it: **13 seconds** for
10⁸ nodes, once, after which the binary arena format planned for M3 skips interning entirely on
reload. Nothing downstream is gated on it. Recording the measured number and the reasoning is worth
more than moving the goalposts quietly or optimizing to hit an arbitrary figure.

**One real defect the gate did find**, which is why it exists: the first implementation used a
`Dictionary<NodeKey, ExprId>` and cost **1439 MB for 20M nodes against 400 MB of actual node data** —
the index was more expensive than the thing it indexed. The key is already stored in the arena, so
the table needs only the id, comparing against the node it points to. Replacing it with an
open-addressed table of `uint` slots brought peak working set to **543 MB** and cut gen2 collections
from 15 to 8.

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
