# `LeanSharp` — C# kernel design

Design targets, in priority order: **soundness**, **auditability**, **conformance instrumentation**,
**speed**. Speed is fourth and still matters — but it never buys a concession from the three above it.

Choosing .NET makes two things easy that are hard in a native language (the harness, the tooling) and
two things harder (trusted-base size, raw single-threaded throughput). This document is mostly about
not losing to the second pair.

---

## 1. Solution layout and trust base

```
LeanSharp.Core     TCB. AllowUnsafeBlocks=false. No third-party package references.
                 Expr/Level arenas, defeq, inductives, recursors, environment.
LeanSharp.Load     NDJSON reader, binary arena format, memory-mapped load.
                 The only project permitted `unsafe`, and only for the mmap view.
LeanSharp.Ref      Naive reference kernel. Same rules, ~10× shorter, ~10× slower.
LeanSharp.Kcp      Conformance harness, adapters, minimizer, corpus tools. Not trusted.
LeanSharp.Bench    BenchmarkDotNet.
LeanSharp.Tests    xUnit + FsCheck.
```

### TCB accounting, stated honestly

This is where .NET costs us, so it gets stated plainly rather than buried.

| In the trusted base | Size | Note |
|---|---|---|
| `LeanSharp.Core` | ~5k LOC target | The kernel. Auditable in a sitting. |
| BCL surface actually used | Small, and **enumerated** | `System.Numerics.BigInteger`, arrays, `Span<T>`, `Dictionary<,>`. **Banned in Core: LINQ, reflection, `dynamic`, serialization, culture-sensitive APIs.** Enforced by analyzer, not by review. |
| CoreCLR: GC, runtime | — | Unavoidable on a managed runtime |
| RyuJIT **or** the NativeAOT compiler | — | See below |
| `LeanSharp.Load` mmap path | ~40 lines of `unsafe` | **Opt-out.** `--no-mmap` uses `RandomAccess.Read` into pooled buffers and the TCB contains zero `unsafe`. |

Three mitigations, none of which is a denial that the base is larger than a native kernel's:

1. **NativeAOT removes the JIT from the checking-time trust base.** Under `PublishAot` no compiler
   runs while your proof is being checked; you trust an AOT compiler that ran earlier, over a
   reproducible build.
2. **JIT-vs-AOT differential is free assurance.** The full Mathlib check runs under both, and results
   must be identical. A disagreement is a runtime or codegen bug, and finding one would be a genuinely
   interesting result. x64-vs-ARM64 is a second free axis.
3. **Precedent:** trepplein runs on the JVM and is treated as a legitimate independent checker. The
   assurance value of an independent kernel comes from *implementation diversity*, not from trusted-base
   minimality — and diversity is exactly what a .NET implementation contributes.

---

## 2. Term representation

The single most consequential decision in the project, and the one where idiomatic C# is wrong.

**Not** a class hierarchy or a record-per-node `Expr`. A **chunked arena of unmanaged structs**
addressed by `uint`.

```csharp
public readonly record struct ExprId(uint Value);

[StructLayout(LayoutKind.Sequential, Pack = 4)]
public readonly struct Node
{
    public readonly byte  Tag;          // ExprKind
    public readonly byte  Binder;       // BinderInfo
    public readonly ushort Flags;       // HasFVar | HasMVar | HasLevelParam
    public readonly uint  LooseBVars;   // loose bvar range — the most valuable cached field
    public readonly uint  A, B, C;      // children / payload, interpreted per Tag
}                                       // 20 bytes, no references
```

### The one discipline that decides whether this works

**`Node` must contain no managed references, ever.** A `Node[]` of pointer-free structs is a *single*
object to the GC — it is never traced into. Put a `string`, an `object`, or a `BigInteger` in there and
the GC starts walking 10⁸ elements on every gen2 collection, and the project ends.

Names and literals therefore live in **side tables addressed by index**. Enforce it at compile time
rather than by vigilance:

```csharp
static void RequireUnmanaged<T>() where T : unmanaged { }
static void Guard() => RequireUnmanaged<Node>();   // fails to COMPILE if Node gains a reference
```

The `unmanaged` generic constraint is exactly the right tool: it is checked by the compiler, it costs
nothing, and it cannot be forgotten.

### Chunked, not one giant array

```csharp
const int BlockShift = 20;                 // 1,048,576 nodes ≈ 20 MB per block
const int BlockMask  = (1 << BlockShift) - 1;
Node[][] _blocks;

public ref readonly Node this[ExprId id] {
    get {
        uint v = id.Value;
        return ref _blocks[v >> BlockShift][v & BlockMask];
    }
}
```

Why chunked:

- Mathlib's expression table runs to ~10⁸ entries — ~2 GB of nodes. A single array that size needs
  `gcAllowVeryLargeObjects` and one enormous LOH allocation; **chunking removes that requirement
  entirely**, at the cost of a shift and a mask per access.
- Growth without copying 2 GB.
- ~100 long-lived LOH blocks that are allocated once and never freed — the friendliest possible shape
  for the GC.

**`ref readonly` returns are mandatory, not stylistic.** A 20-byte struct copy in the hottest loop in
the program is a real cost; `ref readonly Node n = ref arena[id]` has none.

### Hash-consing, and the binder-name trap

Intern every structurally identical node. The key deliberately **excludes binder names**:

```csharp
readonly record struct NodeKey(byte Tag, byte Binder, uint A, uint B, uint C);   // no name
```

Binder names are pretty-printing hints and must never affect equality. Including them destroys sharing
between `fun x => x` and `fun y => y` — and it is precisely the class of leak that produced the
historical trepplein/leanchecker divergence over anonymous binder names in inductives. Excluding them
puts us on the correct side of that divergence by construction.

With hash-consing, **physical equality is an integer compare and is a complete test for structural
α-equality** — the fast path that fires constantly inside `IsDefEq`.

Levels get the same treatment: separate arena, `LevelId(uint)`, hash-consed, normalization results
cached in a dense array indexed by input.

### Stack depth — worse on .NET than elsewhere

C# has no tail-call elimination, and the default main-thread stack on Windows is **1 MB** — eight
times smaller than Rust's default. Mathlib terms nest deep enough that this is a certainty, not a risk.

- `Instantiate`, `Whnf`, and `IsDefEq` use **explicit worklist stacks**. Non-negotiable from the first
  commit; retrofitting it later is a rewrite of the three functions that matter most.
- All checking runs on a worker started as `new Thread(work, maxStackSize: 512 * 1024 * 1024)`, as
  belt and braces for everything else.
- The CLI installs a resource budget before that worker starts. It reserves host memory, rejects an
  export whose conservative expansion exceeds current headroom, caps and byte-polls the loader,
  samples arena appends and checker work, and on Windows applies the process ceiling through a Job
  Object. The checker owns one 512 MB worker stack; the command dispatcher does not reserve a
  second wrapper stack. A resource stop is a distinct non-success result, not a logical type-check
  failure.
- CI includes a deep-term test at 10⁶ nesting depth that must not `StackOverflowException` — which is
  uncatchable in .NET and kills the process, so this test is a hard gate.

---

## 3. Emulation at zero runtime cost

The `--emulate` modes are an interface implemented by **empty structs**, passed as a generic type
argument. With a value-type type parameter the JIT specializes the method and inlines through the
constraint — no interface dispatch survives in the reduction loop.

```csharp
public interface IStrategy
{
    static abstract bool LevelLeq(LevelId a, LevelId b, ref Ctx ctx);  // complete vs incomplete imax
    static abstract bool StructEta { get; }
    static abstract bool NatAccel  { get; }
    static abstract bool FormatStrict { get; }
}

public readonly struct LeanCpp   : IStrategy { /* … */ }
public readonly struct Trepplein : IStrategy { /* … */ }
public readonly struct Maximal   : IStrategy { /* … */ }

static bool IsDefEq<TS>(ExprId a, ExprId b) where TS : struct, IStrategy { … }
```

Static abstract interface members plus a struct type argument is the modern C# idiom for exactly this,
and it is genuinely zero-cost. One dispatch happens at startup to pick the instantiation.

The interface is not designed in advance — it **grows one member per finding**, and is therefore the
machine-readable form of the conformance map.

---

## 4. Parallel checking, and one subtlety worth being precise about

**Pass 1 (sequential).** Walk declarations in export order. Check each declaration's *type* is a
well-formed type; add `name → (levelParams, type)` to the environment. Inductives are processed here —
positivity, universe constraints, recursor generation — and must stay sequential because they extend
the environment with generated constants.

**Pass 2 (parallel).** For each declaration with a value: infer the value's type, check it is defeq to
the declared type. Every dependency is present, so these are independent. `Parallel.ForEach` over a
range partitioner; this is the expensive pass, since checking proof terms dominates.

**The subtlety.** During pass 2, δ-unfolding may use the value of a constant whose own value has not
yet been validated. A *per-declaration* pass-2 verdict is really "valid, modulo its dependencies being
valid." The whole-run verdict is unaffected — if any declaration fails, the run fails — but
per-declaration reporting would be misleading if left there.

Fix: after pass 2, propagate failures along the dependency DAG, so a declaration is reported valid only
if it *and its transitive dependencies* passed. Cheap, and it makes per-declaration output honest — which
matters, because the conformance harness consumes exactly those per-declaration verdicts.

**Runtime configuration is part of the design, not deployment trivia:**

```xml
<ServerGarbageCollection>true</ServerGarbageCollection>
<ConcurrentGarbageCollection>false</ConcurrentGarbageCollection>
<TieredPGO>true</TieredPGO>
```

Server GC for the multi-core pass; background GC disabled because steady-state allocation is near zero
and its overhead buys nothing.

---

## 5. Loading: NDJSON once, binary arena thereafter

`lean4export` emits **NDJSON** — one JSON record per line, each defining an entry in the name, level or
expression table (`"in"` / `"il"` / `"ie"`), with all other references being integer indices. Records
include `mdata` (stripped) and `letE.nondep`. Grammar detail in
[`kernel-spec.md`](kernel-spec.md#8-import-lean-export-format).

Mathlib's export is large — plan for ~10⁸ expression entries and a file in the tens of gigabytes.

**Parse with `Utf8JsonReader` over a `PipeReader`, never `JsonSerializer.Deserialize`.** Deserializing
to POCOs allocates per record; at 10⁸ records that is the whole budget. A hand-written reader over
`ReadOnlySpan<byte>` allocates nothing and writes straight into the arena.

Two-stage loading:

1. **`.ndjson → .karena`**, once. Strict parse, full validation, then write the packed arena to disk.
2. **`.karena` memory-mapped** on every subsequent run. Parse cost drops to ~zero and residency becomes
   page cache the OS can evict. This is the difference between a 60-second load and a sub-second one on
   *every* harness run — and the harness runs constantly.

`--no-mmap` reads the same file via `RandomAccess.Read` into pooled buffers, for a zero-`unsafe` TCB.

**Parser strictness is a conformance surface, not plumbing.** The documented leanchecker bug was exactly
here: it skipped validating unused lines and accepted malformed input. Therefore: strict validation by
default, indices validated rather than trusted, unknown records rejected rather than ignored,
`SharpFuzz` on the reader from M0, and a malformed-input suite in the conformance corpus at L1.

---

## 6. `Nat` and `String` acceleration

`BigInteger` is a BCL type — no third-party bignum in the trusted base, which is a genuine advantage
over the alternatives.

But **`BigInteger` holds an internal array, so it is a managed reference and must never live in a
`Node`.** Literals go in a side table:

```csharp
readonly struct NatLit          // in the literal side table, not in Node
{
    public readonly ulong Small;      // used when Big is default
    public readonly BigInteger Big;   // only for values ≥ 2^64
}
```

`Node` stores a `uint` index into that table. The overwhelming majority of literals in real proofs are
small, so the `ulong` path keeps `BigInteger` out of the hot loop and out of most runs entirely.

Every accelerated operation (`add`, `sub`, `mul`, `div`, `mod`, `pow`, `gcd`, `beq`, `ble`, `decEq`,
`decLt`, `decLe`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`, `log2`) is trusted code standing in
for a definition. Each gets:

1. Exhaustive differential test against the unary interpretation on small inputs.
2. Property test against GMP at large inputs — **test-only, never shipped**.
3. A dedicated Stryker gate: mutating any accelerated op must be caught.

Use `unchecked` deliberately and document it, or `checked` and document that — silent overflow
semantics are exactly the kind of runtime-specific difference this project exists to surface.

---

## 7. Performance protocol

Numbers without a protocol are marketing. Every published figure carries:

- Pinned Lean toolchain, pinned Mathlib commit, hash of the export file
- Same machine, cold page cache, three runs, **median and spread** (not best-of-N)
- **Peak working set reported alongside wall-clock** — 2× faster and 4× fatter is not a win
- Single-threaded and multi-threaded figures reported separately; never quote a parallel number against
  another kernel's single-threaded one
- **Always labelled JIT or NativeAOT.** They are different programs with different startup and steady-state
  behavior, and conflating them is the easiest way to publish a misleading number.

Reference points: C++ kernel 1.0×, Lean4Lean 1.2–1.5×.
Targets: **≤1.5× single-threaded, ≤0.25× wall-clock on 16 cores.**

We are not claiming to match the C++ kernel single-threaded — `Whnf`/`IsDefEq` are branchy
pointer-chasing, the workload where a managed runtime concedes the most. Landing in Lean4Lean's
territory is the realistic and perfectly respectable bar.

**M0 gate:** if the arena spike is worse than 2.5× the C++ kernel on a reduction microbenchmark, fix
the data layout before writing anything else. `BenchmarkDotNet` for microbenchmarks per commit; full
Mathlib run nightly; both tracked with alerting on >5% drift.

---

## 8. Verification beyond testing

The .NET substitutions, and one of them is an upgrade:

| Purpose | Tool |
|---|---|
| Property testing | **FsCheck** — `Level.Leq` against a brute-force semantic model; `Instantiate`/`Abstract` round-trips |
| Mutation testing | **Stryker.NET** — CI gate on soundness-critical modules; **zero surviving mutants** |
| Fuzzing | **SharpFuzz** (libFuzzer) — the NDJSON reader and the arena deserializer |
| Mechanized proof | **Dafny** |
| Microbenchmarks | **BenchmarkDotNet** |
| Memory safety | Not needed — `AllowUnsafeBlocks=false` in Core makes it a compile-time property |

**Dafny is the interesting one, and it is better here than the Rust equivalent.** Kani does bounded
model checking; Dafny does full functional verification *and compiles to C#*. So the `Level`
normalization and `Leq` algorithms can be **written and proved in Dafny, compiled to C#, and used
directly** — no reimplementation, no drift between the verified model and the shipped code.

That matters because `Level` is where the one *known theoretical* divergence between kernels lives
(complete vs. incomplete `imax` case-splitting). Having a machine-checked implementation of exactly
that algorithm, in the shipping binary, is the highest verification value per unit of effort anywhere
in the codebase. Do it early — M6 at the latest, ideally alongside M0.

---

## 9. WASM — honest downgrade

.NET can target WebAssembly (Blazor / `wasm-tools`, with AOT), so a browser-hosted checker is
*possible*. It is not the artifact it would have been in Rust: expect a multi-megabyte runtime download
and materially worse throughput.

Treat it as a **stretch demo, not a headline deliverable**, and do not let it influence any design
decision. The embeddability argument for .NET is a different and stronger one: dropping an independent
Lean checker into an existing CI pipeline or service — which is where machine-generated proofs actually
need checking — is a NuGet reference.
