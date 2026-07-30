# Continuance plan

Where this stands and what to do next, written to be picked up cold. Everything below is
measured unless it says otherwise.

---

## 1. State

`main` at `6602421`. Everything described here is merged.

Against **all of `Init`** — 57,977 declarations from `lean4export` 3.1.0 / `leanprover/lean4:v4.33.0-rc1`:

```
Checked     57,335   definitions, theorems and opaques verified
Assumed         19   axioms, quotients, and inductive machinery
Failed          12   all cascade, from the four below
Budget           4   exceeded their fuel
Depth           93   deepest IsDefEq nesting, against a limit of 100,000
Arena    6,372,343   nodes (6,136,571 loaded, 0.04x growth)
Memory       1,514   MB working set
Total       57,370   in 498.2s (115/s)

Inductives     614   checked (mutual or nested, still assumed: 1)
Recursors      592   of 614 generated identically to Lean's own
K flags        614   of 614 agree with Lean's
Tests          112
```

`Init.Core`, the M2 corpus, is 3,268 of those and still checks with **zero** failures.

### Reproduce

```bash
dotnet run -c Release --project bench/LeanSharp.Bench -- --check-export <export.ndjson>
```

Exports are produced by `lean4export` — see §5. Diagnostics:

| Switch | Does |
|---|---|
| `--show <export> <Name>...` | prints what the export says about constants, without checking |
| `LEANSHARP_TRACE=<Name>` | explains one declaration's failure, then stops. Turns rollback off |
| `LEANSHARP_ROLLBACK=0` | keeps reduction debris (see §4) |
| `LEANSHARP_FUEL=<n>` | per-declaration step budget, default 50,000,000 |
| `LEANSHARP_FALLBACK=<n>` | normalize-both-sides depth, default 4. `0` disables |
| `LEANSHARP_CROSSCHECK=1` | second pass with the naive kernel |
| `LEANSHARP_PROBE=<Nat.fn>` | reduces `fn x (Nat.succ y)` in isolation |

---

## 2. M3, against its stated criteria

The plan's M3 row asks for: nested inductives, binary arena + memory-mapped load, parallel pass 2,
NativeAOT publish; **all of Mathlib checks clean**, fast and naive kernels agree on all of Mathlib,
JIT and NativeAOT builds agree, wall-clock and peak working set tracked.

| Criterion | State |
|---|---|
| wall-clock and peak working set tracked | done — and the **≤1.5× speed gate is missed at ~9×**, see [`performance.md`](performance.md) |
| **JIT and NativeAOT builds agree** | **done** — every verdict identical over all of `Init` |
| all of Mathlib checks clean | **not attempted** — `Init` is a waypoint, not this |
| naive kernel agrees on all of Mathlib | not attempted; agrees on `Init.Core` |
| nested inductives | not started (#22); one family, `Lean.Syntax`, is still trusted |
| binary arena + memory-mapped load | not started |
| parallel pass 2 | not started |

The AOT differential came with a result worth carrying forward: the two code generators agree on
every verdict, but the native build is **2× slower and uses 2× the memory** on `Init` while being
2.6× *faster* on `Init.Core`. Publish native for startup-dominated work, run the JIT for a
library. Details and the likely cause in [`m3-status.md`](m3-status.md).

`Init` being clean is not M3. It is the evidence that the kernel is ready to be pointed at Mathlib.

---

## 3. What to do next, in order

### (a) Export Mathlib and run it — the highest-information next step

Memory was the blocker and is fixed: 0.04× arena growth means the checker's footprint is now
roughly the size of the export, not a multiple of the work. Mathlib is the first corpus that
exercises the loader at a scale nothing else does, and it is where M3's actual criteria live.

Expect the export itself to be the first problem. `Init` is 332 MB of NDJSON and takes ~5s to
parse; Mathlib is roughly an order of magnitude more, which is where the binary arena and
memory-mapped load stop being optimizations.

Expect new declaration shapes, particularly **mutual inductives**, which `Init` did not contain and
which currently fall to the trusted path.

### (b) Nested and mutual inductives (#22)

One family, `Lean.Syntax`, has its recursors taken from the export rather than generated, and
nested positivity is not verified. Every constant admitted this way is marked trusted and appears
in the axiom closure of anything using it, so the claim is honest — but it is a claim, and moving
it to checked removes it from every closure.

### (c) ~~The JIT/NativeAOT differential~~ — done

The driver now lives in `src/LeanSharp.Cli`, which references only `Core`, `Load` and `Ref` and
publishes with NativeAOT. Run
[`scripts/aot-differential.ps1 -Export <file>`](../scripts/aot-differential.ps1).

Two environment facts, both of which cost time to discover:

- `dotnet publish -p:PublishAot=true` on `bench/LeanSharp.Bench` **cannot work** — BenchmarkDotNet
  drags in `System.Management`, which is not AOT-compatible, and ILC fails the publish on it.
- Without `vswhere.exe` on `PATH`, ILC builds its **linker command line out of the error text**
  from the failed `vswhere` call and dies on a syntactically invalid invocation. Add
  `C:\Program Files (x86)\Microsoft Visual Studio\Installer`. The script does this.

### (d) The open findings

- **#26 / F-004** — the whnf fallback buys 5,928 declarations and costs 4. Characterized, not
  repaired; see §4. Settling it needs Lean's own C++ kernel behaviour, and the toolchain does
  **not** ship that source (`~/.elan/toolchains/*/src/lean/kernel` is empty). It needs the lean4
  GitHub repository.
- **22 recursor differences**, up from 5 at `Init.Core`. Four are F-001. The rest include a
  **universe** mismatch shape that did not occur in the smaller corpus and is uncharacterized.
  This is conformance-map material and nobody has looked at it.

---

## 4. Traps already paid for

Do not re-learn these.

**A rolled-back `ExprId` aliases, it does not dangle.** The ids are handed out again, so a
retained reference silently becomes a different term. Two callers broke this within an hour of the
rule being written: a diagnostic holding the unary-chain producer, and `TypeCheckException`'s two
term references.

**Now enforced (#27).** Anything that remembers a term across declarations holds a `TermRef`,
which records the arena's rollback epoch at capture and answers `TryResolve` accordingly. Both
sites above are converted, and the two hand-maintained invalidations they needed — `ForgetTerms`
and `DropScratchDiagnostics` — are deleted. The rule for new code is now a type, not a paragraph:
**do not put a bare `ExprId` in a field that outlives a declaration.** If you do, nothing will tell
you, which is exactly the situation `TermRef` exists to end.

One thing the old code got wrong that is worth naming, because it is the failure mode of
hand-maintained invalidation rather than a slip: the diagnostic's validity flag was *set* from the
chain length (`chain >= 1024`) and *cleared* from the rollback site. Liveness and interestingness
had been run together in one boolean, and only the clearing half was about liveness at all.

**Debris is concentrated in the declarations that do not finish.** Exempting failures from
rollback to protect their diagnostics sounds free and is not: four fuel-exhausted declarations
produced 231 million of 237 million surviving nodes.

**The step budget is not a stack guard.** `IsDefEq` and friends recurse on the CLR stack;
`StackOverflowException` is uncatchable and takes the process with it. Raising `LEANSHARP_FUEL`
without thinking will convert an honest EXHAUSTED into a dead process. F-003.

**`LEANSHARP_FUEL=2000000000` reached a 12.5 GB working set without resolving anything.** Do not
diagnose the four exhausted declarations that way.

**A conformance verdict of EXHAUSTED is not FALSE.** The four-valued answer is the point of the
protocol; anything that returns `false` because it ran out of room manufactures a false rejection.
This is why F-004 is left open rather than patched.

**Reasoning about which rule is missing has failed every time it was tried** — seven hypotheses
across M2 and M3, all wrong, including three stated with confidence. Every defect was found by
building a diagnostic. When something is unexplained, print it: `--show` costs five seconds,
`LEANSHARP_TRACE` costs ten, and a stack trace is a histogram rather than a narrative — count the
frames instead of reading the last page.

---

## 5. Environment

- Exports live in the session scratchpad, not the repo. Regenerate with:
  ```bash
  cd <scratchpad>/lean4export && lake env ./.lake/build/bin/lean4export.exe Init > init.ndjson
  ```
  `Init` takes several minutes and produces ~332 MB.
- Lean toolchains are under `~/.elan/toolchains/`. `v4.33.0-rc1` is the one these results are
  against. Its `src/lean` has the `.lean` sources but **not** the C++ kernel.
- A full `Init` run is ~8 minutes. Build first, then run with `--no-build`; a running checker holds
  the output binary and blocks the next build.

---

## 6. The thesis, unchanged

> Typechecking in Lean is undecidable, so every kernel is a sound underapproximation of the
> declarative judgment, and each one underapproximates differently.

M3 supplied the sharpest evidence for it so far, pointed at this kernel: an **unsound** large
elimination rule (F-002) survived a completely clean run of a 3,268-declaration corpus and was
exposed immediately by a 57,977-declaration one. The reason it survived is that `Int.ofNat` happens
to be injective, so nothing false was derivable — it appeared as a recursor universe mismatch, not
as an accepted falsehood.

The kernel is the vehicle. The conformance map and the query corpus are the contribution, and
[`conformance-protocol.md`](conformance-protocol.md) §9 now has four findings in it.
