# Checking a .NET method's certificate with the gate

This page shows Diesis used as a second, independent kernel behind a tool that proves things
about compiled .NET code, and says exactly what that shows. The tool is
[LeanCIL](https://github.com/NethermindEth/LeanCIL), which extracts a method's compiled CIL into
Lean 4 and checks proofs about it in Lean 4.35. The demonstration is
[examples/dotnet-gate/run.sh](../examples/dotnet-gate/run.sh). The results below are from its run on
11 December 2026 (16 minutes on a shared, loaded machine), LeanCIL commit `d6e47339`, Lean 4.35.0,
Diesis branch `t3/02c1921e`; the timings are from separate runs of the same build, as stated.

## The method and the theorem

```csharp
public static ulong Add(ulong x, ulong y) => unchecked(x + y);
```

compiles to five bytes of IL: `12 02 03 58 2A`, a tiny header, `ldarg.0`, `ldarg.1`, `add`, `ret`.
LeanCIL's example proof states, for every pair of 64-bit words:

```lean
theorem ExampleProof.correctness (x y : W64) :
    ∃ result : W64,
      (CIL.Safety.invoke Extracted.program 4 0
        [.scalar (.i64 x), .scalar (.i64 y)] Safety.Memory.empty).map Prod.snd =
          .ok [.scalar (.i64 result)] ∧
      result.toNat = (x.toNat + y.toNat) % 2^64
```

that running the extracted program in LeanCIL's model of the CLR returns one word whose value is
the sum modulo 2^64. A second theorem, `ExampleProof.holds`, states the same as a method contract
that also leaves memory unchanged.

## What the run does

1. Fetches LeanCIL at the pinned commit, builds its extractor and the example assembly, and
   extracts `Arithmetic::Add(ulong,ulong)` into `Extracted.lean`.
2. Builds the framework modules the proof imports with Lean 4.35 (238 Lake jobs), elaborates the
   extraction and the proof, and replays both in Lean's kernel with `leanchecker`. Lean reports
   `'ExampleProof.correctness' depends on axioms: [propext, Quot.sound]`, and the same for `holds`.
   Separately, LeanCIL's own `leancil verify` printed `Verified: ExampleProof.correctness` with the
   same axioms (44 minutes, most of it building LeanCIL's library cache).
3. Exports, with the toolchain's `leanexport` (lean4export 3.1.0, format 3.1.0):
   - the certificate: the closure of `correctness`, `holds`, and the two LeanCIL theorems that tie
     `Extracted.program` to the bytes in the assembly, `Extracted.method0_body_validated` and
     `Extracted.method0_decoded` (62,834,506 bytes);
   - the base: the whole environment the framework modules make, Init, Std and Lean included
     (1,083,397,327 bytes, 187,083 declarations).
4. Checks the certificate with Diesis, plain and through the gate, then the tampered copies below.
5. Checks the base once with `--write-manifest`, then the certificate against that manifest.

The two `Extracted` theorems matter. Without them the certificate does not depend on the method's
bytes at all: `correctness` is about `Extracted.program`, the decoded method, and the bytes
`12 02 03 58 2A` do not occur in its closure. A gate that pins only `correctness` checks a theorem
about whatever program the certificate defines.

## The gate

```
diesis --check-export cert.ndjson \
  --target ExampleProof.correctness --target ExampleProof.holds \
  --target Extracted.method0_body_validated --target Extracted.method0_decoded \
  --expect-statement ExampleProof.correctness=392de0ff0f1ae478f7b9f69f005fd81e1eb48586c4810f0c77cc93422b0b3436 \
  --allow-axioms propext,Quot.sound,Classical.choice
```

Diesis accepts every declaration, finds each target, a theorem, and reports:

| Target | Statement fingerprint | Axioms (Diesis) | Axioms (Lean) |
|---|---|---|---|
| `ExampleProof.correctness` | `392de0ff…b3436` | `propext`, `Quot.sound` | `propext`, `Quot.sound` |
| `ExampleProof.holds` | `96c16275…87b9ac` | `propext`, `Quot.sound` | `propext`, `Quot.sound` |
| `Extracted.method0_body_validated` | `3c6fb972…1e6268` | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |
| `Extracted.method0_decoded` | `18ea73e9…a662c8` | `propext`, `Classical.choice`, `Quot.sound` | `propext`, `Classical.choice`, `Quot.sound` |

The statement fingerprint (docs/design.md, section 9.3) is a SHA-256 over the statement and,
through the fingerprints of the constants it names, over the definitions of `invoke`,
`Extracted.program`, `W64` and everything below them. It did not change when the export grew from
the two theorems' closure (16.9 MB) to the four theorems' (62.8 MB), with every table index
renumbered. Pinning it is the reviewer's act: whoever pins it says "this is the statement I read".

## The tampered copies

Each is a certificate a dishonest or mistaken producer could send. Three are real Lean files that
Lean itself accepts ([variants](../examples/dotnet-gate/variants)); the rest are edits to the
export after Lean checked it.

| | Tampering | Lean | Diesis | Reason given |
|---|---|---|---|---|
| 1 | `correctness` declared as an `axiom` with the same name and statement | accepts; `#print axioms` lists `correctness` | exit 3, refused | `ExampleProof.correctness is an axiom, not a theorem`; `depends on an axiom not allowed: ExampleProof.correctness`. Its statement fingerprint is the pinned one, which is why the kind is checked too |
| 2 | A true theorem of the same name stating only `result.toNat < 2^64` | accepts | exit 3, refused | `ExampleProof.correctness states cf45f1ec…, not the expected 392de0ff…` |
| 3 | The arithmetic fact assumed as `axiom wrap_add`, used one lemma down | accepts; `#print axioms` lists `wrap_add` | exit 3, refused | `depends on an axiom not allowed: ExampleProof.wrap_add` |
| 4 | `correctness`'s proof replaced in the export by `BitVec.toNat_add`'s | — | exit 1, rejected | The kernel: `ExampleProof.correctness`: the value does not have its declared type |
| 5 | The method's `add` (0x58) changed to `sub` (0x59) in the export, one numeral, nothing else | — | exit 1, rejected | The kernel: `Extracted.method0_body_validated._proof_1_4`, part of the proof that the body bytes decode to the program, has an argument of the wrong type; one declaration resting on it fails too |
| 6 | With the manifest: a base theorem, `BitVec.toNat_add`, given another theorem's proof, its name kept | — | exit 1, rejected | Its fingerprint is no longer the manifest's, so it is checked, and the kernel rejects it: the value does not have its declared type. The 96 declarations resting on it fail with it; 9,390 others are still admitted |
| 7 | The manifest edited after it was pinned | — | exit 3, refused | `the manifest's SHA-256 is …, not the pinned …` |

None of these relies on Diesis recognising `Nat` or other built-ins by name (README, known gaps).

## Checking against an already checked base

The base is checked once, in full, with `--write-manifest`: 187,083 declarations read in 43
seconds and checked in 379, of which 62 went to fingerprints. Its manifest lists 187,083
fingerprints in 12.5 MB. The certificate is then checked against it:

```
diesis --check-export cert.ndjson <the gate options above> \
  --manifest base.manifest.json --manifest-sha256 e2b4e8ffc52bbba5ea7520d24bd290538cc4c03122182618b98e176648bf64f8
...
VERDICT   accepted: 51 declarations checked and 9,483 admitted from the manifest e2b4e8ff..., and every target met the policy
```

The 51 checked are the certificate's own 47 declarations, from the `Extracted` and proof modules,
and the 4 quotient constants; every inductive declaration is checked as well (none is ever
admitted). The verdict and the four
targets' reports are the same as without the manifest.

Measured on the final build, three runs each, on a shared machine whose load average stayed above
100 on 64 cores during the runs; the runs agreed to within 15%, and each cell is the median.
"Read" is the reader's time, "fingerprints" the gate's, both included in the wall time.

| File | Run | Wall | CPU | Peak memory | Read | Fingerprints |
|---|---|---|---|---|---|---|
| Midpoint closure (study's `closure.ndjson`, 12 MB, rests on `Init`) | plain check | 6.9 s | 8.6 s | 83 MB | 1.1 s | — |
| | gate, no manifest | 8.4 s | 9.9 s | 99 MB | 1.1 s | 0.9 s |
| | gate, `Init` manifest: 15 checked, 2,731 admitted | 4.6 s | 5.3 s | 100 MB | 1.1 s | 1.1 s |
| LeanCIL certificate (63 MB, rests on `Init`, `Std`, `Lean` and LeanCIL) | plain check | 26.6 s | 29.2 s | 196 MB | 3.0 s | — |
| | gate, no manifest | 34.1 s | 36.6 s | 276 MB | 3.0 s | 3.3 s |
| | gate, base manifest: 51 checked, 9,483 admitted | 11.3 s | 13.3 s | 226 MB | 3.3 s | 3.5 s |

With the manifest, checking is no longer most of the run. On the LeanCIL certificate, reading the
file and fingerprinting it take 6.8 of the 11.3 seconds, and starting the runtime and loading the
12.5 MB manifest much of the rest; on the midpoint closure, reading and fingerprinting take 2.2
of 4.6. A faster gate would read and hash less, not check less. Without a manifest the gate costs
the fingerprints and 19% (midpoint) to 41% (LeanCIL) more memory than a plain check. On all of
`Init` (58,547 declarations) the gate with `--write-manifest` took 133 s and 612 MB, 20 s of it fingerprints,
against 109 s and 405 MB for a plain check.

## What this shows, and what it does not

It shows that, for the certificate exported here, a second kernel written independently of Lean's
agrees with Lean's kernel that every declaration is well typed, that the four named declarations
are theorems with the axioms listed, and that `correctness` states the pinned statement; and that
the gate refuses each tampered copy above with the right reason.

It does not show that the method is correct on a real machine. The theorem is about LeanCIL's
model, and the claim "`Add` returns `(x + y) mod 2^64` when run" holds only if everything in this
list is right as well. Every claim here rests on all of it:

- **The statement.** It says what was wanted only if the pinned statement does; the gate checks
  that the statement is the pinned one, not that the pinned one is right.
- **LeanCIL's model of the CLR in Lean**: the CIL instruction semantics, `invoke`, the memory
  model and runtime profile. The proof is about the model. LeanCIL lists its own trust boundary in
  its `docs/SOUNDNESS.md`.
- **The extractor**: that `Extracted.lean` describes the method in `Examples.dll`. LeanCIL binds the
  two by SHA-256 and by re-extraction in `leancil verify`, and the two `Extracted` theorems tie the
  decoded program to the body bytes; neither Diesis nor the gate looks at the DLL.
- **The C# compiler**, for any claim about the source line rather than the IL: the theorem is about
  the IL the compiler produced.
- **The JIT and the runtime**, which turn the IL into machine code and run it.
- **Lean 4.35's elaborator and `leanexport`**, which produced the export, and **Diesis's reader**,
  which read it.
- **The kernel under the gate.** The gate is only as sound as the kernel: its fingerprints,
  axiom report and manifest all start from the kernel's verdict. Diesis has not been audited by
  anyone who has written a proof kernel before (README).

So a sentence such as "a validated .NET program" is wrong without this list beside it.

## Lean 4.35 and 4.36

LeanCIL uses Lean 4.35.0; Diesis was developed and measured against exports from 4.36.0.

- **Export format.** The 4.35.0 toolchain ships `leanexport` as lean4export 3.1.0 writing format
  3.1.0, the same as 4.36.0. Exporting the gate's test fixture with both toolchains gives files
  identical except for the header's Lean version and commit. The exporter's sources differ between
  the two only in the JSON parser its reading side imports.
- **Kernel.** `git diff v4.35.0 v4.36.0 -- src/kernel` in Lean's repository is one commit,
  `f03441b0ed` ("remove unreachable C++ code", #15268): 25 files, 474 lines deleted, none added,
  among them `eta_expand`, `ensure_pi`, `is_inductive` and `is_recursor`. Nothing was added or
  changed, so no rule the kernel applies can have been added; that the removed code was
  unreachable is the commit's claim, which we did not check.
- **`#print axioms`.** `CollectAxioms.lean` differs only in `private` modifiers, and on the gate's
  fixture both versions print the same axioms.
