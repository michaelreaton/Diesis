# Lean versions and releases

Maintain one kernel on the main development line. A Release build fixes the upstream
rules and input pins for one Lean patch. A change to reduction, allocation or parallel
checking goes into the shared implementation once. CI builds all four targets and
runs the full suite and CLI smoke tests on each. Pull requests run on Linux. Pushes
to main and manual runs with all platforms also cover Windows and macOS. Release
any subset after verification. Parallel maintenance branches would require repeated backports
and separate fixes whenever a performance change also affects a verdict.

## Selecting the kernel

| `LeanVersion` | Lean commit | Release CLI under the repository root |
|---|---|---|
| 4.36.0 (default) | [611c117](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | `src/Diesis.Cli/bin/Release/net11.0/diesis.dll` |
| 4.37.0 | [8ace68f](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d) | `artifacts/lean-4.37.0/bin/Diesis.Cli/release/diesis.dll` |
| 4.37.1 | [6be762c](https://github.com/leanprover/lean4/tree/6be762c4573d467cf3159beda61a8e74cc269a36) | `artifacts/lean-4.37.1/bin/Diesis.Cli/release/diesis.dll` |
| 4.38.0-rc1 | [4b0b4e9](https://github.com/leanprover/lean4/tree/4b0b4e960f459d46bcc702df65fcda065cba602f) | `artifacts/lean-4.38.0-rc1/bin/Diesis.Cli/release/diesis.dll` |

Use SDK 11.0.100 as pinned in `global.json`. Pass the same property to restore, build
and test. The default paths stay unchanged. Other builds have separate intermediate
and output directories. Unknown selections fail the build.

```bash
v=4.37.1
dotnet build Diesis.slnx -c Release -p:LeanVersion="$v" -warnaserror
dotnet test tests/Diesis.Tests -c Release -p:LeanVersion="$v" --no-build
```

Use `bin/leanexport` from the corresponding Lean distribution. Lean 4.38.0-rc1
uses exporter and format 3.2.0. Lean 4.36 and 4.37 use 3.1.0. The [standalone
exporter](https://github.com/leanprover/lean4export/tree/26cd00e9c7aee06dffe313226ada0edafb58a717)
is deprecated. The bundled exporter and parser sources are identical across the three
earlier releases. An unchanged format alone says nothing about kernel rules.

The caller chooses an executable. [LeanProfile](../src/Diesis.Core/LeanProfile.cs)
fixes the rules in its core assembly. The checking driver requires one header on
line one and checks the Lean version and Git hash, exporter name and version, and
format. An unsupported combination is declined (2). Repeated headers or duplicate
fields cannot override the first value. Malformed records may instead be rejected
(1). A header is an unauthenticated claim. Pin the checker and export digests
independently when using the gate.

The [Arena at 83450d67](https://github.com/leanprover/lean-kernel-arena/blob/83450d67a0c9dfe19ee0a91dd9913bded3784af1/tests/lean-toolchain)
pins 4.36.0 for generated tests. Of its 278 exports, 251 report that version.
With `--arena-export` the default build also recognizes the historical header combinations in
[ExportReader](../src/Diesis.Load/ExportReader.cs) for 4.29.1 (16), 4.34.0-rc2
(1), 4.34.1 (5) and 4.35.0 (5), including handcrafted inputs. These run with
4.36 rules. This exception does not certify earlier Lean releases, and up to 2.2.0 it held for the
other commands as well. For 4.33.1 to 4.35.0 see below. Older workflows
using other metadata must regenerate with a pinned toolchain or retain their
previous checker. Editing an input header cannot establish compatibility.

## Lean 4.33.1 to 4.35.0

The default build also checks the exports and projects of four earlier releases: Lean
[4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6),
[4.34.0](https://github.com/leanprover/lean4/tree/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b),
[4.34.1](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) and
[4.35.0](https://github.com/leanprover/lean4/tree/eb6cafb7290e8bd5f2937522d8d804f58f02bafc), each with this commit
and no other.

**4.35.0.** Its kernel has the rules of 4.36.0: from one release to the other the files of
`src/kernel` that decide anything only [lost functions](https://github.com/leanprover/lean4/compare/v4.35.0...v4.36.0)
that nothing called. All of `Init` (57,311 declarations) and `Std` (95,887) are accepted,
as by Lean 4.35.0 itself, and both Lean kernels gave the same answers on more than 70 cases
made for this comparison. The report names both versions, `lean 4.35.0, kernel 4.36.0`.

**4.33.1, 4.34.0 and 4.34.1** have the same `src/kernel`, byte for byte, and one rule more than 4.35.0. If `c` is a
constant, the kernel takes `Lean.reduceBool c` and `Lean.reduceNat c` for what the compiled code of `c` returns. Diesis never
runs such code. So it **declines** an export of these versions in which a declaration uses one of the two names, or one of the axioms
`Lean.ofReduceBool` and `Lean.ofReduceNat`, and says which declaration that is. Both kernels do so by themselves, and so does every
command, the check of a project and the library. No other answer would be right. While it compiles a file, Lean 4.33.1 accepts
`theorem t : Lean.reduceBool isSo = true := rfl`, because it runs `isSo`. The rules without that would reject it. And the
`leanchecker` of the same release refuses it, because it has no code to run.

Lean's own library declares the four names, so they are in every export of `Init`. They are let through as they stand
there: the two functions as opaque constants, and the two axioms word for word. In the axioms the functions stand before a
variable. Nothing else in the file may name one of the four, so no constant ever takes the place of that variable. The types of the two functions are
checked as those of any other constant, and not compared with Lean's.

Nothing else that decides changed up to 4.35.0. The only other difference in `src/kernel` is the result type of a function for diagnostics. Of Lean's
runtime the kernel uses arithmetic, hashes and the limits on depth. One of these functions changed: `lean_nat_pow` no longer stops at 0 and 1 with
a huge exponent, and the kernel never calls it with one.

| Declarations accepted | 4.33.1 | 4.34.0 | 4.34.1 |
|---|---|---|---|
| `Init` | 57,362 | 57,520 | 57,555 |
| `Std` | 96,386 | 97,003 | 97,042 |

Both kernels of Diesis accept all of these, and so does Lean's own, asked with `leanchecker --fresh`. These versions of Lean do not
bring an exporter along. Build [lean4export](https://github.com/leanprover/lean4export) with the Lean version of the project: tag `v4.33.0`
for 4.33.1, and `v4.34.0` for 4.34.0 and 4.34.1. In a project the command `diesis` needs none, because it reads the compiled files itself.
The [GitHub Action](github-action.md) needs the exporter of the toolchain, so it begins at 4.35.0.

**Earlier releases have other rules.** Up to
4.33.0 the checks on inductive types and large numerals differ, and 4.32.0 refuses a
type that the present rules accept. Diesis has no build for these.

## What differs and how to verify it

The 4.38.0-rc1 profile validates five explicit inductive feature flags.
It supports byte array literals, the changed universe of `Quot`, nested
unit-like types and eta for partially applied recursors. The ordinary checker
and gate enforce the exact build identity. See the [Arena replay](history/arena-438/README.md)
for the separate historical input mode and measurements. The release candidate
is a source build only.

The [4.36 to 4.37 comparison](https://github.com/leanprover/lean4/compare/v4.36.0...v4.37.0)
changes structure eta and the order of proof irrelevance in `src/kernel/type_checker.cpp`.
See [definitional equality](design.md#3-the-checker) for the two changes in both
checking implementations. A recursor treats
a proof differently too. Lean 4.36 reduces the proof to find its constructor and leaves
a proof of a structure whole. Lean 4.37 does not reduce it, and takes a proof of a
structure apart when the recursor eliminates into every sort. So 4.37 no longer
computes through a theorem of `Acc`, and computes through any proof of `And`. Diesis
follows each version from 1.7.0 on. Before, every build reduced the proof, and took it apart only
where the branch does not use its fields. See [design](design.md#3-the-checker) and
`StructureMajorTests`, which holds the answers of the Lean kernels.
Lean also checks for loose bound variables before nested
inductive processing. Both profiles enforce that validation. Upstream widened several
indices and changed equality and traversal internals. Diesis keeps its own representation
and checked bounds. Neither the built-in whitelist nor admission of unsafe or partial
declarations is relaxed. The [patch comparison](https://github.com/leanprover/lean4/compare/v4.37.0...v4.37.1)
has identical `src/kernel` and `LeanExport` sources. Keep the patch pins distinct.

1. Run the [CI commands](../CONTRIBUTING.md#continuous-integration), including
   `bash scripts/check-lean-profiles.sh` after the default build. CI splits that
   script into jobs that run at the same time. Each profile is built and tested in
   its own job with `scripts/run-tests.sh`, and `check-lean-profiles.sh manifests`
   exchanges the manifests in another. CI uses the
   [small replay fixtures](../tests/fixtures/profiles/README.md) and needs no Lean
   installation. Before release regenerate them with each pinned toolchain and
   compare verdicts with `leanchecker --from-export`. The partial constructor
   cases distinguish the two lines. A missing field hidden by an alias and an
   extra universe argument must be rejected on both.
2. For each build use its exact toolchain in a fresh directory, with `L` set to
   its absolute root and `cli` to the absolute DLL from the table. Check the
   version and commit, regenerate the [gate fixtures](../tests/fixtures/gate/README.md)
   and compare their bodies and standard axiom pins. Then run

   ```bash
   "$L/bin/lean" --version
   LEAN_PATH="$L/lib/lean" "$L/bin/leanexport" Init > init.ndjson
   sha256sum init.ndjson
   "$L/bin/leanchecker" --from-export init.ndjson
   dotnet "$cli" --check-export init.ndjson --jobs 8
   DIESIS_VALUE_CHECKER=0 dotnet "$cli" --check-export init.ndjson --jobs 8
   ```

   Lean accepted each full export. Both Diesis implementations accepted all 24
   built-ins and checked 57,938 declarations
   on 4.36.0 and 60,385 on each 4.37 patch (the CLI's `Checked` count). The Linux
   exports used here had these SHA-256 digests.

   | Lean | `Init` SHA-256 |
   |---|---|
   | 4.36.0 | `93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba` |
   | 4.37.0 | `ac98518f65dee93af0840c2078e3a63b47085890fcd727fcbffbf0cb30eea792` |
   | 4.37.1 | `bd323872027bc5ed22fc1f2fb61339dbc56ecd503d3b8bf257b16f2ecfd385ed` |

3. Replay the Arena corpus with the default build. Verify each export against the
   published SHA-256, require 0 for accept, 1 for reject and either 0 or 1 for
   corner cases. The local run against revision 83450d67 with `--jobs 8` matched
   all 150 accepts and 98 rejects, and decided all 30 corner cases. This includes
   Mathlib on 4.36. It gives no Mathlib result for 4.37.

## Shipping and reverting one line

From an approved committed revision on Linux, choose a single target and a fresh
output directory. Omit the directory to verify without keeping an archive.

```bash
bash scripts/check-reproducible-build.sh 4.37.1 out-4.37.1
(cd out-4.37.1 && sha256sum -c SHA256SUMS)
```

The script publishes locally from two clean clones of HEAD, normalizes archive
ordering, permissions, ownership and timestamps with GNU tar and gzip, compares the
complete archives byte for byte, and exchanges a pinned manifest. Record the SDK,
tar and gzip versions with the build log. The portable archive needs the .NET 11
runtime. Extract it into its own directory and run `dotnet diesis.dll`. Keep each
build's files together.

Use immutable tags of the form `lean-4.37.1/vX.Y.Z` for the Diesis release on
that target. Record the commit, profile, archive SHA-256 and gate `kernel` value
together. The scripts create no tags or remote releases. Advance only the selected
consumer's artifact pin. To roll it back, restore that profile's preceding verified
archive and matching manifest and digest. Leave other consumers on their current
pins. Recheck the gate after either change.

The gate identity includes the profile and the assembly digest. A manifest from
another profile or build is refused (3), even for identical declaration bodies.
Regenerate old manifests by checking the base in full. The export's Lean version
records provenance. Declaration fingerprints, statement schemes v1 and v2 and
standard axiom pins retain their meanings. Verify expected statements against
fresh exports when changing toolchains.

For a new patch, first compare the upstream kernel, bundled exporter, built-ins and
rejection cases. Add its explicit build selection and pin, introducing rule differences
only where witnessed. Add a real header and replay cases, update the CI and packaging
version lists, and run the checks above. Changing the Arena default is a separate
migration once its corpus and runner have moved.

## NuGet tools

The [NuGet package](nuget.md) `Diesis` has the kernels of all profiles and picks one
([how](design.md#17-one-tool-for-all-lean-versions)). `Diesis.Lean.VERSION` has one of them and a command of its own.
The release version stands in the CLI project and in `src/Diesis.Tool`, and the script refuses to pack when they differ.
Keep the package ID and command for each supported toolchain stable. Use a fresh directory to
build and install all of them locally, or name one profile as the second argument. 4.36.0 has no tool of its own, and stands for `Diesis`.
The packages have the same kernels as the [Arena launcher](history/arena-438/README.md).

```bash
bash scripts/pack-nuget.sh local-feed
```

The [library packages](library.md) follow the same scheme under `Diesis.Kernel`, in the same version as the tools.
`scripts/pack-library.sh` packs them, builds a program against each one and runs it. It writes to
a directory of its own. The publishing workflow runs both scripts and uploads the tools first,
then the library.

```bash
bash scripts/pack-library.sh local-library-feed
```

Linux CI exercises the local feed. Publication requires a separate manual run of
**Publish NuGet packages** from a verified commit on `main`. Supply its full SHA,
the profile or `all`, and the NuGet username that owns the trusted policy. The policy
must match this repository, workflow filename `publish-nuget.yml`, environment
`nuget` and the selected package IDs, and it must allow new packages when an ID is
published for the first time. Only the upload job requests a short-lived
credential. It downloads and checks the digests of the packages tested in the build job.

NuGet versions are immutable. If one upload fails, verify the versions already
listed and run the failed upload job again. It uploads the same tested packages and passes
over those that NuGet already has. To roll back a consumer, reinstall
the previous tool version and restore its matching manifest and digest.
