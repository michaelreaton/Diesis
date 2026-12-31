# Check the proofs of a Lean project on GitHub

The action builds your Lean project, exports its declarations and checks every proof again with
Diesis, a kernel written independently of Lean's. A pull request with a wrong proof, a `sorry` or
a new axiom fails, and the message stands at the line it is about. It is also on the
[GitHub Marketplace](https://github.com/marketplace/actions/check-lean-proofs-with-diesis).

```yaml
name: Proofs
on: [push, pull_request]
permissions:
  contents: read
jobs:
  diesis:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1
        with:
          persist-credentials: false
      - uses: michaelreaton/Diesis@v2.2.0
```

Save it as `.github/workflows/proofs.yml`. It needs no secret and no setting. To show the result in
your README, use GitHub's own badge, with your names in place of the capitals:

```markdown
[![Proofs](https://github.com/OWNER/REPOSITORY/actions/workflows/proofs.yml/badge.svg)](https://github.com/OWNER/REPOSITORY/actions/workflows/proofs.yml)
```

The action runs on Linux, on x64 and arm64. The project's `lean-toolchain` must name Lean 4.35.0,
4.36.0, 4.37.0, 4.37.1 or 4.38.0-rc1. With any other version the action stops before it downloads
anything and says so. That goes for 4.33.1 to 4.34.1 too, which the command `diesis` can check: these
do not bring the exporter that the action uses. It never checks with the rules of another version, because the answer could
be another one. See [Lean versions](lean-versions.md).

## How a run ends

| `verdict` | Step | Meaning |
|---|---|---|
| `accepted` | passes | Every declaration is valid, and the theorems rest only on the allowed axioms |
| `rejected` | fails | A declaration is not valid, or the export is not well formed |
| `refused` | fails | Every declaration is valid, but there is a `sorry` or another axiom that is not allowed, or a named theorem is missing or states something else |
| `undecided` | fails | There is no verdict, and the message says why: an unsupported Lean version, a project that does not build, not enough memory |

The summary of the job shows the verdict, the number of declarations, the axioms in use and the
time. An unfinished proof is found in a definition too, and in a private theorem that nothing uses.
Exit status 0 of the checker is not enough for the action. It reads the report as well, and a
report that is missing, incomplete or about something else makes the run `undecided`.

## Inputs

All are optional.

| Input | Default | Meaning |
|---|---|---|
| `path` | `.` | Folder of the Lean project |
| `modules` | what `lake build` makes | Modules to build and check, separated by spaces or lines. `Foo` also stands for each `Foo.Bar` that it imports |
| `theorems` | all | Theorems that must be there, one on each line, as `NAME` or `NAME=SHA256`. Only these and all that they rest on are then checked |
| `allow-axioms` | `propext, Quot.sound, Classical.choice` | Axioms the proofs may rest on. Any other needs `NAME=SHA256` |
| `export` | | Check this export in place of building the project. Needs `theorems` |
| `version` | that of the action | Exact version of the checker on nuget.org |

The outputs are `verdict`, `declarations`, `axioms`, `lean`, `report` (the
[JSON report](design.md#94-exit-status)), `log`, `export` and `export-sha256`.

**Pin what your main theorems state.** A proof can be right and its statement changed. The summary
shows a fingerprint for each named theorem. It covers the statement and every definition below it.
Read the statement, then put the fingerprint into the workflow:

```yaml
      - uses: michaelreaton/Diesis@v2.2.0
        with:
          theorems: |
            Sorting.sort_sorted=<64 hexadecimal digits>
            Sorting.sort_perm
```

**Allow an axiom of your own.** An axiom is allowed by its name and its statement, since a name alone
could state anything. The run that refuses it prints the line to copy into `allow-axioms`. Your list
replaces the default, so name the standard axioms too.

## What a pass means, and what it does not

A pass means that a second kernel, written independently of Lean's, found every exported
declaration well typed, and that the proofs rest only on the axioms you allow. It does not mean:

- **That the statements say what you want.** A person has to read them, and the definitions they use.
- **That the export is what the source says.** Your project's own build makes it, with Lean's
  elaborator and exporter. Building a Lean project runs code from it. Such code runs in the same job
  as the checker and could change the checker or its result. The checker is installed before the
  build and started with a clean environment. That guards against accidents, not against intent.
- **That unsafe or partial code is right.** It is left out, since Lean lets no proof depend on it.
- **That the workflow is still yours.** On `pull_request`, GitHub runs the workflow file of the pull
  request. Look at changes under `.github/`.

Diesis itself has [not been audited](../README.md#how-this-was-written) by anyone who had written a
proof kernel before. A pass is a second opinion beside Lean's, not a replacement for it.

### If you do not trust the build

Check in a job of its own. The first job runs the project's code. The second sees only the export, as
data. With pinned statements, nothing that the first job does makes a wrong proof pass, short of a
fault in the checker:

```yaml
jobs:
  build:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7.0.1
        with:
          persist-credentials: false
      - uses: michaelreaton/Diesis@v2.2.0
        id: diesis
        with:
          theorems: Sorting.sort_sorted
      - uses: actions/upload-artifact@cf430e030ddbb5b0abf93d22962f4752f3646cd9 # v7.0.2
        with:
          name: export
          path: ${{ steps.diesis.outputs.export }}
  check:
    needs: build
    runs-on: ubuntu-latest
    steps:
      - uses: actions/download-artifact@9000827ccba6bdab643e8b6fd33ac0654aef8333 # v8.0.2
        with:
          name: export
      - uses: michaelreaton/Diesis@v2.2.0
        with:
          export: export.ndjson
          theorems: Sorting.sort_sorted=<64 hexadecimal digits>
```

`export` needs `theorems` because an export that was cut at the end of a line is a valid smaller one.
Only the name of a theorem shows that it is still there.

## What it downloads

- The checker from nuget.org and the .NET SDK, each by its exact version.
- The project's Lean version, by elan. If the machine has no elan, version 4.5.0 with a fixed SHA-256.
- What `lake build` fetches for your project. If the project uses Mathlib, first its published build.

The two actions it uses, `actions/setup-dotnet` and `actions/cache`, are named by full commit. You can
name this one so too: write the commit of the release in place of `v2.2.0`.

## Time

On GitHub's own machines, measured on 24 December 2026, a project of a few theorems took about a
minute from start to end, .NET and Lean included, and a small project on Mathlib about four.

The parts, on four processors of a busy server and without setting up .NET:

| | Lean and exporter | Build | Export | Check |
|---|---:|---:|---:|---:|
| Four small theorems, 1,217 declarations with what they rest on | 6 s | 3 s | 1 s | 1.3 s |
| All of Lean's `Init`, 66,678 declarations, a file of 384 MB | | | 37 s | 8 s |

Fetching and unpacking Lean 4.36.0 took about 35 seconds more. `Init` needed 1.5 GB of memory.

Only what your project declares and what that rests on is exported, not whole libraries. To make a
large project faster, name its main `theorems`. The check uses all processors of the machine, at most 8,
and fewer when the export is large for the memory: four times the size of the export and 1 GB for each
thread have to fit. So there is no input for threads. An export that is not accepted is checked again on
one thread, which writes the report. On `Init` that adds about 25 seconds. If memory runs out with several
threads, the check starts again with one.

Built dependencies are kept in GitHub's cache. The key is the Lean version, the machine and the
contents of `lake-manifest.json` and the lakefile, and nothing older is used in its place. The
project itself is built anew. A project on Mathlib uses Mathlib's own cache. If your workflow restores
`.lake` itself before this step, the action leaves it at that.

## Tests

`python3 -B scripts/test_action.py` tests the decisions of the script. With packages from
`scripts/pack-nuget.sh`, `scripts/test-action-projects.py` runs the whole action on small projects for
every supported Lean version: good, unfinished, with an axiom, tampered with, unsupported and broken.
