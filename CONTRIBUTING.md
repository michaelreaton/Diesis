# Contributing

Help is welcome, also small help: a C# method that Diesis cannot read, a Lean file on which it is wrong, a page that is hard to follow.

- **You found something.** [Open an issue](https://github.com/michaelreaton/Diesis/issues/new/choose). If Diesis *accepts* something wrong,
  please [report it in private](SECURITY.md).
- **You want to change something.** For more than a small repair, say so in an issue first, so that nobody does the work twice. Then:

  ```bash
  dotnet build Diesis.slnx -c Release      # with exactly the .NET SDK of global.json
  bash scripts/run-tests.sh
  ```

  A repair comes with a test that fails without it. Your contribution is under the project's licence, [Apache-2.0](LICENSE).
- **AI is welcome.** Use as much of it as you like, or let an agent do all of it. Say what was run and what was not. The rules are the same for all.
- **Please cross-check your work with more than one frontier model,** best from different makers: one writes, another gets the change without
  the first one's opinion and looks for what is wrong. Say in the pull request which ones looked, and what they found. We prefer this, and do not
  require it. It does not replace a test.
- **Good places to begin** are the [tasks for newcomers](https://github.com/michaelreaton/Diesis/issues?q=is%3Aissue+is%3Aopen+label%3A%22good+first+issue%22), the C# methods [without a model](proving/docs/compiled-code.md#what-a-model-is) and the
  [known gaps](docs/what-it-checks.md#known-gaps). [AGENTS.md](AGENTS.md) says where things are, for people too.

The rest of this page has the rules in detail.

## No warnings, and no suppressed warnings

**Both halves are the rule.** The build must be warning-free, and it must not contain a single
suppression.

A warning is a question the compiler or an analyzer is asking about the code. In an ordinary
application the answer is sometimes "yes, I meant that". This is a proof kernel: a question about
an unused result, a possible null, an unreachable branch or a comparison that cannot fail is a
question about **soundness**, and the honest responses are to fix it or to write down in the code
why it cannot happen. Never to silence it.

**A suppression is worse than a warning**, because it is invisible. A warning is a question nobody
has answered yet; a suppression is a question somebody answered with silence, in a build that then
goes green forever. Nothing in a trusted computing base should be able to go quiet that way.

### What is enforced, and where

| Mechanism | Where | Enforced by |
|---|---|---|
| `TreatWarningsAsErrors` — a warning fails the build | `Directory.Build.props` | every build, including CI |
| `EnableNETAnalyzers`, `AnalysisLevel`, `EnforceCodeStyleInBuild` | `Directory.Build.props` | every build, including CI |
| No `#pragma warning disable`, `[SuppressMessage]`, `<NoWarn>`, `<WarningsNotAsErrors>`, `<WarningsAsMessages>`, `<MSBuildWarningsAsMessages>`, `<MSBuildWarningsNotAsErrors>`, or `-nowarn`/`-warnAsMessage` in a `.rsp` file | `scripts/check-no-suppressions.ps1` | CI, on every pull request and push to `main`. The build itself does not run it; run it yourself before pushing (see [Continuous integration](#continuous-integration)) |

```bash
dotnet build -c Release Diesis.slnx
```

The script needs PowerShell 7 (`pwsh`), which runs on Linux, macOS and Windows:

```bash
pwsh ./scripts/check-no-suppressions.ps1
```

### The one distinction that matters

Choosing which rule **set** applies to which kind of project is a policy decision, made in the open
with a stated reason. Silencing a **finding** about a particular piece of code is not allowed.

Two such policy decisions exist, and both are written down where they take effect:

- **`AnalysisLevel` is `latest-recommended`, not `latest-all`.** `latest-all` enables CA1028, which
  asks that every enum be backed by `Int32`. `BinderInfo`, `ExprKind` and `ExprTraits` are
  deliberately `byte` and `ushort` so that `Node` is exactly twenty-four bytes and pointer-free — the
  property the arena design rests on, and one `ExprArenaTests` asserts. Obeying that rule would
  break the kernel; silencing it would be the suppression this rule forbids. So the set is chosen
  instead, in `Directory.Build.props`.

- **CA1707 is off for `tests/**`.** It forbids underscores in member names, a rule about shipped
  API surface. Test methods are neither shipped nor called; their names are read by a person
  diagnosing a failure, and this suite states a proposition per test —
  `A_field_buried_inside_an_index_does_not_earn_large_elimination`. Rewriting them into PascalCase
  (there are about 300) would make the suite worse at the only job those names have. Justified in
  `.editorconfig`.

If you need a third, add it there with its reasoning. If you find yourself wanting a `#pragma`,
that is the signal that the code should change instead.

## Continuous integration

One workflow, [`.github/workflows/ci.yml`](.github/workflows/ci.yml), checks every change. It
publishes nothing and uses no secret.

| When | Jobs |
|---|---|
| Pull request | The Linux jobs, and **Check (Linux)**, the one required check, which passes only if all of them did |
| Push to `main` | The same, plus the Windows and macOS jobs |
| Manual run (*Actions → CI → Run workflow*, on any branch) | The same, with Windows and macOS unless `platforms` is `linux` |

On each system every Lean profile has its own job, and one more job exchanges the manifests between
the profiles. Linux has two more: one for the suppression and workflow checks and the packages, and one
that builds the [proofs about the kernel](proofs/reuse/README.md) with Lean and checks them with a
released Diesis. They all start together, so a failure on Linux does not stop Windows and macOS.

Windows and macOS do not run on pull requests, because their runners cost more and start later; a
problem on one of them is found after the merge instead. If your change depends on the system
(the memory ceiling, paths, the stack of the checking thread), run the workflow by hand on your
branch with `platforms: all` before asking for a merge.

A change that touches only documentation (`docs/`, any `*.md`, `LICENSE`; the list is in
[`.github/scripts/classify-changes.sh`](.github/scripts/classify-changes.sh)) still gets Check
(Linux), so the required check reports, but skips the build. Anything else runs everything. A newer
push to the same pull request or branch cancels the run it replaces.

Together the jobs run these commands, which you can run yourself from the repository root on any system
with the .NET SDK from `global.json`, PowerShell 7 (`pwsh`) and bash (Git Bash on Windows):

```bash
python3 .github/scripts/check-workflow-concurrency.py      # Linux only
pwsh ./scripts/check-no-suppressions.ps1                     # Linux only
dotnet restore Diesis.slnx -warnaserror
dotnet build Diesis.slnx -c Release --no-restore -warnaserror
bash scripts/run-tests.sh                                    # the whole suite, in three processes
bash scripts/smoke-memory-ceiling.sh
bash scripts/check-lean-profiles.sh                          # after the default build
bash scripts/pack-nuget.sh local-feed                       # Linux only, fresh directory
```

`-warnaserror` turns MSBuild's own warnings into errors as well, which `TreatWarningsAsErrors`
does not. The smoke test runs the built CLI on a small fixture three times: with no memory
ceiling, with a ceiling below what the process already uses (it must refuse, exit 75), and with a
generous one (it must accept and report the ceiling). It then checks the two statuses that are
not verdicts and need no fixture: a usage error (64) and a missing input file (66).

`run-tests.sh` fails unless every test the suite lists ran and passed. A plain `dotnet test` runs
the same tests in one process.

CI also builds each profile on Linux with `-p:DiesisPlaces=true` and runs the suite there. That kernel notes with every
kept answer the latest constant it has read and compares it at each reuse, and a test fails if a
check was given an answer it may not see. It writes over the ordinary build, so use another checkout. A
test that reads the noted place itself stands under `#if DIESIS_PLACES` and runs only there.

`check-lean-profiles.sh` builds and tests the other Lean profiles, runs the CLI smoke test on each
and checks that each build refuses the other builds’ manifests. CI gives each profile its own job
and runs only the `manifests` part of the script in another. Keep optimizations in the shared
kernel. See [Lean versions and releases](docs/lean-versions.md) for the upstream checks,
profile boundaries and local packaging procedure.

If you change the workflow, also run [`actionlint`](https://github.com/rhysd/actionlint) on it.

## Calibrate against a synthetic set built to break the kernel

**Rule: every claim is calibrated against a synthetic set designed to catch the kernel out, before
it is calibrated against a library.** See [`docs/calibration.md`](docs/calibration.md).

A library contains the shapes its authors needed, not the shapes a kernel gets wrong. Checking one
measures coverage; on its own it will report that the kernel works when it does not. This is
measured here, not asserted: on 29 July 2026 an **unsound** elimination rule passed the 3,249
checked declarations of `Init.Core` (Lean 4.33.0-rc1) with zero failures, because the one
declaration with the dangerous shape wrapped its index in an *injective* function. The synthetic case with a non-injective wrapper catches it in one test.

A calibration case must be adversarial rather than representative, must come in a must-accept and a
must-reject form, must assert **which** check rejected it, must not be able to pass for a reason
other than the one under test, and must not dominate the set's measured work. `CalibrationTests`
asserts that last one about itself.

New rules in the kernel arrive with calibration cases, and each case is validated by reintroducing
the bug it exists for and confirming the set goes red.

## Before a release: look for files on which we and Lean disagree

`tools/Diesis.LeanAgreement` makes thousands of small odd files and asks both the shipped program and an installed Lean
about each. Run it for every supported version of Lean, with the program that is about to be released:

```bash
dotnet run -c Release --project tools/Diesis.LeanAgreement -- --checker PATH/diesis --lean 4.37.1 --minutes 10
```

Its last line says what is new, and the exit status is 1 if anything is. A file that we accept and Lean refuses stops
the release. A difference that is on purpose gets a line in `known-differences.tsv` with the reason. What it does, and
where Lean's word does not count, is in [its README](tools/Diesis.LeanAgreement/README.md).

After the last change of a `.cs` file run `scripts/arena-profile.sh EXPORT...` and commit both files that it writes.
`scripts/arena-profile.sh --check` has to pass before the tag. An old compiler profile changes no answer, but it can cost
more than it gains.

## Before a release or a new entry in the Arena: bring our reports up to date

Some things that we say about ourselves grow old: how much C# Diesis reads, how far it is with its own kernel, what became of the bugs that
it found in other libraries, and its place in the Arena. So each release, and each new entry in the Lean Kernel Arena, brings them up to date:

1. **How much C# it reads.** Push the new version to a branch `release/X`. The workflow [Publish the count of models](.github/workflows/publish-count.yml) counts, and commits
   the numbers, the pages and the pictures to it. It counts again when the kernel or the translator changes there, so merge `main` into the branch first: no version goes out with
   the count of other sources. On your own machine, `python3 proving/scripts/count-models.py --again` does the same. Write only what the numbers do not say, such as why a version has fewer.
2. **The bugs.** The workflow [Publish our reports](.github/workflows/publish-reports.yml) asks GitHub twice a day and writes down by itself when a
   repair is proposed or merged. What a maintainer wrote, and a new version that may have a repair, it puts into an issue, because somebody has to
   read or try that: run the example of the report before you write *released* into [the list](proving/docs/bugs-found.md). `python3 proving/scripts/bug-reports.py`
   prints all that GitHub says. The list says *Last looked at for version X, on DATE*.
3. **The Arena.** The same workflow reads the newest published results, and writes when a figure has changed. The place, the speed and the memory in the README, in its picture, in
   [docs/arena.md](docs/arena.md) and in [docs/nuget.md](docs/nuget.md) are written from them, and nobody changes them by hand. To do it now, run
   `python3 scripts/update-reports.py`.
4. **The version.** `python3 scripts/update-reports.py --version X` writes it into the project files and into every example that names a release.

`python3 scripts/check-reports.py --release` fails if the first two are not for the version in the project files. Run it on the merged tree before the
release goes into `main`. The workflow that publishes the packages runs it again before anything else. CI runs it without `--release` for each
change, and asks whether all places say the same.

## Before an entry goes to the Lean Kernel Arena

What is proved and what is tested has to be the very run that is submitted. So one command checks all of it, for one commit:

```bash
python3 scripts/arena-ready.py run diesis COMMIT --data DATA --work WORK
python3 scripts/arena-ready.py run diesis-largo COMMIT --data DATA --work WORK
```

It clones the commit, builds it with the `build` lines of [the entry](arena/diesis.yaml), and uses its `run` lines for every test that the Arena has, and for wrong files inside of large right ones.
For Diesis Largo it also makes the Lean model of the assembly that was just built, compares it with the one that the proof is about, lets Lean check the proof, and has other checkers than Lean
check it again. It writes the file for the Arena and the numbers for the pull request only if everything has passed, and takes no number from another commit.
`python3 scripts/arena-ready.py --help` explains the steps.

The commit has to have this script as it is here, and `WORK` must not lie below a folder with settings for .NET, such as a clone of this repository. Nothing in the clone may change after the build. The script looks at
all of it, with .NET, before it writes an answer down, and reads all of it again at the end. The Arena has to have the same tests at the end as at the beginning.

An entry comes from one call that ran from its clone to the last check. So `WORK` has to be a new folder, and the script refuses one that is there. After a run that was ended, or in which something failed, begin again with
another folder. If the answer was wrong, take it seriously before you do. `--steps` does some of the steps, to try something, and never writes an entry.
One check inside of the largest file needs about 5 GB, and two of them run at a time unless `--large-side-by-side` says something else.

Change the texts of the entries in `arena/` and not in the pull request. Each sentence needs a line in [arena/evidence.md](arena/evidence.md) that says where it is proved, tested or measured.
CI fails without one.

## Everything else

[`docs/what-it-checks.md`](docs/what-it-checks.md) has the known gaps, and [`docs/arena.md`](docs/arena.md) the measured state.
[`docs/findings.md`](docs/findings.md) records the defects found in this kernel so far and how
each was found, and [`docs/performance.md`](docs/performance.md) carries the benchmarking method,
including the ones that produced wrong answers.
