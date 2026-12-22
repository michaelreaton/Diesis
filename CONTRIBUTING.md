# Contributing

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
  deliberately `byte` and `ushort` so that `Node` is exactly twenty bytes and pointer-free — the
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
the profiles. Linux has another job for the suppression and workflow checks and the packages. They all
start together, so a failure on Linux does not stop Windows and macOS.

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

## Everything else

Read [`README.md`](README.md) first — it carries the measured state and the known gaps.
[`docs/findings.md`](docs/findings.md) records the defects found in this kernel so far and how
each was found, and [`docs/performance.md`](docs/performance.md) carries the benchmarking method,
including the ones that produced wrong answers.
