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

### What is enforced, and what is only checked by hand

| Mechanism | Where | Enforced by |
|---|---|---|
| `TreatWarningsAsErrors` — a warning fails the build | `Directory.Build.props` | every build, including CI |
| `EnableNETAnalyzers`, `AnalysisLevel`, `EnforceCodeStyleInBuild` | `Directory.Build.props` | every build, including CI |
| No `#pragma warning disable`, `[SuppressMessage]`, `<NoWarn>`, `<WarningsNotAsErrors>` | `scripts/check-no-suppressions.ps1` | **nothing automatic.** Neither the build nor the CI workflow runs the script today; run it yourself before opening a pull request |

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
