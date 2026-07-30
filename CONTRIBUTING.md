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

### What is enforced

| Mechanism | Where |
|---|---|
| `TreatWarningsAsErrors` — a warning fails the build | `Directory.Build.props` |
| `EnableNETAnalyzers`, `AnalysisLevel`, `EnforceCodeStyleInBuild` | `Directory.Build.props` |
| No `#pragma warning disable`, `[SuppressMessage]`, `<NoWarn>`, `<WarningsNotAsErrors>` | `scripts/check-no-suppressions.ps1` |

```bash
dotnet build -c Release LeanSharp.slnx
```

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
  `A_field_buried_inside_an_index_does_not_earn_large_elimination`. Rewriting 224 of them into
  PascalCase would make the suite worse at the only job those names have. Justified in
  `.editorconfig`.

If you need a third, add it there with its reasoning. If you find yourself wanting a `#pragma`,
that is the signal that the code should change instead.

## Everything else

Read [`docs/continuance.md`](docs/continuance.md) first — it carries the measured state, what to do
next, and the traps already paid for. [`docs/performance.md`](docs/performance.md) carries the
benchmarking method, including the ones that produced wrong answers.
