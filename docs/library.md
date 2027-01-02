# Diesis.Kernel · Check Lean 4 proofs from .NET

One call takes a Lean export and tells you whether an independent C# kernel accepts every
declaration in it, and which axioms your theorems rest on. It runs the same check as the
[Diesis command-line tool](https://www.nuget.org/packages/Diesis), inside your program.

## Install

You need .NET 10 or 11. Both builds are in each package, and each release runs a program with both. Choose the package for the Lean version that wrote the export.

| Lean | Package |
|---|---|
| 4.33.1, 4.34.0, 4.34.1, 4.35.0, 4.36.0 | `Diesis.Kernel` |
| 4.37.0 | `Diesis.Kernel.Lean.4.37.0` |
| 4.37.1 | `Diesis.Kernel.Lean.4.37.1` |
| 4.38.0-rc1 | `Diesis.Kernel.Lean.4.38.0-rc1` |

Reference one of them in a program, not several: their assemblies have the same names.
The packages have no dependencies.

## Check a theorem

Write the export in your Lean project, using the `leanexport` that comes with that Lean version:

```sh
lake env leanexport MyProject -- MyProject.main_theorem > proof.ndjson
```

Name the theorems you want after `--`. The file then holds them and all that they rest on. Without names it
holds everything the project imports, Lean's whole `Init` library included. That is about 370 MB for a small project
and can take minutes to write.

```csharp
using System;
using System.Linq;
using Diesis.Kernel;

CheckResult result = ProofChecker.Check("proof.ndjson", new CheckOptions
{
    Names = ["MyProject.main_theorem"],
});

if (result.Verdict != CheckVerdict.Accepted)
{
    Console.WriteLine($"{result.Verdict}: {result.FailedDeclaration} {result.Reason}");
    return 1;
}

bool proved = result.Declarations.TryGetValue("MyProject.main_theorem", out DeclarationInfo? theorem)
    && theorem.Kind == DeclarationKind.Theorem
    && theorem.Statement == "<fingerprint from a copy you trust>"
    && theorem.Axioms.All(a => a.IsStandard);

return proved ? 0 : 1;
```

**`Accepted` alone is not enough.** It says that every declaration in the file is valid. The file can
still leave out your theorem, state something else under its name, or assume an axiom that makes
everything provable. So check these four things, as the example does:

- **It is there.** A name the file does not declare is not in `Declarations`.
- **It is a theorem.** An axiom of the same name proves nothing.
- **It states what you meant.** `Statement` is a SHA-256 fingerprint of the type and of everything
  the type depends on. Take the expected value from an export of a statement you trust. The
  command-line tool prints the same value.
- **It rests only on axioms you allow.** `IsStandard` is true for Lean's `propext`, `Quot.sound` and
  `Classical.choice`, and only when they state what Lean's own do. An unfinished proof rests on
  `sorryAx`.

## Ask many questions about one library

A `ProofSession` checks a library once and keeps it. After that it checks new declarations on top of
it, in milliseconds each, without checking the library again. It is meant for programs that try many
proofs, such as a proof search.

```csharp
ProofSession session = ProofSession.Open("library.ndjson");
if (session.Base.Verdict != CheckVerdict.Accepted) throw new InvalidOperationException(session.Base.Reason);

foreach (string attempt in Directory.EnumerateFiles("attempts", "*.ndjson"))
{
    CheckResult answer = session.Check(attempt);
    bool proved = answer.Declarations.TryGetValue("attempt", out DeclarationInfo? theorem) && theorem.IsProved;
    Console.WriteLine($"{attempt}: {(proved ? "proved" : answer.Reason)}");
}
```

- **A question is an ordinary export.** `lake env leanexport Attempt -- attempt` writes one. What it
  repeats of the library is compared with the library in every part and passed over. Everything else in
  it is checked by the same rules as a whole file. It may also leave out what the library has and
  just name it. A name of the library with another declaration is rejected.
- **A declaration of the library may be stated once more,** if it is the same in every part, the names and
  annotations of binders aside. It declares nothing new then, and the library's own stands for it. A single file with the library and the question in it gets another answer
  here: a file that declares a name twice is rejected, even if both declarations are the same.
- **A question can be built in C#,** without Lean. Bound variables are C# variables, and every argument is
  written, the implicit ones too:

  ```csharp
  Term nat = Term.Constant("Nat");
  var question = new Question();
  question.Theorem("attempt",
      Term.Pi("n", nat, n => Term.Constant("Eq", 1)[nat, n, n]),
      Term.Lambda("n", nat, n => Term.Constant("Eq.refl", 1)[nat, n]));
  CheckResult answer = session.Check(question);
  ```
  `question.Definition` and `question.Axiom` add the other kinds, and `question.Structure("Point", ("x", nat), ("y", nat))` adds a
  structure with `Point.mk`, `Point.x`, `Point.y` and `Point.rec`. It has no parameters, and its fields cannot use each other. Every other
  inductive type has to come from Lean.
- **`IsProved`** says that it is a theorem and rests on nothing but Lean's three axioms. What a library
  assumed or left with a `sorry` counts too. It does not say that the theorem states what
  you meant: compare `Statement`, as above.
- **A question leaves nothing behind,** whatever its verdict and also if it was cancelled. The next one
  cannot use what an earlier one declared. Put both into one export for that.
- **Any number of threads may ask at the same time.** Each question runs on one thread.
- **Bound a question** with `QuestionOptions.StepLimit`, which gives the same answer on every machine, or
  with a `CancellationToken`.
- **One kernel answers a question.** The [second kernel](second.md) is asked about the library, never about
  a question, so `CheckedTwice` is false in every answer. Before you rely on a proof, check a whole export of
  it once more with `ProofChecker.Check` and look at `CheckedTwice` there.
- **The library stays in memory** as long as the session is referred to.

## Verdicts and exceptions

| Result | Meaning |
|---|---|
| `Accepted` | Every declaration was checked. If the file has none, `Reason` says so: "The file has no declaration, so nothing was checked." |
| `Rejected` | A declaration is not valid, or the file is not a well-formed export. |
| `Declined` | No verdict: the file is for another Lean version, or for an older one whose kernel [may run compiled code](lean-versions.md#lean-4331-to-4350) for it, the two kernels of Diesis contradict each other, or the check ran out of stack or memory. Treat it as not verified. |

`CheckedTwice` says whether a [second kernel](second.md) came to the same verdict.
`Reason` explains a rejected or declined file in words, and `FailedDeclaration` names the declaration
if there is one. A file that cannot be opened throws the usual .NET exception.
`CheckerFaultException` means that the checker itself failed, which is a bug to report and no verdict.

## Before you put it in a server

- **The check runs in your process, and can end it.** It holds the whole export in memory. .NET cannot
  always recover when memory runs out. For files from people you do not trust, run the command-line
  tool in a process of its own, with limits on memory and time.
- **Memory.** Measured in a small program that uses the package, on Linux with Lean 4.38.0-rc1:

  | Export | Threads | Most memory in use |
  |---|---:|---:|
  | Lean's `Init` | 1 | 0.6 GB |
  | Lean's `Init` | 8 | 1.6 GB |
  | Mathlib | 8 | 6.4 GB |

- **`MemoryLimitBytes` ends a check early.** The answer is then `Declined`. It measures the whole process
  now and then, so leave room above it. The check then uses one thread and is slower.
- **`CancellationToken` stops a check**, also in the middle of a long proof. It has no effect
  while the file is being read.
- **Stack.** Each thread of the check reserves 2 GB of address space for its stack. Only what a proof
  needs is used.
- **`Threads`** makes large files faster and uses more memory. The verdict does not depend on it.
- **Server garbage collection** can make large files faster on several threads, and used no more memory
  for the files above. It is a setting of your whole program: `<ServerGarbageCollection>true</ServerGarbageCollection>`.
- **Self-contained and native (AOT) publishing** work.

The library writes nothing to the console, reads no environment variables and never ends the process
itself. Several checks may run at the same time.

## What stays stable

The types in the `Diesis.Kernel` namespace are the whole interface, and the compiler shows you no others.
The other assemblies in the package are its inside and change without notice, so
do not reach them by reflection.

Source, tests and known differences from Lean's kernel:
[github.com/michaelreaton/Diesis](https://github.com/michaelreaton/Diesis).
