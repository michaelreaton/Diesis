# Proofs about C# code, for every input

A test runs a C# method on some inputs. A proof is about all of them, and `dotnet test` checks it against the compiled method, without Lean on the machine. It covers the claim as it is written, about the
code of this method and what it calls. The translation from compiled code to Lean is tested and not proved, and what stands around the method still needs a cheap test.

- [Your first proof](docs/first-proof.md): from a test that was green to a value that breaks it, and then to a proof.
- [Compiled C#](docs/compiled-code.md): how it works, what has a model, what it costs, and what you trust.
- [One proof for every class](docs/generic-methods.md): a generic method has one model for all classes, and one for each struct that you name.
- [The calendar of .NET](docs/calendar.md): a larger proof, about code that is not ours.
- [Only the tests that a change can reach](docs/changed-tests.md): for a suite that is slow because it calculates, with or without proofs.
- [example](example/README.md): both as test projects to run.

| Command | What it does |
|---|---|
| `diesis --propose` | Reads the condition of a test, looks for a value that breaks it, and tries to prove it |
| `diesis --model` | Reads compiled methods and writes their models in Lean |
| `diesis --prove` | Builds a folder with proofs, checks them with both kernels, and prints the tests |
| `diesis --claims` | Prints the tests for a proof file that is there |
| `diesis --slow-tests` | Reads how long the tests took, and says for each slow one whether a proof could take its place, or what stands in the way |
| `diesis --changed-tests` | Runs only the tests that a change can reach. [It needs no proofs](docs/changed-tests.md) |
| `diesis --proved` | Says which methods of a program are proved, and how long the proofs and the old tests take |

Everything about it is in this folder. It stands on Diesis and uses its public types only. No code, test or script outside this folder knows it, so Diesis builds, packs and
passes its tests without it (`scripts/check-separate.sh`).

```bash
dotnet build proving/Diesis.Proving.slnx -c Release
dotnet test proving/Diesis.Proving.Tests -c Release --no-build
dotnet run --project proving/Diesis.Proving -c Release -- --model Shop.dll Shop.Pricing
```

The tests of models that have all objects in one memory run many methods beside .NET and take long. `bash proving/scripts/run-tests.sh PART` runs one part of all tests: `models` for most of these, or `rest` for everything else. The samples in `Diesis.Samples.Calls` and `Diesis.Samples.Generic` are optimized, or not with `-p:SamplesOptimize=false` at the build: then more methods stay calls in a model. CI runs both ways for each version of .NET.

The program knows every command of `diesis` besides its own seven. `scripts/pack.sh` makes the packages for test projects, one for each version of Lean,
and a `diesis` for all versions with these commands. **This `diesis` is the one to publish**, and not the one that Diesis makes without this folder.

| Folder | What is in it |
|---|---|
| `Diesis.Proving` | The library and the program: from compiled code to models in Lean, and the comparison of a model with a proof |
| `Diesis.Proving.Tests`, `samples`, `fixtures` | Their tests, the methods they are about, and Lean's exports |
| `scripts` | What makes the exports and the packages again |
| `docs`, `example` | For people who use it |
| `kernel` | [Four proofs about Diesis itself](kernel/README.md), which Lean's own kernel checks too |
| `largo` | [Diesis Largo](largo/README.md), a checker of its own, fast enough for whole libraries, with a proof of consistency in Lean. That proof says nothing about Diesis itself |

Licence: [Apache-2.0](../LICENSE), as Diesis. The calendar example describes methods of .NET, whose [MIT licence](example/Calendar.Tests/Proofs/DOTNET-LICENSE.txt) is beside it.
