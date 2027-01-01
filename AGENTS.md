# For AI agents

**Do you want to use Diesis in another project?** Read [llms.txt](llms.txt). It has the commands, the exit codes and what a pass means.

**Do you work on Diesis itself?** Then this:

| Where | What |
|---|---|
| `src/Diesis.Core`, `src/Diesis.Load` | The kernel, and the reader of exports and `.olean` files. The rules are in [docs/design.md](docs/design.md) |
| `src/Diesis.Second` | A second kernel, which shares no code with the first. Keep it so |
| `src/Diesis.Cli`, `src/Diesis.Tool`, `src/Diesis.Kernel` | The program, the tool with a kernel for each Lean version, and the library |
| `proving/` | Proofs about C# methods. Nothing outside this folder may use it |
| `tests/Diesis.Tests` | The tests. A name states what is true, such as `A_field_buried_inside_an_index_does_not_earn_large_elimination` |

```bash
dotnet build Diesis.slnx -c Release        # needs exactly the SDK of global.json
bash scripts/run-tests.sh                  # about 10,000 tests, in several processes
dotnet test tests/Diesis.Tests -c Release --no-build --filter "Name~large_elimination"
dotnet test proving/Diesis.Proving.Tests -c Release
```

Rules that are not up for a shortcut:

1. **To accept something wrong is the worst fault.** When in doubt, decline and say why. Never widen a rule because a file is refused.
2. **A repair needs a test that fails without it.** Do not weaken, skip or delete a test.
3. **No warnings, and no suppressed warnings.** See [CONTRIBUTING.md](CONTRIBUTING.md#no-warnings-and-no-suppressed-warnings).
4. **An equation that is true is not enough.** Diesis accepts what Lean's own comparison finds, and no more.
5. **Ask for a second look.** Before you open a pull request, have a frontier model of another maker review the change, if you can reach one. Give it the
   change and not your conclusion, and write down what it found.
6. **Say what you measured, and what you did not.** No number goes into the documents that did not come from a run.
7. **A release brings our reports up to date.** The count of C#, our own kernel and the list of bugs. See
   [CONTRIBUTING.md](CONTRIBUTING.md#before-a-release-or-a-new-entry-in-the-arena-bring-our-reports-up-to-date).
