# Your first proof about a C# method

This page begins with a test that is green. Diesis finds a value that the test never tried, and then proves the method right for all others. It takes a few commands and a short test to paste.

A test tries some inputs. A proof is about all of them, and `dotnet test` checks it against the compiled method that it has loaded. **No Lean is needed to run the tests**, only to make a proof.

Three things to know before you rely on it. A proof covers the claim **as it is written**, about the compiled code of this method and what it calls. The translation from compiled code to Lean is
[tested and not proved](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/compiled-code.md#what-you-trust). And what stands **around** the method, such as the lines that fetch its input, still needs a cheap test.

## A test that is green

A shop rounds to five cents, and a test tries two billion amounts:

```csharp
public static int ToNickel(int cents)
{
    int rest = cents % 5;
    if (rest < 0) rest += 5;
    return rest <= 2 ? cents - rest : cents + (5 - rest);
}
```

```csharp
private static bool IsNearest(int cents)
{
    int paid = Rounding.ToNickel(cents);
    return paid % 5 == 0 && paid - cents <= 2 && cents - paid <= 2;
}

[Fact]
public void Every_amount_is_rounded_to_the_nearest_five_cents()
{
    for (int cents = -1_000_000_000; cents <= 1_000_000_000; cents++)
        if (!IsNearest(cents)) Assert.Fail($"Wrong for {cents}.");
}
```

What has to be true is in a method of its own, `IsNearest`. Diesis can read that. If the condition of your test stands in the loop, take it out like this.

## 1. Install

You need the [.NET 11 SDK](https://dotnet.microsoft.com/download), because the command `diesis` runs on it. The test project can be for `net10.0` or `net11.0`; for `net10.0`, write that in the paths below. To make proofs you also need [elan](https://lean-lang.org/install), which fetches the right Lean by itself.

```sh
dotnet tool install --global Diesis
dotnet add Cash.Tests package Diesis.Proving
```

## 2. Ask for a proof

```sh
dotnet build Cash.Tests -c Release
diesis --propose Cash.Tests/bin/Release/net11.0/Cash.Tests.dll Cash.Tests.RoundingTests.IsNearest --out Cash.Tests/Proofs
```

Diesis reads the compiled methods, says the claim in words, and first looks for a value that breaks it. Here it finds one:

```text
For every int cents: RoundingTests.IsNearest(cents) returns true.
  NO: RoundingTests.IsNearest(int.MinValue) returns false
If this is a bug, please name Diesis where you report or repair it. That is a request, not a condition: https://github.com/michaelreaton/Diesis#credit
```

**It is right.** For `int.MinValue` the result would be -2,147,483,650, which is no `int`, so the method gives a wrong amount. The test never tried that. Decide what is meant: repair the method, or say for
which amounts it is made. We say it, and every reader of the test will see it:

```sh
diesis --propose Cash.Tests/bin/Release/net11.0/Cash.Tests.dll Cash.Tests.RoundingTests.IsNearest --given "-2147483645 <= cents" --out Cash.Tests/Proofs
```

```text
  PROVED after 3.9 s: IsNearest_holds in Cash.Tests/Proofs/IsNearest_holds.lean
```

`Proofs` is now a small Lean project in the folder of your tests. `Compiled.lean` has a *model* of each method: what its compiled code does, written in Lean. The other file has the claim and its proof.

## 3. Make the test

```sh
diesis --prove Cash.Tests/Proofs
```

Lean builds the folder, two independent checkers check the proof, `Proofs/proofs.ndjson.gz` is written, and the test is printed. Paste it, and name the old test in `Otherwise`:

```csharp
using Diesis.Proving;

[Fact]
public void IsNearest_holds() => Proofs.Verify(new CodeClaim
{
    Theorem = "IsNearest_holds",
    States = """
        ∀ (cents : BitVec 32), -2147483645 ≤ cents.toInt → Compiled.Cash.Tests.RoundingTests.IsNearest cents =
            Dotnet.Outcome.value Bool.true
        """,
    Fingerprint = "…",
    AboutTypes = [typeof(Cash.Tests.RoundingTests)],
    Otherwise = _ => Every_amount_is_rounded_to_the_nearest_five_cents(),
});
```

This says: for every `cents` from -2147483645 on, the call of `IsNearest` returns `true`. `cents.toInt` is the number that the `int` stands for. The old test loses its `[Fact]`, becomes `private`, and stays in the project.

## 4. Run it

```sh
dotnet test Cash.Tests
```

Commit the folder `Proofs`. Nobody else needs Lean until the method changes.

## With NUnit or MSTest

`Proofs.Verify` is an ordinary call, so everything on this page is the same there, but for the attribute. `diesis --prove` prints `[Fact]`. In NUnit, write `[Test]`:

```csharp
[Test]
public void IsNearest_holds() => Proofs.Verify(new CodeClaim { … });
```

In MSTest, write `[TestMethod]`, in a class with `[TestClass]`:

```csharp
[TestMethod]
public void IsNearest_holds() => Proofs.Verify(new CodeClaim { … });
```

The old test loses its `[Test]` or `[TestMethod]`, as it does its `[Fact]` in xUnit. We went through this page with NUnit 4.6.1 and MSTest 4.5.2 on .NET 11: the proof counts, the old test runs with a warning after a change of the method, and with `CI=true` the test fails in that case
and says what is different.

## When somebody changes the method

The proof no longer fits, whether the change is right or wrong. **Then the old test runs in its place**, and `dotnet test` ends with a warning that names the method:

```text
warning DIESIS001: NOT PROVED: IsNearest_holds is not proved for this code, and the old test ran instead, …
```

On a build server, where `CI` is `true`, it is a failure. If `global.json` names `Microsoft.Testing.Platform` as the runner, `dotnet test` shows the warning from Diesis 2.2.0, version 2.3 of that platform and the SDK of .NET 11
on. With an older one of these, or a test project that is not in C#, set `DIESIS_PROOFS_REQUIRED` to `1`, and it is a failure on your machine too.

To prove the new code:

```sh
dotnet build Cash.Tests -c Release
diesis --model Cash.Tests/bin/Release/net11.0/Cash.Tests.dll --out Cash.Tests/Proofs     # the methods that are there, from the code of today
diesis --prove Cash.Tests/Proofs
```

Often the old proof still goes through. If not, Lean says where it stops. You can then take the file with the proof away and ask with `--propose` again.

## When Diesis finds no proof

`--propose` ends with `PROVED`, with `NO` and a value, or with `OPEN`. Then it has written down what is left, and a person or an AI agent has to go on. [Some claims about loops](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/compiled-code.md#from-an-old-test-to-a-proof-with-one-command)
it proves alone. The others need a thought of yours: what is true after each round.

```csharp
public static int CountAbove(int[] amounts, int limit)
{
    int count = 0;
    foreach (int amount in amounts)
        if (amount > limit) count++;
    return count;
}
```

`--model` writes the model, and a file with an open theorem. The models and proofs that are there stay. The assembly of the tests is enough, since the product lies beside it:

```sh
diesis --model Cash.Tests/bin/Release/net11.0/Cash.Tests.dll Cash.Till.CountAbove --out Cash.Tests/Proofs --start TillProofs.lean
```

You write the claim in place of the first `sorry`, and the proof in place of the second. An editor with the Lean extension shows what is left to prove, if you open the folder `Proofs` in it. For a loop over a whole array, `loop_over_array` asks for one step as a function (here: one more if the amount is above
the limit), and then whether a round does this step and whether the end gives the result. The two `simp` lines are the same for most such loops:

```lean
/-- The number of amounts above the limit. No array of .NET has 2^31 elements. -/
theorem Cash.Till.CountAbove_is_right (amounts : Array (BitVec 32)) (limit : BitVec 32) (small : amounts.size < 2147483648) :
    (Compiled.Cash.Till.CountAbove amounts limit).returns fun r => r.toNat = amounts.toList.countP fun x => limit.toInt < x.toInt := by
  have counted : Compiled.Cash.Till.CountAbove amounts limit
      = .value (amounts.toList.foldl (fun count x => if limit.slt x then count + 1#32 else count) 0#32) := by
    apply loop_over_array amounts small 0#32 (fun count x => if limit.slt x then count + 1#32 else count) id
    · intro i count inside
      simp [Compiled.Cash.Till.CountAbove.loop1, index_within amounts small i inside, inside]
    · intro i count atEnd
      simp [Compiled.Cash.Till.CountAbove.loop1, index_at_end amounts small i atEnd]
  have := fold_counts (fun x => limit.slt x) amounts.toList 0#32 (by simp; omega)
  rw [counted, Outcome.value_returns]
  simpa [BitVec.slt_eq_decide] using this
```

Other loops have [their own theorems](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/compiled-code.md#proofs-that-come-back-again-and-again).

`diesis --prove` prints a test for each theorem that speaks about a model, but not for one that only helps another. To have the test of such a one too, name it behind the command.

## When something does not work

| What you see | What it means |
|---|---|
| `No model for … in …` | Diesis cannot say exactly what the method does, and does not guess. [What has a model](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/compiled-code.md#what-a-model-is). Often the calculation can be moved into a method of its own |
| `There is no …` or `… has no …`, for a method that is there | No test uses the project yet. Then the compiler does not tell the assembly of the tests about it. Write the old test first, or name the assembly of the project, which lies beside it |
| `omega could not prove the goal` | The claim is false for some input, or it needs another proof. Try the edge values first, `int.MinValue` before all others |
| `… is proved, but it does not replace the old test` | The old test calls a method that the theorem says nothing about. The message names it |
| `… does not state what the test says` | The theorem has changed since the test was written. The message has the new text |
| `is for Lean …` | The folder and the program are for two versions of Lean. The message has the right command |

## What you have to know

- **A green test here means**: for all arguments that the statement allows, it holds of this compiled method, if our translation of the code to Lean is right. The translation is
  **tested, not proved**. [What else you trust](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/compiled-code.md#what-you-trust).
- **Read the statement in the test.** A true theorem can say less than you believe.
- **It is about this method and what it calls, not about its callers.** Keep [a cheap test of what stands around it](https://github.com/michaelreaton/Diesis/blob/main/proving/docs/compiled-code.md#how-it-works).
- **It is for calculations**, not for files, databases, dates or threads. A short test runs faster than any proof.
- For Lean 4.37.0, 4.37.1 and 4.38.0-rc1 the package is `Diesis.Proving.Lean.4.37.0` and so on, and `diesis --lean 4.37.0 --model …` makes such a folder.
