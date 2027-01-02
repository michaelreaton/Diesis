# Proofs about compiled C#

A test runs a method on some inputs. A proof covers all of them. This page says how Diesis connects a proof in Lean with a compiled C# method, how to use it in a test project, and exactly what you
trust when such a test is green. If you have not done it yet, begin with [your first proof](first-proof.md): one test that was green, and five commands.

**In short.** A proof covers the claim as it is written, about the compiled code of this method and what it calls. The translation from compiled code to Lean is
[tested and not proved](#what-you-trust). What stands around the method still needs [a cheap test](#how-it-works).

## Which methods are worth it

- **Those that must not miss a case**: limits, overflow, a rule that an object has to keep after any sequence of calls.
- **Those with two ways to one result**: a fast calculation, and a simple one that everybody understands.
- **Those that a test can only sample**, because there are too many inputs. To check a proof takes the same time for any number of them, so it can also be faster than a very long test.
- **Not a simple calculation with a short test that tries everything.** That runs faster than any proof. The first proof of a run takes seconds, since the kernel starts and checks the whole
  file. Each further claim from the same file is almost free. So keep all proofs of a test project in one file. [What it costs](#what-it-costs) has figures.

## How it works

1. `diesis --model Shop.dll Shop.Pricing --out Shop.Tests/Proofs` reads the compiled code (IL, not source) and writes
   a Lean definition for every method, with the library and what else a Lean project needs.
2. You, or an AI agent, prove a theorem about these definitions in Lean. For arithmetic, bits and some claims about loops, [`diesis --propose`](#from-an-old-test-to-a-proof-with-one-command) does both steps by itself. `diesis --prove Shop.Tests/Proofs` builds the folder, checks the
   finished proofs with both kernels, writes them to `proofs.ndjson.gz`, and prints the tests.
3. At every run, one call reads the code of the loaded assembly, makes the
   model again, compares it with the one in the proof, checks the proof with the kernel, and compares the statement
   with the one the test names. No Lean is needed for this.

```csharp
[Fact]
public void A_price_stays_in_its_range() => Proofs.Verify(new CodeClaim
{
    Theorem = "Shop.clamp_moves_into_the_range",
    States = """
        ∀ (price lowest highest : BitVec 32), lowest.toInt ≤ highest.toInt →
        (Compiled.Shop.Pricing.Clamp price lowest highest).returns
          (fun (r : BitVec 32) => r.toInt = max lowest.toInt (min price.toInt highest.toInt))
        """,
    Fingerprint = "…",
    About = [Pricing.Clamp],
    Otherwise = _ => ManyInputs.Clamp(),
});
```

**The old test has to be about the same code.** `Verify` reads the compiled old test each time, without running it, and follows it through its helpers, lambdas and local types.
If it calls a method of your project that the theorem says nothing about, the test fails:

```text
Shop.clamp_moves_into_the_range is proved, but it does not replace the old test. The test uses this, and the theorem says nothing about it:
  Shop.Pricing.Discounted(int, int)
```

So a proof about an example that somebody copied from the product is not taken for one about the product, and a method that the test calls is not left out without a trace, as long as the code of the test says which one it is. What
the old test needs only to make its input or to compare results is named in `Apart` or `ApartTypes`, by a reference that the C# compiler checks. A fault there is not noticed any more.
What the compiler writes by itself, for a property without a body, an event or a record, needs no mention when the theorem speaks about the object: then it speaks about the fields behind that, too. It says nothing about a `static` field, about one that the structure of the object leaves out,
or about an object of another type. That also holds for a call by way of an interface, and for an object that the test gets from a method, as in `Shop.Newest().ToString()`. When `Newest` gives back an interface, nobody can read off which class the object has. Then `Shop.Newest().Cost()`
needs a theorem that no model can have, about the method of the interface, and the test stays, unless it names each class of the project that the object can have. With `((Price)Shop.Newest()).Cost()` it names the class, and a theorem about `Price.Cost` counts. For an object with the declared type
`object`, or with one of .NET such as `IComparable`, `Check` does not ask what it can be. There are [a few more ways](../../docs/changes.md#changes-in-230) for an object to come in that it [does not notice yet](https://github.com/michaelreaton/Diesis/issues/271). `CheckByRunning` sees what ran. So a test that subscribes to an event stays a test, and so does one that reads `settings.Limit` when the theorem does not speak about `Settings`. `Box<int>` and `Box<string>` are two types, and in a helper for every type, such as `Read<T>(Box<T> box)`, nobody can tell which one it is: a test with such a helper stays, too. If the test calls a method that its class overrides, C# may write down the method of the base class, which has a body of its own. Then both are asked for, and the
base class goes into `ApartTypes`. A call through reflection, or one that .NET makes for you, such as `CompareTo` while a list is sorted, cannot be
read off the code. `CheckByRunning` runs the old test once and names every method of the project that ran: use it on the day on which a proof takes over.
For a generic method, or one of a generic type, .NET does not say with which types it ran. So `CheckByRunning` takes a theorem about `Box<int>` for one about every `Box<T>`, and `Check` tells them apart where the test names them.
When another test that runs at the same time makes a dynamic method, .NET does not say for which of the two it compiled a small method in it. That one is named, too, and the message says so.

**Code in the test project counts as a part of the test.** A condition that stands beside the test is fine, and the theorem can speak about it. But if the product itself is in the same project as its tests,
`Verify` cannot tell the two apart, and does not report a method of the product that the theorem leaves out. Keep the product in a project of its own.

The build files of the package bring `Proofs/proofs.ndjson.gz` to the test program, and `Proofs` reads it from there. For a file with another name or in another place use
`CodeProofs.Open(path)`, which has the same methods.

`diesis --prove` and `diesis --claims proofs.ndjson.gz` print such a test for each theorem that no other theorem in the file uses, or for those that you name. The message of a failing test has
`States` and `Fingerprint`, too. The definitions behind the statement may stand in any order. When somebody changes `Clamp`, the old test in `Otherwise` runs in place of the proof and is told which method changed and how. The test fails if there is none. A whole
example is in [example](../example/README.md), and [the calendar of .NET](calendar.md) is a larger one.

**If the claim itself is a C# method, its meaning is in that method.** The theorem then says only that the method always gives `true`, so `States` and `Fingerprint` stay the same when somebody
changes it. The test notices the change, as with any other method. But after new proofs, whoever reviews them has to read the claim again: a weaker claim is proved more easily, and the test looks the same.

**An old test that ran is no proof.** It may pass although the change is wrong: that is why there was a proof. So `dotnet test` ends with a warning for each such claim, also when all tests are green:

```text
warning DIESIS001: NOT PROVED: Shop.clamp_moves_into_the_range is not proved for this code, and the old test ran instead, in A_price_stays_in_its_range. …
```

The build files of the package make it from notes in the folder `diesis-not-proved` beside the test program, for runners show nothing of a test that passes. Whoever starts the tests in another
way, such as `dotnet test Shop.Tests.dll` or from an editor, sees no warning. The note is in the output of the test then, if the runner keeps that.
With `Microsoft.Testing.Platform` as the runner, a test program in C# shows the warning itself, from version 2.1 of the platform on. `dotnet test` passes it on from version 2.3 and the SDK of .NET 11 on. With older ones, set
`DIESIS_PROOFS_REQUIRED` to `1`, so that the test fails.

**On a build server the old test does not stand in.** Where `CI` or `TF_BUILD` is `true`, as on GitHub, GitLab and Azure, `Verify` fails in place of running the old test, and says what is
different. `DIESIS_PROOFS_REQUIRED` decides it where you want something else: `1` for such a failure on any machine, `0` for the old test on the build server too. The check refuses
every change of the code, also one that is right: then the proof has to be made again.

**Two kernels.** Diesis has two, written apart from each other, and both check a proof file. `Kernels` in the answer is 2. It is 1 if the second could not finish, and
the message says why. If they contradict each other, nothing is proved.

The second one is many times slower. So on your own machine it is asked **once for each proof file**, and the first one in every run. What is kept is one small file with the day on which
the second kernel accepted the proofs, in `diesis-second-kernel` beside the test program and in `Proofs/.lake/diesis`. Its name is a SHA-256 hash over these things:

- the SHA-256 hash of the proof file, byte for byte;
- the build of the program with the first kernel, and the build of the second one (the module version ids of `diesis.dll` and `Diesis.Second.dll`);
- the version of Lean, the version of .NET that runs the tests, and the kind of processor.

If one of them is another, the name is another, and the second kernel is asked again. Whether the proof fits your *code* is never kept: this is compared in every run. **A build server neither reads
nor writes such a file, so there both kernels check everything each time**, unless you [give it a folder](#a-build-server-that-remembers) for them. Whoever can write into your output folder can write such a file, but could change the test program just as well. To have
both kernels again, delete the folders, or set `CI=true` for one run.

### A build server that remembers

A proof file seldom changes, and most of the time of a check goes into asking the second kernel about it again. A build server can keep the answer too, if you say where: `DIESIS_SECOND_KERNEL_RECORDS` is the whole path
of a folder that stays from one run to the next. On GitHub that is a cache:

```yaml
- uses: actions/cache@v4
  with:
    path: ${{ runner.temp }}/diesis-second-kernel
    key: diesis-${{ runner.os }}-${{ hashFiles('**/Proofs/proofs.ndjson.gz') }}
- run: dotnet test -c Release
  env:
    DIESIS_SECOND_KERNEL_RECORDS: ${{ runner.temp }}/diesis-second-kernel
```

**Every run still does this:** the first kernel checks the whole proof file, and each claim is compared with the code that is loaded. **Only this is left out:** that the second kernel looks again at a file that it has accepted
before, byte for byte the same, with the same builds of both kernels. A new or changed file is always checked by both.

**What you trust in addition is the folder.** Whoever can write there can say that the second kernel has accepted a file. A wrong proof still has to get past the first one. GitHub does not check what is in a cache, but
[a pull request cannot write one that other branches read](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching). If you want nothing to rest on an earlier run, as before a release, leave
the variable out there.

Measured with the 15 proofs of the [Shop example](../example/README.md), on four processors of a busy machine with 16 GB, whole runs of `dotnet test` in five alternating turns, medians:

| On a build server | on the clock |
|---|---:|
| the 15 old tests, with up to five million inputs each | 19.8 s |
| the proofs, both kernels in every run | 35.4 s |
| the proofs, with the kept answer | 10.0 s |
| the one run after the proofs have changed | 47.2 s |

`bash proving/scripts/ci-cost.sh` measures it again on your machine. We chose the number of inputs of the old tests, so take the difference between the proofs with and without the kept answer from this table, and the
time of old tests from your own.

### What still needs a test

**Keep a cheap test of what stands around the method.** A proof is about the method that it names. The lines that fetch its input and use its result were in the old test too, and nobody looks at them any more
when it is gone. In a trial on a real program we planted faults, and the first proofs
missed some that the old tests had found, all in the few lines between the proved method and its caller. A second test repaired that. It puts something trivial in the place of the proved method, such as a subclass
that overrides it, and then runs everything around it on every input. That is cheap without the slow calculation. With both, nothing that the old tests had found was missed.

**A method that C# cannot name in a test**, such as one of an internal class, goes into `AboutNames` as a text: `["System.Collections.HashHelpers.FastMod"]`. If several fit, the test fails and lists
them, and you add the types of the parameters or the assembly: `"Shop.Pricing.Clamp(int, int), Shop"`. A name that fits nothing is an error too, and no old test covers it up. An old test can only
reach an internal method of .NET by reflection, which cannot be read off its code. Leave `Otherwise` out for such a claim, and let the old test be a test of its own.

## Which slow tests a proof could replace

```sh
dotnet test Shop.Tests -c Release --logger "trx;LogFileName=times.trx"
diesis --slow-tests Shop.Tests/TestResults/times.trx Shop.Tests/bin/Release/net11.0/Shop.Tests.dll
```

It reads how long each test took, and from the compiled tests what they call of your project. It runs no test. For each of the slowest tests, and with `--all` for each test, it says one of these:

- `CLAIM`: the test itself can be read as a claim. The command for [the next step](#from-an-old-test-to-a-proof-with-one-command) stands beside it.
- `MODELS`: everything that it calls has a model. The claim is yours to write.
- `NO MODEL`, with the methods and what stands in the way.
- `NOTHING TO PROVE`: it calls no method of the project, such as a test that goes through reflection alone.

At the end come the seconds of each group. The first two together are **the most that proofs can save**, and the check of the proofs [takes time too](#what-it-costs). That something has a model does not say that a proof is easy.

**Expect little from an ordinary suite.** We asked about the suites of twelve public libraries, 11,539 test methods that took 2,183 seconds together. Of these, 3 seconds were in tests of the first two groups. The slow tests there start
many threads, write and read files, play whole games or work with objects that have no model. Proofs lower the cost of a suite that tries very many inputs of one calculation. If yours has none of these, a proof is worth it for what it says, and not for the time.
What can save time there without any proof is to [run only the tests that a change can reach](changed-tests.md).

## From an old test to a proof with one command

```sh
diesis --propose Shop.Tests.dll Shop.Tests.PriceTests.Roundtrip --out Shop.Tests/Proofs
```

It says the claim in words and in Lean, looks for three seconds for values that break it, and then tries to prove it, for at most two minutes (`--seconds`). It ends with one of these:

- `NO`, with a call that gives the wrong answer, as C#. Nothing is written. An object that C# cannot make with these fields, as one whose constructor calculates what it keeps, is told by them: `a Shop.Room with _doors = 0`. None of your constructors may ever make it, for the claim is about every value of the fields.
- `PROVED`, and the folder has a file with the claim and its proof. `diesis --prove` checks it with both kernels and prints the test.
- `OPEN`, and the file says what is left, with a `sorry` in the place of the proof.

It can make a claim of these:

| You name | The claim |
|---|---|
| a method that returns `bool` | It returns `true`, for every argument |
| a test with lambdas that return `bool` and use nothing from outside | The same of each of them |
| a test that asks with `Assert`, also in a loop over numbers or about numbers that it draws from `Random` | Each question has the wanted answer, for every number between the limits of the loop or the draw |
| a test that does steps on an object and asks after each of them | No step fails and no question gets the wrong answer, however many steps there are and whatever they draw |
| two methods with the same parameters and result, which write the same of what they are given (`--claim same`) | They end in the same way: the same result and the same in what they write, or the same exception |
| two methods, of which one takes what the other returns (`--claim back`) | The second one makes of the result what the first one was given |
| a method over an array or list (`--claim first-part`) | The first part of the input gives the first part of the output |

The types are those of the C# code. An `int` and a `uint` are two, also where both have 32 bits in the model. Only these count as the same: an array, a list, a span, a `Memory` and an interface such as `IEnumerable` with the same elements,
and two dictionaries with the same content. The sentence names the other type then. Each parameter is compared with the one at the same place, also one that a method does not use. A claim about a method that can be overridden is about that method alone, and says so.

`ref`, `out`, `in` and a plain value are four ways to take something, and each is compared with the same one. The struct that a method is called on is taken like a `ref`. There is one exception: when neither method changes anything that
it is given, such a struct and what is given with `in` count as a value, since nobody can tell them from a copy. The result of the first method of `--claim back` can go to a second one that takes a value or an `in`, and not to a `ref`.

**What a method changes before it throws** is not in its model, and the caller can see it. So two methods have no claim when one of them may have changed something at the exception and the other one has not. When both change the same
things, the sentence says that it does not speak of what is in them after an exception.

**A call in the sentence or in an example is C# only where C# takes this very method for it.** When another method has the same name, the arguments come with their types, as in `Shop.IsFree((long)0)`. Where that is not enough, or nobody here knows
whether it is, the sentence says it in words: `the method Shop.IsFree(int) with 0`.

`--given "0 <= used <= capacity"` is a limit for the arguments, and part of the statement. Several are joined with `&&`, or each has its own `--given`. An input has its name in C#, or the one that the theorem gives it. When a name can mean
two inputs, the command says so, and `@x` is the one that is `x` in C#. The limit is yours to say: Diesis does not guess it. **Read the claim before you use the proof.** Whether it is what the old
test meant, only a person can say.

Without help it proves claims about:

- arithmetic, comparisons, bits and masks without loops;
- two methods that write the same to the same places of an array or a list, one after the other, with values that are calculated in two ways, as `all[0] += x` and `all[0] = x + all[0]`;
- code with many conditions, divisions and calls one after the other, also many about `DateTime` and `TimeSpan`, but not all: months, `DayOfYear`, the order of two dates, and time spans below zero. The tactic `by_its_walk` goes through the method in the order in which it runs, gives every number a name and limits, and
  leaves out each way that the limits exclude. A loop is followed when it is known how many rounds it makes. For any other
  loop it runs the method on some numbers, guesses from them what holds before every round, and proves that by induction. It finds limits, places in a cycle such as the days of a week, and sums that keep pace with a
  counter, and what a loop by Euclid gives as the greatest common divisor of two numbers, but not the same with halves and shifts, and nothing about what stands in an array;
- anything about few inputs, such as one byte, `n % 200` of a longer number, or numbers with `--given "1 <= n <= 20"`: Lean's kernel runs the method for each of them, with its loops. That goes up to 8,192 inputs, and to fewer when one run takes long;
- the first part of the input and the output of a calculation with loops over arrays and lists: running values, windows, a growing list, a result that is one shorter or longer, several loops one after the
  other, in one method or in methods that it calls. It follows both runs at once and finds out what holds of the variables of both before each round;
- two methods that do the same in loops of the same number of rounds, also when one of them has another kind of loop, other names, another order of the lines, or a method of its own for a part;
- steps on an object, when the questions of the test, or simple limits of its numbers, stay true from one step to the next.

For everything else it still looks for values that break the claim, and otherwise says `OPEN`. It never says `PROVED` for something that Lean has not accepted. For the bits it asks Lean's SAT solver, and the answer
is checked again in the kernel by a checker that is proved in Lean, so no further axiom is needed. A claim about a calculation with several loops can take a minute or two. Give it more with `--seconds`. In a new folder Lean needs
a minute or two more before it can use `by_its_walk`, and a claim that is proved without it does not wait for that.

What a test asks beyond the claim, such as a question after the last round of a loop, is listed in the answer. That part of the test stays a test.

## From a method to a proof, step by step

For a person, and for an AI agent that is given a method and a claim in words. Every step says yes or no in a few lines.

1. `diesis --model Shop.dll Shop.Pricing.Clamp --out Shop.Tests/Proofs --start ClampProofs.lean` writes the model, and a file with an open theorem: its parameters and the
   call are there, and a comment says how such a proof often begins. Models that are in the folder stay. If there is no model, the answer names the instruction and the reason. Then the test stays a test.
2. Write the claim in place of the first `sorry`. **Read it again as a statement about all inputs**: this is the step at which a wrong idea of the method shows. What has to be true
   before the call becomes a hypothesis, and a reader of the test sees it.
3. Prove it. An editor with the Lean extension shows what is left if you open the folder `Proofs`, and so does `lake build` in it. `numbers` proves most claims about code without loops.
   For a loop, take the theorem from the [table below](#proofs-that-come-back-again-and-again) whose line says what your test says.
4. `diesis --prove Shop.Tests/Proofs` builds the folder and checks all finished theorems about models, from all files in it. A theorem with a `sorry` is named and left out, and so is one whose statement names no model itself. It prints each test in C#, ready to paste.
5. Put the old test into `Otherwise`.
6. Run it with `DIESIS_PROOFS_REQUIRED=1`. If the old test uses more than the theorem speaks about, the message lists what is missing.

After a change of the code, `diesis --model Shop.dll --out Shop.Tests/Proofs` without a name writes the models that are there anew, and step 4 follows.

**After an update of `Diesis.Proving`** a model can look different although your code is the same, because Diesis has learned to say more. Then the test says that nothing is proved, and does not pass by mistake. Do the same
two steps with the new `diesis`, and paste the new `States` and `Fingerprint`. The old proofs often still go through.

**Many attempts at one proof**, by a program or an agent: keep the library checked, and ask the kernel about each attempt with a [`ProofSession`](https://github.com/michaelreaton/Diesis/blob/main/docs/library.md).

```csharp
ProofSession session = ProofSession.Open("library.ndjson");       // lake build DotnetPatterns && lake env leanexport DotnetPatterns Compiled > library.ndjson
CheckResult answer = session.Check("attempt.ndjson");             // lake env leanexport ClampProofs -- Shop.Pricing.Clamp_is_right > attempt.ndjson
bool proved = answer.Declarations.TryGetValue("Shop.Pricing.Clamp_is_right", out DeclarationInfo? theorem) && theorem.IsProved;
```

`IsProved` says that there is a complete proof of *some* statement. That it is the agreed one, and about the code that is loaded, only the test of step 6 says.

If a claim cannot be proved, look for an input against it first: put the edge values in, `int.MinValue` before all others. A proof that does not come is often a fault in the code or
in the claim.

## What is proved in a project, and what is not

```sh
DIESIS_PROOFS_REPORT=$PWD/proofs dotnet test Shop.Tests -c Release
diesis --proved proofs Shop.Tests/bin/Release/net11.0/Shop.dll
```

With `DIESIS_PROOFS_REPORT`, the tests write what they find into a folder, and each old test runs once more beside its proof. So this run takes as long as before there were proofs. It has
two uses:

- **It measures.** `diesis --proved` says how long the old tests took and how long the proofs.
- **It compares.** A test fails if its claim is proved and the old test finds a fault all the same. Then the theorem says less than the test, or the test looks at something else, or Diesis
  has misread the code. All three are worth knowing. Do it once in a while, for example each night.

Then come the methods of each assembly you name: in the statement of a theorem, only called by such a method, with a model and no theorem, and without a model, with the reason. The last
two groups are what only tests look at. It does not say whether a theorem says *enough* about a method: `--all` prints every statement, so that a person can. The exit
status is 0 when each claim is proved and each assembly is the build that the tests have run with.

## What a model is

| C# | Lean |
|---|---|
| `int`, `uint`, and other integers; enums | `BitVec 32` and so on. The sign is in the operation, as in the machine |
| `Enum.HasFlag` | `(value & flag) == flag` in the enum's underlying type, when both sides come from the same concrete enum type (also in a generic method closed to one 32- or 64-bit enum); 8- and 16-bit generic `HasFlag` (where .NET 10 and 11 can read upper register bits, dotnet/runtime#138344), another enum type, null and other boxed values stay refused |
| `bool` | `Bool` |
| `char` | `BitVec 16` |
| `Int128`, `UInt128` | `BitVec 128`, as exact as the shorter ones |
| `System.Numerics.BigInteger` | `Dotnet.BigInteger`, a whole number (`Int`) of at most 2147483584 bits: see below |
| `BitOperations.PopCount`, `LeadingZeroCount`, `TrailingZeroCount`, `Log2`, `RoundUpToPowerOf2`, `IsPow2`, `RotateLeft` and `RotateRight`, and the methods of the number types with these names | `Dotnet.BitOperations.popCount32` and its like, which say what is counted. `by_its_bits` proves such claims as "a `ulong` has at most 64 ones". The other methods are shifts and sums. Not for `nint` and `nuint`, and not `int.Log2` and `long.Log2`: .NET 10 and 11 do not always throw for a negative number as their code says (dotnet/runtime#133711, #135816). Use `uint.Log2` or `BitOperations.Log2` after a check of your own |
| a call | `Dotnet.Outcome α`: `.value r`, `.throws e`, or `.unfinished` for a call that never ends |
| `checked`, division, `throw` | an `if` that ends in `.throws` with the type of the exception. Exception classes of your own program and pure helpers that make and return an exception for `throw Make(...)` (or `null`, throwing `NullReferenceException`) have a model when the constructors do only what is known to be harmless: call a constructor of the base class or of the same class, calculate without an exception and without a loop, write fields of the new exception, set `HResult`, `Source` and `HelpLink` where no class of yours overrides them, and make a text (with `+`, `$"..."`, or `string.Format` with a validated constant format and built-in arguments). The same goes for .NET's own exceptions: `new AggregateException(...)` can throw another one and is refused. An exception class with the full name of one of .NET is refused, too. On ways where every path ends in a `throw`, harmless message building (`string.Format` with a validated constant format and built-in arguments, `FormattableString.Invariant`, and strongly typed `.resx` string getters backed by an embedded resource with main-assembly fallback) gives an unknown text for the exception only; a resource text used as a `string.Format` format, a user type's `ToString`, `DateTime`/`DateOnly`/`TimeOnly`/`DateTimeOffset` without `CultureInfo.InvariantCulture`, another `IFormatProvider`, or reading `Message` in a `catch` stays refused. The guards of .NET write their values into the message, too, so `ArgumentOutOfRangeException.ThrowIfGreaterThan(a, b)` has a model for numbers and none for a `DateTime` or a type of your own |
| `try` with `catch` or `finally` | the way goes on in the first block that catches the exception, with the variables, fields and arrays as they were before the line that failed. Which types a `catch` covers comes from the class tree of .NET and your own exception types. A `finally` is there on every way out |
| `catch (X e) when (...)`, `throw;` | the conditions are asked one after the other. What one has changed stays, also when it says no, and one that throws says no. `throw;` throws what the block around it has caught, and `e is Y` has its answer, since the model knows which exception it is. .NET asks the conditions before it runs an inner `finally`, and where a model would do it the other way round, the method is refused |
| `==`, `!=` and `Equals` of a record struct, or of a record class that is not derived from another one, with whole numbers, `bool`s, `decimal`s, texts, and other records, structs or classes that implement `IEquatable` of themselves | the comparison of every field, with the `Equals` that the type of the field has for itself. That code needs a model: `Guid`, `BigInteger` and `Uri` have none there. The same goes for a field that is a `double`, a `float` or an `nint`, for a number, `bool` or struct with a `?`, as `int?`, and in a record class for a `DateTime` and for a class that has its `IEquatable` from a generic base only. `==` asks first whether both are one object, so it is refused where Diesis does not see that the `Equals` of a field is true of itself. Two that are null are equal. A field that is compared by asking whether both are one object, such as an array or a list, is refused. For a record from which another may be derived the model has [a condition](#an-object-of-a-derived-class), unless it is `sealed`. The same goes for `with`. `r == null` has the condition, too, when `r` can be there: an object of a derived record answers with its own `Equals`. `r is null` has none |
| a method of an interface or a base class in generic code, `static int Of<T>(T shape) where T : IShape => shape.Area();`, for a struct or a `sealed` class | the method that .NET runs: the one that the class names for it (`int IShape.Area()`), else the public one of the class that lists the interface, or of its base class, and the last `override` of it. A method that only has the same name, as one with `new`, does not count, and neither does one that only a type argument makes alike: a `Box<T>` with `F(int)` has no method of its own for `F(T)`, also when it is a `Box<int>`. Refused by name where this is not certain: a body in the interface itself, an interface with `in` or `out` that a derived class has for another type, a base class that has filled the place in another way than a derived one that lists the interface again, a generic method, and what every object has from .NET |
| `if (ReferenceEquals(this, other)) return true;` at the beginning of an `Equals` or `==` that you wrote | nothing: the model compares the fields. That is only done when the comparison also gives `true` for one object handed in twice, which is looked at each time. Every other question whether two references are to one object is refused |
| a method that calls itself, with numbers, `bool`s and structs of them | `Dotnet.recursion` of a definition for one call, `NAME.itself`, which is given what to call. The call may not be in a loop, after one, or in a `try` |
| a call of another method | its model. For a `virtual` one see [below](#an-object-of-a-derived-class). Methods of .NET itself are read in the same way, from their own IL, apart from [a few](#what-you-trust) |
| `string` | `Dotnet.Text`: `.null`, or `.of` with the characters as .NET has them, 16 bits each. A text of the code stands beside its numbers in a comment. `==`, `!=`, `Equals` with a `string`, null tests, `string.IsNullOrEmpty`, `switch`, `Length`, `s[i]`, `foreach`, `+` of two or more texts, `string.Concat` of two to five spans, `Substring`, `s[1..3]`, `Remove`, `Insert`, `PadLeft`, `PadRight`, `Contains`, `StartsWith`, `EndsWith`, `IndexOf`, `LastIndexOf` and `Replace` for a character, and with `StringComparison.Ordinal` for a text (`Contains(text)` and `Replace(text, text)` go by the numbers of the characters without it, and `LastIndexOf` with a start is refused), all of these but `Replace` also [without regard to case](#texts-without-regard-to-case), [`string.Compare` and `string.CompareOrdinal`](#which-text-comes-first), `IndexOfAny` and `LastIndexOfAny`, `Trim`, `TrimStart` and `TrimEnd` without an argument, with one character and with several, `ToCharArray`, `AsSpan`, `AsMemory`, `CopyTo`, `TryCopyTo`, `new string(char, int)`, `new string(char[])`, `new string(ReadOnlySpan<char>)` and `string.IsNullOrWhiteSpace` have a model |
| `char.IsLetter`, `IsDigit`, `IsLetterOrDigit`, `IsUpper`, `IsLower`, `IsNumber`, `IsPunctuation`, `IsSymbol`, `IsSeparator`, `IsControl`, `char.GetUnicodeCategory`, and the `char.IsAscii…` methods | what .NET does: it looks up the first 128 or 256 characters in a small table, which is in the model. For all others it asks a table that grows with Unicode. The model has `Dotnet.Unicode.category` for that one, and all that is known about it is that the same character has the same answer each time. So it is proved that no digit of ASCII is a letter, and no claim can say whether `ł` is one. `char.IsWhiteSpace` is known for every character: `Dotnet.Unicode.isWhiteSpace` names all 25 |
| `System.Text.Ascii`: `IsValid`, `Equals`, `EqualsIgnoreCase`, `ToLower`, `ToUpper`, `ToLowerInPlace`, `ToUpperInPlace`, `FromUtf16`, `ToUtf16`, `Trim`, `TrimStart`, `TrimEnd` | what .NET does. The methods that write end at the first character or byte that is not ASCII, or where the destination is full, and say how many they have written. The rest of the destination stays as it was. The source, the destination and the variable for the count have to be [different places](#two-places-and-not-one): `ToLower` and `ToUpper` throw when the first two overlap, and `FromUtf16` and `ToUtf16` do not, and then give something else |
| `ToLowerInvariant` and `ToUpperInvariant` of a `char`, a `string` or a span | a model where Diesis sees that all characters are ASCII: a constant text, or behind a question such as `Ascii.IsValid(s)`, `char.IsAsciiLetter(c)` or `c < 128`, also after `Trim`, or `Replace` with ASCII in place of what was there. For others it depends on the settings of the machine, and that is refused |
| `Path.GetFileName`, `GetFileNameWithoutExtension`, `GetExtension`, `HasExtension`, `EndsInDirectorySeparator`, `TrimEndingDirectorySeparator`, `IsPathRooted` and `GetPathRoot` | what .NET does on Linux and macOS, where only `/` separates two names. Some of them have no model [on Windows](#what-you-trust) |
| `Path.Combine` and `Path.Join` of two or three parts | the code of .NET, with the rules of the system on which the proof is made: on Windows a drive and `\` count too. A part that is rooted makes `Combine` forget those before it, so "the result is below the folder" is false for `Path.Combine("/srv/shop", name)`, and `diesis --propose` says so with an example. The lengths are added up with `checked`, and a `string` in a theorem can have any length below 2^31. So a claim about all names has to say how long one can be, as in `name.Length > 4096 \|\| ...`. With four parts or more they are refused |
| a text with values in it, such as `$"{count} of {limit:N0}"`, `"no row " + row`, `row.ToString("X8")` or `string.Create(CultureInfo.InvariantCulture, $"...")` | nothing: what it says depends on the culture. It can become the message of an exception, also of a class of your own, or not be used. A method that gives it back, compares it, stores it in a field or asks for its length is refused. The values can be numbers, also `float`, `double` and `decimal`, `bool`, `char`, enums, texts, and those with a `?`, with a format that .NET has for the type and a width of at most 1024. What stands between the braces is calculated, and can fail. A value of another type, such as an object, a tuple or a `DateTime`, is refused, since writing it runs other code. A copy of a `DefaultInterpolatedStringHandler` is refused, too: both would give the same array back to .NET |
| `T[]` | `Array α`. An index outside is `.throws .indexOutOfRange`. The length is `BitVec.ofNat 32 a.size` |
| `Span<T>`, `ReadOnlySpan<T>`, `Memory<T>`, `ReadOnlyMemory<T>` over an array or text, and a table such as `ReadOnlySpan<int> t = [3, 5, 7]`, also one of two tables that properties give, as in `isLeap ? Days366 : Days365` | the same `Array α`. Index, `Length`, `IsEmpty`, `Empty`, `foreach`, `Slice` and `[1..3]`, `AsSpan`, `AsMemory`, `Span`, `ToArray`, `ToString` (for `char`), `Clear`, `Fill`, `Reverse`, `CopyTo`, `TryCopyTo`, and the search and comparison methods of `MemoryExtensions` (`IndexOf`, `LastIndexOf`, `Contains`, `StartsWith`, `EndsWith`, `Trim`, `TrimStart`, `TrimEnd`, `IsWhiteSpace`, `SequenceEqual`, `IndexOfAny`, `LastIndexOfAny`, `ContainsAny`, `IndexOfAnyExcept`, `LastIndexOfAnyExcept`, `ContainsAnyExcept`, plus `Equals`, `Contains`, `StartsWith`, `EndsWith`, `IndexOf` and `LastIndexOf` for characters with `StringComparison.Ordinal` or `OrdinalIgnoreCase`, and `CompareTo` with `OrdinalIgnoreCase` only) have a model. What is written through a span or memory is written to the array. See [below](#spans) |
| `BinaryPrimitives` | `ReverseEndianness` (8 to 128 bits), `Read…`, `TryRead…`, `Write…` and `TryWrite…` in little-endian and big-endian order for 16- to 128-bit whole numbers over `byte` spans, with `ArgumentOutOfRangeException` on short spans |
| `List<T>`; `IReadOnlyList<T>`, `IReadOnlyCollection<T>`, `IEnumerable<T>` | the same `Array α`, with the elements in their order. Index, `Count`, `Add`, `Clear`, `ToArray`, and `foreach` have a model. An index outside is `.throws .argumentOutOfRange` |
| `Dictionary<K, V>`: `d[key]`, `d[key] = value`, `Add`, `ContainsKey` and `TryGetValue`; `IDictionary<K, V>`, written to by `d[key] = value` only | `Array (K × V)`: the pairs that were written, in their order. The last pair with a key is the one that counts, and `Dotnet.lookup` finds it. The order in which .NET lists them is not in it. A method that looks for a key or writes one, in a dictionary that it is given, has [a condition](#what-a-dictionary-has-for-a-key) |
| a lambda, a local function or a method handed to another method of your code | the called method has a model for each function that it is given |
| LINQ over an array, a list or the characters of a `string`: `Where`, `Select`, `Take`, `Skip`, `TakeWhile`, `SkipWhile`, `Distinct`, and at the end `Sum`, `Average`, `Max`, `Min`, `Count`, `Any`, `All`, `First`, `Last`, `Single`, each of these three with `OrDefault`, `ToArray`, `ToList`, or `string.Concat` of a query that gives `char` | one loop from the first element to the last, read when the end is called and not before. Each element goes through all steps before the next one is read, and an exception of a lambda comes where .NET throws it. `Take` stops the loop when it has enough. `Distinct` keeps the first of the elements that are equal. A `string` that is null gives an `ArgumentNullException` at the first step |
| `OrderBy`, `OrderByDescending`, `ThenBy`, `ThenByDescending`, `Order`, `OrderDescending` and `Reverse` in such a query, by whole numbers of 8 to 128 bits, enums, `char`, `bool`, `double`, `float` or `decimal` | `Dotnet.sortBy`: the elements in the order of their keys, where those with equal keys stay as they stand. `values.Order().ToArray()` is `Dotnet.sortBy BitVec.sle values values`. See [below](#orders) |
| a `static readonly` number, struct or text | its value. An array becomes a definition with its elements, up to 1,024: `Compiled.Shop.Prices.Rates`. When a number in the table changes, the proof no longer fits. A table can be chosen first, as in `(isLeap ? Leap : Usual)[month]` |
| `Array.Fill`, `Clear`, `Copy`, `CopyTo`, `Reverse`, `List.AddRange`, `List.Reverse` | what they do, with the exceptions of .NET in their order. Into an array of a class that is not `sealed`, or of an interface, nothing is written, by these or in generic code, unless `ToArray` of the same method made it: it can really be an array of a derived class, and .NET throws for an object that is none of these. `Reverse` only moves what is there, so it has a model for each array of numbers, texts, structs, or objects that never change. That of objects that can change is refused, and so is `List.Reverse` of a part. Clearing an array of objects, or of structs with an object in them, leaves null there. It has a model for `string`, and where the type says that null can be there, as `Node?[]` does |
| `Array.Sort`, `List.Sort` and `Sort` of a span, for whole numbers of 8 to 128 bits, enums, `char` and `bool`, without a comparer | the same `Dotnet.sortBy`. Equal numbers are the same number, so nobody can see which of them stands first. For `decimal` one can, since `1.0` and `1.00` are equal and print differently, and for structs and objects too, so these are refused. `double` and `float` have [an unknown order](#numbers-with-a-rounding-of-their-own) |
| `Array.IndexOf`, `List.IndexOf` and `List.Contains`, also `LastIndexOf`, for whole numbers, `bool`, `char`, enums and `string` | one loop that compares each element, with -1 at its end. Other elements are refused, because their own `Equals` may say anything, and so are `nint`, `LastIndexOf` with a start, and `List.IndexOf` with one |
| `foreach` | a loop with the number of the next element. A change of the list during it is refused |
| `double`, `float` | `Dotnet.Double` and `Dotnet.Single`, `decimal` is `Dotnet.Decimal`: see [below](#numbers-with-a-rounding-of-their-own) |
| `DateTime.AddDays`, `AddHours`, `AddMinutes`, `AddSeconds`, `AddMilliseconds`, `AddMicroseconds` and `TimeSpan.FromDays` … `FromMicroseconds` with a whole number | exact 64-bit arithmetic, preserving all bits and `DateTimeKind`, when the compiled code shows a whole number (a conversion from an integer or a whole constant). Precision-losing 64-bit conversions on `AddMicroseconds` and `TimeSpan.FromMinutes` … `FromMicroseconds`, and constant `double.NaN` on `DateTime.Add…`, are refused by name; other `double` arguments keep their `Dotnet.Double` model |
| an object that nothing can change after its constructor, such as most records | its fields, as for a struct. Two variables may have the same one |
| `int?`, `(int, long)`, generic types and methods | a structure or a definition for each choice of type arguments: `Stack_of_int.Pop`. `GetValueOrDefault()` of a `T?` whose struct has an object in it has a model only after a question whether there is one, as in `a ?? b`, `a?.Field` and `a is { } b`: behind a null, .NET has a struct with null in it |
| `typeof(T)` where `T` is known | evaluated at translation time: `==`, `!=`, `Equals`, `ReferenceEquals`, `TypeHandle`, `IsValueType`, `IsEnum`, `IsPrimitive`, `IsArray`, `IsSZArray`, `IsClass`, `IsInterface`, `IsAbstract`, `IsSealed`, `IsByRefLike`, `IsNested`, `IsGenericType`, `IsGenericTypeDefinition`, `IsConstructedGenericType`, `ContainsGenericParameters`, `IsPointer`, `IsByRef`, `IsGenericParameter`, `Name`, `Namespace`, `BaseType`, `GetElementType`, `GetEnumUnderlyingType`, `GetGenericTypeDefinition`, `Type.GetTypeCode`, `Nullable.GetUnderlyingType`, passing a known `Type` to a helper, and round-trip `box`/`unbox.any` on the exact same non-nullable value type |
| a struct or class with fields | a `structure` with a field for each of them, those of a base class first. Fields without a model are left out, and the comment above the structure names them. A type, method or field with the name of a word that the models use themselves (`Array`, `BitVec`, `Bool`, `Compiled`, `Dotnet`, `Nat`, `Unit`, `decide`, `max`, `min`) has a prime behind it: `Array'`. With `LayoutKind.Explicit` this is so only when no field lies over another, which the translator checks |
| a method of an object, an array or object as an argument, `ref`, `out`, `in` | the model is given what is in the place, and gives back what is there afterwards, behind the result: `Outcome (Bool × Stock)` |
| an `out` struct, or one in a local variable, that is filled field by field: `result.X = left.X; result.Y = left.Y;` | the struct that is there at the end. Nothing may read a field before it is written, also no method that is given the struct, and a method that returns has written each field of an `out` struct on every way. A field that is a struct without fields needs no write. This is for structs in which each field is a number other than `nint` and `nuint`, `bool`, `char`, an enum, or a struct of these, such as a date, a `Guid`, a `Vector3`, a nullable or a tuple. One with a text in it, or with an object that never changes, has to be written as a whole first, by a constructor or with `default`. One with an array or an object that can change has no model here. When the method is also given something else by reference, or an object, `result` could be a part of that, as in `Add(ref left, ref right, out left)`: the second line would read what the first one wrote. Then the model has [a condition](#two-places-and-not-one) |
| a parameter or field that C# writes with a `?`: `int[]? values`, `Stamp? Stamp`; a parameter, field or property with `[AllowNull]` or `[MaybeNull]`; such a property of an interface; a method that returns null on some way | `Option`: `none` for null. `== null`, `is null`, `is { Length: > 0 }`, `?.`, `??`, `??=` and the way without a test have a model. A use of null is `.throws .nullReference` |
| a parameter of the type `object` that the method tests for one type, as `Equals(object? obj)` does: `obj is Stamp other`, `obj as Stamp`, `(Stamp)obj` | `Option` of that type. `none` is null and every object of another type, for the method cannot tell them apart. If it also asks for null, `none` is null and `some none` is an object of another type. The comment above the model says which. The type is a number, `bool`, `decimal`, an enum, a struct or a class of your code, and only one for each parameter |
| a method that gives back an object it was given, as `Order Add(int item) { …; return this; }` does for calls in a row, or an array or list that is in a field of it, or null in place of it | the caller goes on with that same place: what it writes through the result is in the object, and the other way round. It has to be the same place on every way. One of two parameters, the element of an array, a new array on one way and the old one on another, and an object that comes back as its base class are refused |
| a constructor | `Stock.new`, which gives the new value |
| a constructor, a method or a property that keeps an array, a list or an object it is given: `_items = items;` | the field has it, and the caller goes on with that same place: after `var keepsake = new Keepsake(items);` a write to `items[0]` is seen in `keepsake`. For an array that the caller got itself, both may be read and neither may be written, and the object that has it may not be given back. The field has to have it on every way that returns, and the method itself may not write into it. Two fields for one array, and an array that is kept only sometimes, are refused |
| `(isBack ? a : b)[0]`, `ref first ? ref x : ref y`, `up ? Raise : Lower`: a choice between arrays, objects, places or delegates | an `if`, and what comes then stands in both branches, each with its own array. With more than 16 ways at once the method is refused |
| a loop | `Dotnet.loop`, with one definition for a round. No limit is built in: a loop that does not end is `.unfinished`, and a theorem that says it returns something has to prove that it ends. Where a `goto` leads into the middle of a loop, what runs from there to the next round stands once more in front of the loop. Only when a `try` block of the loop is in the way of each such jump is the method refused |
| several loops in loops, one after the other, that are left from the inside with `goto` | What comes after a loop is part of the round that leaves it. Where that would give a method more than about five copies of each part, it is a definition of its own, `NAME.rest1`, which each way out calls. A method with more than 5,000 parts on all its ways has no model |

`(M x).returns fun r => …` says that the call returns a value, and that the value has a property. It is false for a call
that throws or never ends. `(M x).ifReturns fun r => …` says it only for calls that return: use it where an exception is right, too.

A rule that an object keeps after every call is a theorem about its constructor and each of its methods: the rule holds for a new object, and if it holds before a
call, it holds after it. [Stock.cs](../example/Shop/Stock.cs) is such an object. Look for a method that you forgot: the kernel cannot know that there is one.

Debug and Release builds of the same source give the same model for the shapes in our tests, so a proof lasts from one to the other.
Where they do not, the test reports changed code. It never compares less.

**Everything else is refused, by name.** `diesis --model` prints the method, the instruction and the reason. Among the things
without a model today: the bits of a `double` or `float` (`BitConverter.DoubleToInt64Bits`: "not a number" has many patterns, and a model does not say which), texts and hash codes of a `BigInteger`, `Count`, `Remove` and `foreach` of a dictionary, a static field that can change, a call that can fail in a `try` that catches it, `new` for an object with a finalizer, two methods that call each other, a method that calls itself with an array, an object or a `ref`, a call of a delegate from a field or from the caller of the method that you name, and calls through an interface other than those above, except of [its properties](#an-object-behind-an-interface).
Of LINQ, these are refused:

- `values.Sum()` over whole numbers in an array or a list, without a step before it, unless the array is made in the same method with fewer than 16 elements. From 16 elements on, .NET adds such numbers in several sums side by side, as many as the processor has room for. One of them can overflow where a sum from the first to the last does not, so what the method does depends on the machine. The same goes for `Average()` of `long`. `values.Sum(x => x)` goes from the first to the last, throws on every machine for the same inputs, and has a model.
- `Max` and `Min` of `double`, and `Sum`, `Average`, `Max` and `Min` of `float`. `Max` and `Min` have a model for `decimal`, `char` and whole numbers up to 64 bits. Every other type is refused, and so is every other method of LINQ, such as `GroupBy`, `SelectMany` or `Contains`. A range or a default of your own, as in `Take(1..3)` and `LastOrDefault(-1)`, too.
- a lambda that can fail or that changes something, where it depends on the build of .NET for which elements LINQ calls it: before `Last` and `LastOrDefault`, in a `Select` with `Any()` behind it and no filter, in a `Select` with a `Take` or `Skip` anywhere after it, and anywhere in a query with two `Take` or `Skip` in a row, with an order, or with `Reverse`. .NET has two builds of LINQ, one for speed and one for small programs, and only some of its ways ask the lambda for each element.
- An order by a `string`, because each culture has another one, by a type of your own, or with a comparer.
- `Distinct` of anything but whole numbers, enums, `bool`, `char` and `string`: other types can have an equality of their own. So has `decimal`, where `1.0` and `1.00` are equal and print differently.
- a query that is given back, handed to another method, walked with `foreach`, or used in a loop outside of which it was made. End it with `ToArray()` or `ToList()` first.
- a lambda that changes an array or list of its method, or the object with the list that is walked. One that only reads them has a model.

Objects that can change may stand in an array or a list, and a method may read them there. One that changes such an object is refused, for two places could have the same one. A new array or object may be put into a list or a dictionary if nothing changes it afterwards.
A method with two references that could be to one place does something else when they are, if it writes to one of them, also if it writes back what was there or ends with an exception: two arrays of one type, two `ref int`, or an array and an object with such an array in a field. An object can also be in a field of its own, when the field is for a class or an interface that its own class has above it. And a `ref`
can be to an element, a field or a value of a dictionary, whatever stands there: a number, a text, or a record that never changes. If the
method that calls it gives it two different ones, the caller has a model. The method itself has one [for calls with different places](#two-places-and-not-one).
So is one that gives away an array or object that it goes on using. Copy it, or write the loop yourself, and there is a model. Where a method calls such a method, it has no model either.
Two objects out of lists, arrays or dictionaries can be one, and so can one of them and what was put in. So a method that hands both to another one, which needs them to be two, has no model. A copy of a list has the objects of the list, also when the copy stands in another list or in an object, and also when the objects are in the fields of a struct or tuple in the list. Only where all of them were made in the method itself, or by one that was given no array or object, are they known to be others than those of the caller. Refused too is `ref`, `in` or `out` to an array or an object that can change: a model has what is in the object, and not which
one stands in the caller's variable.

Refused is also what does one thing with an object that may be null, and another thing that can fail, where it is not certain which of the two exceptions comes: `shelf.Books.Count += values[i]` when `Books` may be null and `i` outside. C# reads the left side first,
but on x64, .NET may throw the exception of the right side first. It is so when a field of the object is read and then written with what was read, in one statement or in several, and when the place of a field is taken before something else can fail, as in
`shelf.Books.Position.X = values[i]` and `ref int place = ref shelf.Books.Count; place = values[i];`, which .NET 10 can get wrong, too. Methods, properties and lambdas that are called count, also when they find the null themselves. An earlier use of the object does not
help: `if (shelf.Books.Count > 0) shelf.Books.Count += values[i];` is refused as well. The first use of a class can fail, too, when it has a static constructor or a value behind a `static` field: `shelf.Books.Count += Prices.First;`.
Ask first whether the object is there, `if (shelf.Books is { } books) books.Count += values[i];`, or calculate the other thing first, `int value = values[i]; shelf.Books.Count += value;`, and there is a model.
Four forms are refused although it is certain what comes: a loop with `shelf.Books.Count += values[i]` behind `if (shelf.Books == null) return;`, where `books` of the first example helps, a new object that is made before the read, as in `shelf.Books = new Books { Count = shelf.Books.Count + values[i] }`,
another field of the object that is written and then read, and a field of a second object that gets what was read, when C# says of that object that it is there.

Of a text, everything is refused that depends on a language or on more than its characters: `Compare` without `StringComparison.Ordinal` or `OrdinalIgnoreCase`, `Compare` and `CompareOrdinal` with two places at which they begin, `CompareTo` of a `string`, `ToUpper`, `ToLower`, `StartsWith`, `EndsWith` and `IndexOf` with a text and without a `StringComparison`, `Equals` and every search with another `StringComparison` than `Ordinal` and `OrdinalIgnoreCase`, a text made from a number,
`GetHashCode`, which differs from run to run, and whether two texts are the same object: `(object)a == b`, `ReferenceEquals` and `string.Intern`. So are `Equals` of a record class with an `object`, and `char.ToUpper`, `char.ToLower` and their relatives, which change a character as a language wants it. Only of `ToUpperInvariant` and `ToLowerInvariant`, and only for what is ASCII, there is a model: see the table above.

### Texts without regard to case

`name.EndsWith(".pdf", StringComparison.OrdinalIgnoreCase)` compares the upper case of the characters. For ASCII .NET has a table of its own. For all others it asks the library of the computer on which it runs, and not all of them
say the same: a newer one knows more letters. So `Dotnet.Unicode.sameIgnoringCase` knows the upper case of ASCII, and has an unknown function for every other character. It is proved that `"a.PDF"` ends in `".pdf"`, and no claim can
say whether `"é"` is equal to `"É"`, nor that it is not.

Some things do not depend on the computer, and the model has them. Equal texts have one length. No character outside of ASCII is equal to one of ASCII, also not the sign for Kelvin to `k`. And half of a character with two
halves is equal to itself alone. The tests compare each character of ASCII with every one of the 65,536 characters of 16 bits, and each half of a character with all that have a second case and with all other halves. They run with
`InvariantGlobalization`. Once, on 1 January 2027, a program compared each of the 65,536 with each, on Linux with .NET 10.0.16 and 11.0.1, both with ICU 78.2 and with `InvariantGlobalization`. We have not measured it on Windows or
macOS.

A model is there for `Equals`, `StartsWith`, `EndsWith`, `Contains`, `IndexOf` and `LastIndexOf` of a `string` and of a span of characters, for `string.Compare` of two whole texts, for `CompareTo` of two spans, and for `Equals` and
`Compare` of `StringComparer.OrdinalIgnoreCase`. A search gives the first or the last place where the part that begins there is equal. Of the number that `Compare` and `CompareTo` give, .NET promises the sign
only, so the model says no more, also where one of two texts is null: 0 for equal texts and for no others, and below or above 0 for the first characters that differ. Not even that is known when both of these are `U+D800` or above, for
characters with two halves stand before some others on one system and behind them on another. But the order is the same in whatever way .NET is asked, since in .NET 10 and 11 all of them end in one function.

| Theorem, in `Dotnet.Unicode` | It says |
|---|---|
| `sameIgnoringCase_of_eq` | what is equal is equal without regard to case |
| `sameIgnoringCase_comm`, `sameIgnoringCase_trans` | the question is the same both ways, and two texts that are equal to a third are equal to each other |
| `size_eq_of_sameIgnoringCase` | equal texts have one length |
| `sameIgnoringCase_ascii` | the whole answer beside a text in ASCII, character by character |
| `compareIgnoringCase_eq_zero` | `Compare` gives 0 for equal texts only |
| `same_sign` | two ways to ask give numbers with the same sign |
| `compareNull_slt`, `compareWithNull_slt` | it gives a number below 0 for null and a text, and one above 0 for a text and null |

The tactic `by_its_characters` uses these. Beside a text in the code it asks for each character whether it is the capital or the small letter, and `--propose` tries it. Refused are `Replace`, hash codes and a comparison that only the
caller names.

### Which text comes first

`string.CompareOrdinal(a, b)`, `string.Compare` and `CompareTo` of two spans with `StringComparison.Ordinal`, and `StringComparer.Ordinal.Compare` go by the numbers of the characters. The first place at which two texts differ decides, and
when one is the beginning of the other, the shorter one comes first. So it is on every computer, and `Dotnet.Ordinal.order` says it. The number that says it is not always the same: .NET 10 and 11 give different ones, and so do a `string` and a
span with the same characters. .NET promises its sign only, and the model knows no more. It does not promise either that two ways to ask give one number. So each way has a number of its own in the model, and
`Dotnet.Way` names it: `compare`, `compareOrdinal`, `comparer` or `spans`. That all of them have the same sign can be proved, and that the numbers are equal cannot.

| Theorem, in `Dotnet.Ordinal` | It says |
|---|---|
| `compare_eq_zero` | the number is 0 for equal texts, and for no others |
| `compare_slt`, `compare_sgt` | it is below 0 or above 0 as `order` says |
| `same_sign` | two ways to ask give numbers with the same sign |
| `compareNull_slt`, `compareWithNull_slt` | it is below 0 for null and a text, and above 0 for a text and null |
| `order_swap`, `order_trans` | the order is the other way round for two texts that change places, and it goes on: what comes before a second text comes before all that come behind that one |

`by_its_characters` uses all but `order_trans`. For two texts of the code it calculates which comes first, also without regard to case: `"Zebra"` stands before `"apple"`, and for `OrdinalIgnoreCase` behind it.

`StringComparer.Ordinal` and `StringComparer.OrdinalIgnoreCase` can be kept in a variable for a `StringComparer`, an `IEqualityComparer<string>` or an `IComparer<string>`, and in a `static readonly` field of a type whose static
constructor is known to its end. Refused are a variable that can have one of two comparers, a comparer that is a parameter, that a property gives or that is handed on, and every other comparer.

`new Dictionary<string, int>(StringComparer.Ordinal)` finds the same keys as a dictionary without a comparer, and has [the same model](#what-a-dictionary-has-for-a-key). Only its property `Comparer` gives another object, and that is refused. So is a dictionary with
`StringComparer.OrdinalIgnoreCase`, and every `HashSet<T>`.

### Orders

`Dotnet.sortBy le keys a` has the elements of `a` in the order of their `keys`, one for each. `le` is `BitVec.sle` for numbers with a sign, `BitVec.ule` for those without one and for `char`, `Dotnet.boolLe` for `bool` and
`Dotnet.Decimal.le` for `decimal`. `Dotnet.down le` begins with the largest. A `ThenBy` is an order inside of another one: the elements are put in the order of the last key first. These theorems say what it is to be sorted:

| Theorem | It says |
|---|---|
| `sortBy_perm`, `size_sortBy`, `mem_sortBy` | the same elements are there, each as often as before |
| `sortBy_sle_le`, `sortBy_ule_le` | in numbers that are sorted by themselves, none stands before a smaller one |
| `sortBy_sle_first`, `sortBy_sle_last` | the first one is the smallest of all, and the last one the largest |
| `sortBy_self_pairwise` | the same for every `le` that compares any two and that goes from one to the next |

So this is proved in one line for `values.OrderBy(x => x).ToArray()`:

```lean
theorem smallest_come_first (values : Array (BitVec 32)) : (QueriesInOrder.Smallest values).returns fun r =>
    r.toList.Perm values.toList ∧ ∀ i j (h : j < r.size) (g : i ≤ j), (r[i]'(Nat.lt_of_le_of_lt g h)).toInt ≤ r[j].toInt :=
  ⟨sortBy_perm .., fun i j h g => sortBy_sle_le values i j h g⟩
```

With `double` and `float` for a key, what is not a number comes first and `0.0` and `-0.0` are equal, as in .NET. Of `<` nothing else is known there, so that no number stands before a smaller one cannot be proved for them.

An order needs all elements before it gives the first one, and LINQ has shorter ways for `First`, `Last`, `Count`, `Take` and others, which ask the lambdas for other elements. So in a query with an order, a lambda that can fail or
that changes something is refused.

### Spans

A span or `Memory<T>` over all of an array is the array itself in a model, so a write through one is seen through the other. One over a part of an array, as `Slice`, `[1..3]`, `AsSpan(start, length)` or `AsMemory(start, length)` give it, is a
copy of that part when a model can be made that way. It cannot when the method changes an array with elements of that type, itself or in a method that it calls, or when a loop goes on with another part. Then the part is a place in the array: where it
begins, and how many elements it has. What is written through it is written to the array. Here `Dotnet.copy` puts the bytes of `b` behind those of `a`:

```csharp
static byte[] Joined(byte[] a, byte[] b) { byte[] both = new byte[a.Length + b.Length]; a.CopyTo(both.AsSpan()); b.CopyTo(both.AsSpan(a.Length)); return both; }
static int Sum(ReadOnlySpan<int> rest) { int sum = 0; while (rest.Length > 0) { sum += rest[0]; rest = rest[1..]; } return sum; }
```

A loop can go on with another part of the same array, as `Sum` does: each round hands on where the part begins and how long it is. Two parts of one array may have elements in common. So where a called method needs
[two places](#two-places-and-not-one), they are refused, unless one begins where the other ends, as `a.AsSpan(0, n)` and `a.AsSpan(n)`. What `Trim`, its relatives and `Path.GetFileName` make of a span is always a copy. So they are refused beside a change of such an array.

Refused is a method that gives a part of an array back, also inside of something: in a list, an object, a struct or a tuple that is its result or that it was given. A part of a `string` can be given back, also when a loop has cut it: nobody can change it.
Refused too are a loop in which a span is over one array first and over another one
later, `a.AsSpan(1..3)` and `a.AsSpan(^2)` (`a.AsSpan()[1..3]` has a model), a span or memory of objects, a parameter `ref Span<T>` or `ref Memory<T>`, a span in a field,
`Memory<T>.Pin`, a write through a `ReadOnlySpan<T>`, for which C# needs `Unsafe` or `MemoryMarshal`, and searches over elements that are floating-point numbers, `decimal`s, arrays or objects other than texts, or that have an `IEquatable<T>` of their own (or with `SearchValues<T>`, an `IEqualityComparer<T>` other than null and `EqualityComparer<T>.Default`, or any `StringComparison` other than `Ordinal` and `OrdinalIgnoreCase`). `StringComparer.Ordinal` is taken for texts.

An array, a list, a span, a `Memory<T>` and a dictionary are all an array in a model. C# sees to it that none of them stands where another one belongs. In CIL that no C# compiler wrote, an array can stand where a list belongs, and .NET
reads the one as the other. So Diesis compares the types where a method hands one of the five to another method, puts it into a variable, a field or an array, gives it back or calls something on it. The method is refused unless the types
are the same or .NET takes the one for the other without a question, as an array for an `IReadOnlyList<T>`. This is not done everywhere yet: an array in a variable for an `IEnumerator<T>`, a span that is put into an `object`, and the
code of static constructors, of the constructors of exceptions and of the equality of records are not looked at in this way. Proofs about code from a C# compiler do not need it.

A span or memory shows memory that is somewhere else: an array, but also a field of an object (`new Span<int>(ref stock.Count)`), a field of a struct in an array, or the same bytes as numbers of another type (`MemoryMarshal.AsBytes(values)`). So the
rule for two references holds for it and for everything in which it could lie. A method that writes to one of the two has a model for a caller that gives it two different places, and one [for calls with different places](#two-places-and-not-one).
A `private` field to which no code of its assembly makes a reference is asked for nothing, and neither is a method that writes to nothing.

`Span<int> few = stackalloc int[4]` is a span over a new array of zeros, for whole numbers, `char`, `bool`, `double` and `float`, when the size is a number in the code. Refused are a size that is calculated, a list of values
behind `stackalloc`, a `stackalloc` in a loop, a pointer to the memory, and a method with `SkipLocalsInit`, in which the memory begins with anything.

### Two places and not one

`static void Swap(ref int a, ref int b) { a ^= b; b ^= a; a ^= b; }` exchanges two numbers, and `Swap(ref x, ref x)` makes a zero. A model has the content of each place, and does not know whether they are one. So the model of
such a method has a second name with a condition, and no claim can speak of the method without it:

```lean
theorem swap_is_right (a b : BitVec 32) (apart : DifferentPlaces "a" "b") : Compiled.Shop.Tools.Swap.when a b apart = .value (b, a) := by
  simp only [Compiled.Shop.Tools.Swap.when, Compiled.Shop.Tools.Swap]; by_its_bits
```

Nothing can prove `DifferentPlaces`, so it stands in the statement, and in `States` of the test, where a reader sees it. It says that what the two parameters have when the call begins shares nothing: not one array, list, object or
variable, neither in the other, no two spans that overlap, also not as numbers of other types, and no span over a field or an element of the other. A reference to a number of another type counts too: `ref MemoryMarshal.Cast<int, byte>(values)[0]` is a `ref byte` into an `int[]`, so `static bool TryRead(byte[] from, out int value)`, which writes to `value`, asks for it. And so does one to another struct:
in a type with `[StructLayout(LayoutKind.Explicit)]`, which needs no `unsafe`, a `Seat` and a `Coupon` can lie over each other, also with a text in each. Two parameters that are `ref`, `in`, `out`, a span or a memory are asked for it unless one of them has nothing but objects
in it and the other has none, as `ref string` and `ref int`: .NET loads no type in which an object lies over a number. A struct that says its size or where its fields are counts as one with numbers, since it can have room that is no field. Of an array or an object it is known what is in it, so `Seat[]` and `ref Coupon` need no condition, but `Seat[]` and `ref int` do. An `object` that the method tests for a struct or a number is a
place of it, too: a struct that is called by way of an interface is called in its object, so the `this` of `((IFollows)boxed).Follow(boxed)` leads into `boxed`. A span and a memory can lead there, too: a `MemoryManager<T>` gives a memory over whatever a span can be over. With an array or a class beside it no condition is needed, and a `ref string` needs one only when the struct has a text or an object in it. Diesis does not look at what comes first: a
`TryGet(object? input, out int value)` is asked for it, too, though it may take the number out of the object before it writes. A field goes by its name, as in `"rows.Upper"`. A method that only gives a field another array, as in `rows.Upper = []`, writes into no array and needs no condition about the arrays. One that takes the old array out and hands it on, as in `int[] taken = rows.Upper; rows.Upper = []; return taken;`,
does need it: whoever gets the array can write to it, and `rows.Lower` may be the same one. `diesis --model`, `--start` and `--propose` write the condition by themselves. **A theorem with it says nothing about a call
in which the two are one**, and Diesis does not look for such calls: a method that makes one has no model. Some methods are refused as before, since no condition helps: one that changes an object which may also stand in an array that it is given.

**Arrays that an object made for itself** need no condition. A private field counts as having its own when every instruction of the assembly that names it is known to keep it so: each array or object that is put there is a new one, made by
the same method or by one that gives a new one, and goes into this one field; and what is in the field is never given back, put into another field, an array, a struct or a lambda, handed to code that may keep it, or reached by a reference
to the field. Then no other field can have the same array, and no array of a caller can be it, so a model says nothing about them. `diesis --model` finds this out by itself. If a condition about such a field is still there, look for
the place that hands the array out: a property that gives it, `Array.Resize(ref _items, n)`, `_items.AsSpan()` or a LINQ query is enough. The same field of two objects is still asked for, unless one of the two objects is itself in such a field.
Reflection and `Unsafe` can break this rule as they can break every other one of C#. An `[UnsafeAccessor]` can too, and Diesis looks for one in the whole program. An attribute can invite them: a field with one that is not for the compiler or for tools, such as `[JsonInclude]`, does not
count, and neither do the fields of a class that has such an attribute or `[Serializable]`.

### A field that may be null

```csharp
public class Cart
{
    private readonly int[] _prices;
    public Cart(int[] prices) { _prices = prices; }
    public int Count() => _prices.Length;
}
```

In code without `#nullable`, anybody can write `new Cart(null)`, and then `Count` throws. So the field is an `Option` in the model, and there is a case for null:

```lean
def Compiled.Shop.Cart.Count (self : Compiled.Shop.Cart) : Dotnet.Outcome (BitVec 32) :=
  if self._prices.isNone then .throws .nullReference
  else .value (BitVec.ofNat 32 (self._prices.getD #[]).size)
```

Up to version 2.3.0 the field was an array in the model, and the theorem was `Cart.Count cart = .value (BitVec.ofNat 32 cart._prices.size)`. Now it says for which carts that is so. It can name what is in the field, or speak about a cart that somebody has made of an array:

```lean
theorem count_when_there (cart : Cart) (prices : Array (BitVec 32)) (there : cart._prices = some prices) :
    Cart.Count cart = .value (BitVec.ofNat 32 prices.size) := by
  simp [Cart.Count, there]

theorem count_of_new (prices : Array (BitVec 32)) :
    (Cart.new prices).returns fun cart => Cart.Count cart = .value (BitVec.ofNat 32 prices.size) := by
  simp [Cart.new, Cart.Count]
```

Or the code says it: with `_prices = prices ?? throw new ArgumentNullException(nameof(prices));` no cart without prices is ever finished, the field is an array in the model, and the first theorem needs no condition. With `#nullable` switched on, C# says it.

### An object behind an interface

`static long Fee(IRules rules, long amount) => rules.IsSale ? 0 : Math.Min(amount, rules.Limit);` can do anything, because the class behind `IRules` can. What its model has for `rules` is a structure with
what the properties give, and that is right as long as a property gives the same whenever it is asked, from the beginning of the call on. So the model has a second name with a condition, as above:

```lean
theorem fee_has_a_limit (rules : Compiled.Shop.IRules) (amount : BitVec 64) (steady : SteadyProperties "Shop.IRules") (positive : 0 ≤ rules.Limit.toInt) :
    (Compiled.Shop.Fees.Fee.when rules amount steady).returns fun r => r.toInt ≤ rules.Limit.toInt := by
  simp only [Compiled.Shop.Fees.Fee.when, Compiled.Shop.Fees.Fee, Compiled.System.Math.Min_long_long]
  split
  · exact positive
  · simp only [Outcome.returns]; split <;> numbers
```

Nothing can prove `SteadyProperties`. It says of every object that the method is given behind this interface, and of those that its properties give: **each property gives the same whenever it is asked, from the beginning of the call on, throws nothing and
changes nothing.** A class with fields that are `readonly` is like that. One that reads a clock, counts its calls or can be changed by the same method is not, and a theorem says nothing about it.

The structure has the properties with a getter, also those of the interfaces that the interface asks for, and those with a body. The class can fill them in its own way, so they can give anything: a theorem holds for every class.
Left out are a property that gives an array or an object that can change, and one that leads back to its own interface. Refused by name are the methods, setters and indexers of an interface, `is`, casts and `==`
on such an object, an object of a known class that is handed on as one behind an interface, and the interfaces of .NET other than those above. A class with such an object in a field has a model that is silent about the field.

### An object of a derived class

`static long Open(Invoice invoice) => invoice.Net + invoice.Tax();` calls a `virtual` method, and that is the one of the class that the object has. The code says only that it is derived from `Invoice`. So the model speaks about
objects of `Invoice` itself, and has a second name with a condition, as above:

```lean
theorem open_is_a_sixth_more (invoice : Compiled.Shop.Invoice) (exact : ExactClass "Shop.Invoice") :
    Compiled.Shop.Invoices.Open.when invoice exact = .value (invoice.Net + invoice.Net.sdiv 5#64) := by
  simp [Compiled.Shop.Invoices.Open.when, Compiled.Shop.Invoices.Open, Compiled.Shop.Invoice.Tax]
```

Nothing can prove `ExactClass`. It says of every object of this class that the method is given, `this` and the objects in fields, arrays and lists included: **it is of exactly this class, and not of one derived from it.** A theorem
says nothing about the others. Where the code itself says which method runs, there is no condition:

- an object that the method has made, as in `Invoice invoice = new ForeignInvoice(); invoice.Tax()`, also when a method that it calls gets it;
- an object of a `sealed` class, or of one that only your assembly can see and that no other is derived from, and a method that is `sealed`;
- `base.Tax()`.

A method that a class inherits, and that calls what the class has overridden, gets a model for that class: `Total_on_Shop_ForeignInvoice`. Which method runs is found as .NET finds it, with `new` methods that hide another, overrides in
between, generic classes and methods, where an `F(T)` never takes the place of an `F(int)`, and overrides that give a more exact type back. `==` and `with` of a record that is not `sealed` have a model with this condition, too.

Refused as before are a virtual call on an object of an `abstract` class, on one that another method gives back or a static field has when it may be of a derived class, and on an object that was given another name, as when a `ForeignInvoice` is
handed to a method that asks for an `Invoice` and has this condition. **Marking a class `sealed` is the shortest way to a theorem without a condition.**

### What a dictionary has for a key

`static int PriceOf(Dictionary<int, int> prices, int article) => prices.TryGetValue(article, out int price) ? price : 0;` looks for a key, and which keys are the same is up to the dictionary: `new Dictionary<int, int>(comparer)` can have
a comparer of its own. Its type does not tell. So the model compares keys as .NET does by itself, and has a second name with a condition, as above:

```lean
theorem a_written_price_is_found (prices : Array (BitVec 32 × BitVec 32)) (article price : BitVec 32) (keys : UsualKeys) :
    Compiled.Shop.Prices.PriceOf.when (prices.push (article, price)) article keys = .value price := by
  simp [Compiled.Shop.Prices.PriceOf.when, Compiled.Shop.Prices.PriceOf]
```

`Dotnet.lookup prices article` is `some` with the value that was written last for this key, or `none`. `simp` knows `lookup_push` and `lookup_empty`, which say what it is after one more pair and for an empty dictionary.

Nothing can prove `UsualKeys`. It says of every dictionary in which the method, or one that it calls, looks for a key or writes one: **it was made without a comparer of its own, or with one that says the same, never fails and changes
nothing.** A theorem says nothing about the others. `prices[article] = 5` alone has the condition too, because .NET asks the comparer to write a pair, and that can throw. There is no condition when the method made the dictionary itself and
has it in a variable, or got a new one from a method that it calls. A dictionary that is made with another comparer than null and `StringComparer.Ordinal` has no model.

`d[key]` throws `KeyNotFoundException` for a key that is not there, and `Add` throws `ArgumentException` for one that is. Keys can be whole numbers from `sbyte` to `ulong`, `char`, `bool` and enums, and texts that are written in the code, as in `d["a"]`.
Refused by name are texts that come from somewhere else, since one can be null; looking for a value that is, or has in it, an array or an object; everything but `d[key] = value` behind `IDictionary<K, V>`, where any class can stand; and
a dictionary in a static field.

### Numbers with a rounding of their own

Of a `double`, a `float` or a `decimal` a model says **which calculations are made, and in which order**. The same goes for `Math.Sin`, `MathF.Log2` and other functions of `double` and `float`, and for `Array.Sort`, `List.Sort` and `Sort` of a span with
them. (Of `Order` and `OrderBy` in LINQ [more is known](#orders).) What a calculation with a `double` or `float` gives is an unknown function: the same operands give the same result, and nothing else is known, not even that `a + b` is `b + a`. So you can prove:

- A total that is kept up to date is the one that is calculated afresh, since both add the same numbers in the same order.
- A new way to write a loop makes the same calculations as the old one, for every input.
- Which branch is taken follows from the comparisons that the code makes, a value that is not a number included.

The size counts, too. To add two `float`s is another function than to add them as `double`s and to round the sum, and `(float)x` of a `ulong` is another one than `(float)(double)x`, which rounds twice.

Refused are the conversions to other numbers than `int` and `long`, such as `(byte)x` and `(uint)x`, `checked((int)x)`, `Math.Round` of a `double` or `float` with a `MidpointRounding`, and `==` of records with a `double` or `float`
in them.

**It does not show that a result is right, or near to anything.** That needs a statement about the rounding of `double`, and there is none here. A sum in another order is another sum, for a model as for
the machine. That a mean lies between the smallest and the largest value stays a test.

**With `decimal` the result is known**, digit by digit, for `+`, `-`, `*`, comparisons, `Math.Abs`, `Floor`, `Ceiling`, `Truncate`, the conversions from and to whole numbers, and `Math.Round` and `decimal.Round` with every
`MidpointRounding`. `Dotnet.lean` says what each gives: how many digits stay behind the point, the sign of a zero, and when it throws. `/` and `%` are unknown functions like those of `double`. So these can be
proved, and `diesis --propose` does it by itself:

- An amount that is rounded twice is the one that is rounded once: `Math.Round(Math.Round(a, 2), 2) == Math.Round(a, 2)`.
- A rounded amount is at most half a cent away: `Math.Abs(Math.Round(a, 2) - a) <= 0.005m`. That holds for `ToEven` and `AwayFromZero`. With `ToZero` it is less than a cent.

For a false claim it finds an example, such as an invoice whose rounded lines do not add up to the rounded total. The rules are in `DotnetDecimal.lean`: `by_rounding` uses them, and `Decimal.cut` is what rounding does.

A constant is written `Dotnet.Decimal.of 125 2` for `1.25m`: the digits, and how many of them stand behind the point. For a `double` it is `Dotnet.Double.mk` with the 64 bits, for a `float`
`Dotnet.Single.mk` with 32, and the number beside it in a comment. In the text of a statement in a C# test they stand as in C#: `1.25m`, `1.25d` and `1.25f`.

**With `BigInteger` the result is known** for `+`, `-`, `*`, `/`, `%`, `++`, `--`, comparisons, `Abs`, `Negate`, `Max`, `Min`, `Compare`, `Sign`, `IsZero`, `IsOne`, `IsEven`, `GetBitLength`, `GetByteCount`, `DivRem`, `GreatestCommonDivisor`, `TrailingZeroCount`, and the conversions from and to whole
numbers of 8 to 128 bits. A quotient is rounded towards zero, and a conversion without room throws, as .NET does it. **A number has a largest size**: a sum or product that needs more than 2147483584 bits ends
with an `OverflowException`, so a claim that a method returns needs a limit for what it is given, such as `a.value.natAbs < 2 ^ 256`. `BigInteger.checked_returns` with `fits_of_lt` uses it. The limit is the same in
.NET 10 and 11 for these operations. **For `<<`, `>>`, `&`, `|`, `^`, `Pow` and `ModPow` the result is known away from the largest size**, and near it a model says nothing (`BigInteger.beyond`): there `<<` throws in
.NET 10 and gives a larger number in .NET 11, `&` can throw though its result has room, and `Pow` needs memory for more than its result. `and_returns`, `or_returns`, `xor_returns`, `shiftUp_returns`, `pow_returns` and
`modPow_returns` say how far that is, and numbers of some thousand bits are never near it. **Bytes** are known too: `new BigInteger(bytes, isUnsigned, isBigEndian)` with an array or a span, `ToByteArray` and `TryWriteBytes`,
where the code itself says whether the bytes that are written have a sign. `ofBytes_signed` and `ofBytes_unsigned` say which number bytes stand for, `size_bytesOf` and `getD_bytesOf` how many are written and which, and
`ofBytes_toBytes` that a number is the same after it was written and read. Of more than 268435448 bytes nothing is known. Because .NET 10 and 11 can build a `BigInteger` of more than 2147483584 bits from a long byte array, and .NET 11 can also build one with `<<` or `>>`, a method (or one that calls it) whose bytes or upward shift are not known from the code to stay within 2147483584 bits gets a second name ending in `.when` that asks for `Dotnet.BigIntegersFit` (nothing can prove it, so it stands in every theorem about the method, as with `DifferentPlaces` and `SteadyProperties`). The condition goes away when the size is known: constants, downward shifts, shifts of a small number by a small count, short arrays or slices, `ToByteArray` read back with the same sign and byte order, or a guard such as `bytes.Length <= 268435448`. A constant shift or fixed-length byte array past 2147483584 bits (and a method without parameters that would need `BigIntegersFit`) is refused by name. A `try` that catches what such a calculation can throw is refused.
**Constants** such as `static readonly BigInteger Prime = BigInteger.Parse("0ffffffff00000001", NumberStyles.HexNumber)` or `BigInteger.Pow(2, 256) - 1` stand in the model as the number. Of `Parse`, only hexadecimal digits that
stand in the code themselves have a model: how decimal digits are read depends on the culture.

## What you trust

A green test means: *for all arguments, the statement holds of this compiled method, if the following five things are right.*

**1. The translator.** It is the part of Diesis with no proof of its own. If it misreads an instruction, the theorem is about
something else than the code. Five tests stand against this:

- Every sample method runs in .NET, and the kernel evaluates its model on the same inputs, edge values first. Both have to end in the same way,
  exceptions included. The kernel cannot calculate with `double` and `float`, nor divide a `decimal`. There .NET follows the steps of the model.
- Every simplification that the translator makes is a theorem that the kernel has checked.
- Damaged code has to be refused, and never ends in another error.
- Faults that we planted in the translator, one at a time, are found by these tests wherever a sample uses the place.
- A program runs the methods of any library beside their models, without a test written for them:
  `dotnet run --project proving/Diesis.Proving.Agreement -c Release -- check My.dll report.tsv 0 1`. It makes the inputs itself, also one object in two places, and compares the result, the exception and
  everything that the method can write to. For each method that it cannot run it says why. The methods really run, so use it only on code that you would run yourself.
  After an exception it compares only the type: a model says nothing about [what was changed before](#what-a-model-leaves-out). A report goes on where it ended, and only for the same build of everything.

These are tests. They do not show that there is no mistake.

A few methods of .NET are not read from their code. Their meaning is written into the translator, and the same tests compare it with the runtime: those of `List<T>`
and of the interfaces to read from one, those of spans, `Memory<T>`, `ReadOnlyMemory<T>` and the search and comparison methods, `Reverse` and `Sort` of `MemoryExtensions`, `Fill`, `Clear`, `Copy`, `Reverse`, `IndexOf`, `LastIndexOf` and `Sort` of `Array`, the comparer that records use, the operators, conversions and rounding of `Int128`, `UInt128`, `decimal` and `BigInteger`, `BinaryPrimitives` for whole numbers, the methods of `string`, `Ascii` and `Path` in the table above (but not `Ascii.Trim`, `TrimStart` and `TrimEnd`, nor `Ascii.IsValid` of one byte or character, whose code is read), which characters are white space, the methods of `Math` and `MathF` for `double`, `float` and `decimal`, the methods of LINQ in the table above, `PopCount`, `LeadingZeroCount`, `TrailingZeroCount`, `Log2` and `RoundUpToPowerOf2` of `BitOperations`, `BitConverter.Int64BitsToDouble`, `UInt64BitsToDouble`, `Int32BitsToSingle` and `UInt32BitsToSingle`, `Math.BigMul`
for numbers of 64 bits, `Bmi2.X64.MultiplyNoFlags`, and whole-number calls of `DateTime.AddDays` through `AddMicroseconds` and `TimeSpan.FromDays(double)` through `FromMicroseconds(double)`. For these you trust us and not the IL.

**2. The runtime.** The model says what ECMA-335 says about the instructions. That the just-in-time compiler and the processor do this
is an assumption, and it is not always true. The [list of known faults](https://github.com/dotnet/runtime/issues/134482) of the compiler in .NET is long. Most of them need rare forms of code, and most are only repaired in .NET 12.
These are in both .NET 10.0.16 and 11.0.1, except where one version is named:

- `b + checked(i * 2) * 4` gives a wrong number where it has to end with an `OverflowException`, from the first call on ([133782](https://github.com/dotnet/runtime/issues/133782)).
- In a loop, an exception from a later line can come before that of an earlier one, and before a local variable is stored. So the wrong exception can come,
  and with a `catch` in the method or its caller also a wrong result ([133585](https://github.com/dotnet/runtime/issues/133585), [134937](https://github.com/dotnet/runtime/issues/134937), [134379](https://github.com/dotnet/runtime/issues/134379)).
- `Math.Min` and `Math.Max` with a "not a number" that the compiler knows leave out the other argument, with all that it does ([133718](https://github.com/dotnet/runtime/issues/133718)). A method
  has no model when the other argument can throw or write, and .NET may know the "not a number" while it compiles: from a constant, by a calculation or a call. It does not know what a variable has
  that is written in several places, as in `best = Math.Max(best, a[i])`.
- A comparison with a short constant text, such as `string.Equals(name, "ab")`, runs before what stands to its left in the same expression ([133966](https://github.com/dotnet/runtime/issues/133966)). A method has no
  model when that can throw or write, and the text is not a variable that nothing else can change, or may be null where null is an exception. `==` is not affected.
- A rotation written with `^` is wrong for a count of zero ([133864](https://github.com/dotnet/runtime/issues/133864)).
- A comparison with a rotation of two constants can go the wrong way when its result is negative ([135814](https://github.com/dotnet/runtime/issues/135814)).
- `(uint)i < (uint)n` can make the compiler believe that `i` is not negative ([134453](https://github.com/dotnet/runtime/issues/134453)).
- A loop reads past the end of its array without an exception, in 11.0.1 ([133762](https://github.com/dotnet/runtime/issues/133762)).
- `TrailingZeroCount(x) == 0` can give the wrong answer on an x64 processor without BMI1 or LZCNT ([133783](https://github.com/dotnet/runtime/issues/133783)).
  On such a processor, `LeadingZeroCount` and `TrailingZeroCount` of a variable also run before what stands to their left. A method has no model when that changes the variable through a reference.

No proof about the compiled code finds such a fault. So keep .NET up to date, and keep a cheap test that runs the Release build. Most of these faults appear only after a method has run many times. When the environment variable
`DOTNET_TieredCompilation` is `0`, .NET compiles each method with all its optimizations before the first call, so run that test this way too.

Also assumed:

- `int.Log2`, `long.Log2` and `nint.Log2` do not do what their IL says, and with a negative constant .NET mostly does not run the method that has the call, also when nothing comes to it. A method with such a call has no model.
- `Math.Max`, `Math.Min`, `Math.Abs` and their like on integers, and rotations such as `BitOperations.RotateLeft`, do what their IL says, although the runtime may replace them. Every other
  method that it replaces is refused.
- `new DateTime(year, month, day)` runs in two ways: .NET leaves out the question for a leap year when the compiler knows that the month is January. The model asks always, and both ways give the same, which the tests
  compare. Every other method in which .NET asks what the compiler knows is refused, and so is this one as soon as a version of .NET has other instructions for it.
  With a time of day, as in `new DateTime(2026, 12, 27, 9, 30, 0)`, it has a model on Linux and macOS only, and so has `new DateTimeOffset`. On Windows .NET first asks the system whether it counts leap
  seconds, and that is refused. `new DateTime(new DateOnly(2026, 12, 27), new TimeOnly(9, 30))` has the same model everywhere.
- A few more methods have no model on Windows, because .NET asks the system there or has other code: `DateTime.FromFileTimeUtc`, `Stopwatch.Frequency`, `Stopwatch.GetElapsedTime` with two times, `Path.GetPathRoot`, `Path.GetFileName` and its relatives,
  and some calendars. What is not the same on each system, such as `Environment.NewLine` and `Path.DirectorySeparatorChar`, has a model of its own on each. A proof with one of these that was made on Linux does not
  count on Windows: the old test runs there, and on a build server the test fails.
- A calculation with `double` or `float` gives the same for the same operands, wherever in the program it is made, and each step with `float` is rounded to a `float`. .NET on x64 and Arm64 does so. "Not a number" counts as
  one operand here, whichever bits it has. Only `Math.Pow` and `MathF.Pow` look at them: `Math.Pow(1, x)` is 1 for most, and not for those that are called signalling. A program gets such a number from
  `BitConverter.Int64BitsToDouble` and its relatives, and a model says no more of it than that it is no number. A method that makes a number of bits that may be one of these and calls one of the two is refused.
- The table of .NET for the kinds of characters does not change while the program runs. It does from one version of .NET to the next, so a model says nothing about what is in it above the first 128 or 256 characters, whichever the method keeps in its own small table.
- The processor always gives the same answer to `Bmi2.X64.IsSupported`. A model does not say which: it is `Dotnet.Processor.bmi2X64`, and nothing is known about that. So a theorem
  holds on a processor that has these instructions and on one that has not. Begin its proof with `cases Dotnet.Processor.bmi2X64`. Every other question of this kind is refused.
- A `bool` that comes from outside is 0 or 1. Code with pointers, `Unsafe`, `MemoryMarshal` or `Buffer` can make others, and so can a type with `LayoutKind.Explicit` that has a `bool` and a `byte` in one place.
- A stack overflow, an end of the memory, or a thread that is stopped can end any call. No model has them.
- An update of .NET may bring other code for a method that yours calls. The test notices, since it reads the code that is loaded.
  It does not notice what is compiled into the runtime itself.

**3. What a caller does.** A model speaks about calls like these, and about no others:

- An array, a list or an object that is handed in is not null, except for a parameter that C# writes with a `?` or with `[AllowNull]`: `int[]? values`. A model has both cases for that one, and a theorem has to deal with null. In code without `#nullable` the
  compiled method does not say which parameters may be null. Then a model has the case for null when the code asks about the parameter, as in `a == null`, `a?.Length`, `ArgumentNullException.ThrowIfNull(a)` or `EqualityComparer<T>.Default.Equals(a, null)`.
  The question is found in the method itself, in a lambda or local function in it that has the parameter or is called with it, and in a method of the same assembly to which it hands the parameter, or to which that one hands it. It is not found anywhere else:
  not when the parameter goes through a field of an object or struct before somebody asks, `new Order(items).HasItems()` or `new Order { Items = items }.Items == null`, not behind a call that may be of another method, and not in another library.
  A model without that case speaks about calls without null only. `static int Length(int[] a) => a.Length;` throws a `NullReferenceException` for null, and its model does not say so.
  It is the same for a function (`Func<int, int>?`), for `ref`, `in` and `out`, and for a parameter without a `?` that a caller gives `null!`.
  A call inside of the code that hands over null there, or something that may be null, is about another model of the same method, which has a case for null: `Shop.LengthOf_null_at_values`. It is refused where the method keeps the null in a field of which C# says that it has none, or calls itself with it.
- No element of an array that is an array or an object is null, and no field is, except a field that C# writes with a `?`, one for which `[AllowNull]` or `[MaybeNull]` stands at the field, its property or an accessor,
  and the field of a property whose getter does more with the word `field` than give it, `Rates => field ??= Load()`, or whose setter does not put something new there on each way, `set { if (value.Length > 0) field = value; }` or `set => field = value ?? field`.
  A model has both cases for such a field. In code that has `#nullable` switched on, a field without the `?` counts as never null, and a test of it has the answer that it is there. That is what C# says, but a
  caller can break it with `null!`, and so can code in which `#nullable` is switched off. One case leaves no trace in the compiled file: `[AllowNull]` at a property without a setter, which a constructor may give null. And C# does not warn when a constructor
  calls a method or property that reads a field before the constructor has filled it: `Item = Get(); _other = new();` with `Item Get() => _other`. No model speaks about an object that has null in such a field.
- A field in code without `#nullable` may be null unless the code of its assembly gives a reason that it never is. There is a reason when no other assembly can write to the field, and every method that does writes something that is there: a new
  object, a text of the code, `this`, what a question or a use has shown to be there, as in `items ?? throw new ArgumentNullException()`, another such field, an argument when only code of the assembly calls the method and hands over something
  that is there, or the result of a method that gives only such values. The constructor itself has to fill the field on every way, `_items = new int[3]`, or leave that to another one with `: this(...)`. And it has to do that before other code can see the object:
  before it puts `this` somewhere, hands it to a method, or calls a method of its own, which the `set` of a property is, too. When the class or one below it has a finalizer, it has to do it before anything can throw. A `static` field has a reason when the static constructor
  fills it before it calls anything or uses another class. Everything else is no reason: an element of an array, `as`, `default(T)`, what a delegate, an interface, a `virtual` method or another library gives, and what `Current` of a method with `yield` has before the first element.
  A field whose place the code hands on, `Fill(out _items)` or `ref _items`, may be null, and so may one about which the code asks, `_items == null`, whatever the reasons are. In a class with a finalizer from which another assembly can derive, no field of an object has a reason.
  A model has both cases for a field that may be null, and [a theorem can say that it is there](#a-field-that-may-be-null).
  Another assembly can write to what is `public` or `protected`, and with `InternalsVisibleTo` to what is `internal`. `protected` counts in a `sealed` class, too. Nobody writes null to a field with a reason by reflection, by `unsafe` code or from another assembly with `[UnsafeAccessor]`.
  And when another assembly derives a class from one here and gives it a finalizer, that one leaves an object alone whose constructor has failed.
  All of this holds for private fields of an assembly, too, that has the marks of `#nullable` only for what others can see, as those of .NET do. What a property of an interface in such code gives may always be null.
- Of some objects C# does not say whether they can be missing: a field whose type is a type parameter (`Pair<Item?>` and `Pair<Item>` are the same type in a compiled file),
  an element of an array or a list. A question whether such an object is there is refused, also when a property, a method, a local function, a `ref`, `in` or `out` or another object hands it on before somebody asks: `x is null`, `x?.Name`, `x ?? y`, `ArgumentNullException.ThrowIfNull(x)`.
  It is refused as well to put one where null has a case of its own: into a field or parameter with a `?`, or beside a `return null`. Without such a question, a model speaks about calls in which the object is there.
- Before version 2.1.0 a model left null out for each parameter and field. A proof from that time about one with a `?` is not accepted any more: the message names the parameter, and shows the call that says the same as before,
  `Shop.Total (some prices)`. `diesis --model` says it too when it writes the models of a folder again.
- A text can be null, wherever it stands. A model has that case, and a theorem about every text has to deal with it.
- What is handed in as an interface such as `IReadOnlyList<T>` is an array or a `List<T>`, an `IDictionary<K, V>` is a `Dictionary<K, V>`, and a `Memory<T>` or `ReadOnlyMemory<T>` gives the same span each time it is asked for it, and never fails. That is so for one over an array or a `string`. A `MemoryManager<T>` of your own can be over anything else, and a model
  [allows for that](#two-places-and-not-one), but not for one whose `GetSpan` throws or gives another span later. A class of your own behind one of these interfaces can do anything.
- An array has less than 2^31 elements, as all arrays of .NET have. A theorem about an array often needs that as an assumption: `a.size < 2147483648`.
- Every `BigInteger` parameter (and any `BigInteger` in a field, array, list or span handed in) has at most 2147483584 bits. This is a limit of what a proof says about parameters: in .NET 10 and 11 a caller can construct a larger one from more than 268435448 bytes, and in .NET 11.0.0 by shifting, and a theorem speaks about no such call.
- Texts of exception messages are made with cultures as .NET ships them. A class of one's own derived from `CultureInfo` is not looked at, and neither is a culture that the program has changed. One with a minus sign of a
  gigabyte has no room for a number below zero, and .NET ends with an `OutOfMemoryException`.
- No other thread changes them during the call.
- Nobody writes to a `readonly` field whose constructor has ended, or into an array in a `static readonly` one, by reflection, by `unsafe` code or through the class `Unsafe`. Diesis looks for every ordinary write, also through a `ref`, an `in`, a `ReadOnlySpan`, an expression tree or `[UnsafeAccessor]`, and does not rely on the field if there is one.
  It looks in the assembly with the field and, where others can name the field, in all that belong to the program: the one that you give to `diesis` or that has the method of your claim, and those beside it that these refer to.
  An assembly that uses yours and that Diesis does not hear of, such as a program of one of your customers, is not asked.
- Nobody takes an array, an object, a reference or a span for one of another type, as `Unsafe.As` and `unsafe` code can. A type with `LayoutKind.Explicit` can do it too, without `unsafe`, when two fields of different classes are in one place, or in a `ref struct` two `ref` fields or
  two spans of different types: .NET loads such a type. Two structs in one place are another matter, and a model [has a condition for that](#two-places-and-not-one).
- Nobody works out where a `readonly` field lies from its distance to another place, which `Unsafe.ByteOffset` gives, and writes there.
- Nobody calls an `init` setter of an object that is finished, or a constructor by reflection. C# does not allow the first, and reflection and other languages do. Diesis looks for constructors that are called in such a way,
  also through `[UnsafeAccessor]` or with the token of a static constructor, and not for setters.
- Nobody writes into a `string`. .NET forbids it, and a program can do it all the same, with a reference that `MemoryMarshal` gives or with `unsafe` code.
- Nobody makes a `ref` to a private field of your program by reflection. Diesis looks for every ordinary `ref` to it in the assembly, and in the whole program for an `[UnsafeAccessor]` with the name of the field. When a library of the program has the attribute `IgnoresAccessChecksTo`, no field counts as private.

**4. The checker.** It is the kernel of Diesis with its known limits, as for every other proof: see [the design](https://github.com/michaelreaton/Diesis/blob/main/docs/design.md). The proof may rest on
Lean's three axioms `propext`, `Quot.sound` and `Classical.choice`, and on nothing else. A proof with `sorry` or another axiom is not
accepted. This also excludes `native_decide` and `bv_decide`. `bit_by_bit` in `DotnetBits.lean` does what `bv_decide` does, without an axiom.

**5. The statement.** A true theorem can say less than its reader believes. For this reason the text of the statement stands in the test,
with all definitions that it uses, apart from Lean's own and those of the library. Two limits of this text:

- It leaves out types and conversions where a reader sees them from the rest. The fingerprint covers everything, and is what decides.
- It shows Lean's own definitions by name only. A file that comes from somebody else could define `max` in its own way, and the text
  would not show it. Its fingerprint would be different from the one of the real statement. So write the proof file yourself, or have it made from
  Lean sources that you have read.

## Proofs that come back again and again

`diesis --model` writes `DotnetPatterns.lean` beside the models. Each theorem there does one common proof, and leaves what is special about your code: what one step does.

| Your test says | Theorem |
|---|---|
| a loop over an array or a list gives what a simple definition gives | `loop_over_array`, `loop_over_first` |
| the same when a step can throw, as a sum of `decimal` | `loop_over_array_that_may_throw` |
| a loop counts the elements for which something holds | `fold_counts`, after `loop_over_array` |
| the order of the input does not matter | `fold_any_order` |
| a rule holds after every call, whatever the calls are | `rule_after_calls` |
| what is kept up to date is what one would calculate afresh | `kept_equals_afresh` |
| the fast way gives the same as the simple one, step after step | `same_outputs` |
| something about a method that calls itself | `recursion_returns`: some number gets smaller with every call, and the claim holds of a call when it holds of those in it. `recursion_as_loop` when the call is the last thing that the method does |
| something about a loop with an index that is not the first element, or with several variables | `loop_returns` and `loop_ifReturns`, with what holds before every round |

`afterCalls call s xs` is an object after a sequence of calls, and `outputs call s xs` is what these calls return. In a statement, write `r.1` and `r.2` for the result
and the object after a call: a `fun (r, s) => …` gives the statement a helper that nobody can read.

## What it costs

Measured with the two [examples](../example/README.md), whole runs of `dotnet test` in alternating turns, on 32 processors of a machine with other work on it (load 26 to 67):

| | Shop: 15 old tests | Shop: 15 proofs | Calendar: 1 proof |
|---|---:|---:|---:|
| your machine, from the second run on | 12 to 14 s | 6 to 7 s | 6 s |
| your machine, the first run with a new proof file | the same | 26 s | 28 s |
| a build server, every run | the same | 23 to 28 s | 22 to 28 s |

- **The first proof of a run** takes 3 s: .NET starts the kernel, and it checks the whole file, 28 MB of text for Shop. With the second kernel it is 20 to 24 s.
- **Each further proof** from the same file takes 0.07 s, mostly to read the compiled method and to compare it.
- **It takes the same time for any number of inputs.** The old tests of Shop try up to five million each. With ten times as many they take ten times as long.

So the old tests of this small example are *faster* than its proofs on a build server, unless it [keeps the answer of the second kernel](#a-build-server-that-remembers). A proof is there for the answer about every input. It also saves time where it stands for tests that take longer than the
proofs do together, such as a heavy calculation that was repeated for many inputs.

**Which .NET.** The packages have a build for .NET 10 and one for .NET 11. Our tests run on both, with each of the four versions of Lean, and each release runs the Shop example on both. Before 2.0.0 we also
did what [your first proof](first-proof.md) says on both, word for word. The calendar is about the code of .NET 11.0.0 and is tested there only. The command `diesis` runs on .NET 11. It takes the code of .NET's own methods from the version that your test project is for, which has to be installed.

## What a model leaves out

- **Messages.** The message of an exception is not in the model, only its type. A parameter that is a text and is not read, such as the name of an argument, is not there either.
  .NET looks up its own error texts in resource files. A model leaves this search out, for every assembly of .NET: without the files the same exception comes with another message. A method that gives back such a
  text has no model.
  A text that is made of values, as in `throw new ArgumentException($"no row {row}")`, is left out in the same way. Numbers are written by the rules of the thread's culture, and in every culture, as .NET makes them, each of
  them can be written and has less than 1,024 characters. A test tries the longest ones in all of them.
  Some more ways to build a text have a model where every normal way ends in a `throw`: `string.Format` with a constant format and built-in values, `FormattableString.Invariant`, a `TimeSpan`, a `DateTime` in the
  invariant culture, and the strongly typed getters of `.resx` files that are embedded in the assembly itself. In other places, and wherever a message is read, they stay refused.
- **The end of the stack.** A method that calls itself has as many calls inside each other in its model as it needs. .NET ends the whole program when the stack of the thread is full, often after some ten thousand calls
  (one megabyte is a common size), and no `catch` stops that. So a proof about `SumTo(int n)` can hold for every `n`, and `SumTo(1_000_000)` still ends the program. If callers can give large numbers, write a loop,
  or put a limit for the number into the method and prove what it does with that.
- **Time and memory.** That a method ends says nothing about how long it takes. An end of the memory is not in the model either. .NET also has a limit for the length of each array, list and `string`: no `string` has more than 1,073,741,791
  characters. What is longer ends with an `OutOfMemoryException`, however much memory there is, and a method that catches it goes on. So where the end of the memory is caught, also by `catch (Exception)` or by a `catch` without a type,
  nothing has a model that could reach such a limit: an array or text whose length the code does not say, `ToArray` of a span or a memory that the method was given, `+` and `string.Concat`, `Insert`, `Replace` with texts, `new string` of an array or a span, `Path.Combine` and `Path.Join`, a list or
  dictionary that gets longer or is told its size, the text of an enum whose names have more than a million characters together, and a message with a text in it whose length is not known. It makes no difference whether the method does this itself or calls another one that does. What the code itself keeps short has a model there, and so has what is no longer than
  something that is there, such as `Substring`, `Trim` and the name of a file out of a path. A `catch` for another exception, such as `FormatException`, changes nothing.
- **Damaged code.** .NET reads a whole method before it runs, and refuses it when an instruction is given something that it cannot take. No compiler writes such code. Where Diesis comes across it, there is no model, but in
  a block for an exception that never comes it looks only at how many values an instruction takes and whether each variable is there, and not at their types.
- **Other threads.** What has a model today reads no shared state that can change. A finalizer runs on a thread of its own as soon as nobody needs its object any more, and it can change what the method still works with, such as an array out of the object.
  So a method that makes an object with a finalizer is refused. One that is given such an object has a model, and the model takes for granted that somebody else keeps the object until the method ends. That goes for `this`, for an argument, for what is in
  its fields, in an array or in a list, and for an object of which only the derived class has a finalizer.
- **Static constructors.** One is followed to its end, as the runtime would run it: with loops, tables that it fills, objects of the program and calls of its own methods, up to 1,000,000 steps. What a
  `static readonly` field has then is its value, for each choice of type arguments its own. For the .NET side Diesis has written down what cannot fail for what it is given: an empty collection or one with
  texts, an object to lock, a delegate, calculations with `BigInteger` and `decimal`. Every other call into .NET is followed like the program's own. The field has no value, and the method is refused,
  - when the constructor fails or might fail, since .NET ends every use of the type with a `TypeInitializationException` then, also the second one,
  - when it asks for the time, a thread or a hash code, writes to a field or object of another type, makes an object with a finalizer, or reads something that can change,
  - when its type and another one need each other: what they find depends on which of them the program uses first,
  - when an array that it has made is known by a second name, so that somebody else could write to it,
  - when a method that it calls reads the field, or what is in it, and that changes afterwards: for this call the model of the method would be wrong,
  - and when the number has more than 8,192 bits.
- **Module initializers.** Code that a `[ModuleInitializer]` runs when the assembly is loaded is not looked at. When it throws, .NET ends every use of the assembly.
- **Types that .NET cannot load.** Where a method names one, .NET can end it with an exception, also in code that never runs. Diesis refuses such a method. The C# compiler says nothing of some of these types: one with an object over a number,
  a generic one with offsets, one with too many bytes, one that needs itself without an end, such as `class Row<T> : List<Row<Row<T>>>`, and one with `~Name()` below a class that has a `public virtual void Finalize()`. Of others only another tool than the
  C# compiler, or a new version of a package, makes one: a class derived from a `sealed` one, or a static constructor with parameters. Of these Diesis knows many and not all: somebody who changes the bytes
  of an assembly can make one that .NET does not load and Diesis takes for a good one. The same holds for a type that names such a one in a field, in a method, after `where` or around it, although .NET may load that.
  Diesis also refuses types that .NET loads, among them those with more than 64 MB, some that have offsets and a struct with an object in it, and generic ones that hold a struct for a larger one of themselves, such as
  `class Row<T> { (T, Row<T[]>) next; }`. And it refuses a method that reads a static field of a generic type whose constructors read one of a larger one of itself, and so on.
  But it takes for granted that the files were compiled as they lie there together. When a package is replaced by another version without a new build, a class can lack a method that its interface asks for or have
  one in the place of a method that is `sealed` now, a struct can have become a class, and a type may no longer be allowed as a type argument.
- **Two types with one name.** Two libraries of a program can have an `internal enum Level` each. Diesis tells them apart by where they are defined. In one Lean file there is room for one of them only, so prove
  claims about the two in two files. A method is refused when it names a type of a library that is not there, or to which one assembly refers in two versions, and the model depends on which type that
  is: nobody can tell then whether two of them are one. What a theorem says about a type in `AboutTypes` has to be about the type in that library. Its other methods can be in the libraries that the claim names, or else in
  those that these refer to, and so on, and the claim is refused when two of these fit.
- **A library that is loaded twice.** Diesis takes it that a program has each library once, as .NET loads it by itself, whatever versions its assemblies were built with. A program with an `AssemblyLoadContext` of its own can
  have two of one library. Then a type of one is not that of the other, and a cast between them fails, of which no model speaks.
- **An object after an exception.** The model of a call that throws says which exception, and nothing about what the call had changed before.
- **An object that is not finished.** A constructor and an `init` setter can write `readonly` fields. While one of them runs, and between `new` and the last `init` setter in the braces behind it, whoever has the
  object already would see that. So it is refused to give the object away before: to store it or to give it back, also by a call that does it, however many methods lie between, such as `Register(rows); _count = count;`
  with `void Register(Rows rows) => rows.Last = this`. A call counts when its result, or something that it writes to, only could have the object in it. A setter without `init` counts as one that can run in braces.
  When an `init` setter takes an array or object out of a `readonly` field and then calls another `init` setter that calculates what it puts there, the use of the old one is refused, too.
- **Fields without a model.** A theorem about an object says nothing about the fields that the comment of its structure names, nothing about `static` ones, and nothing about those of a class derived from it.

A test for one of these stays a test.
