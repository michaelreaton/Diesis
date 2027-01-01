# One proof for every class

.NET compiles `Box<T>.Has` once for all classes: the same machine code runs for `Box<string>` and for `Box<Order>`. So a model can speak of all of them at once, and one proof holds for each class that
somebody will ever put there.

```sh
diesis --model Shop.dll "Shop.Box<T>.Has" --out Shop.Tests/Proofs --start BoxProofs.lean
```

| The name | What the model is about |
|---|---|
| `Shop.Box<T>.Has`, or `Shop.Box<>.Has` | every class, interface, array and delegate that .NET lets stand for `T` |
| `Shop.Box<int>.Has`, `Shop.Sorter.Sort<System.Guid>` | this type alone. A struct always needs its own model, because .NET makes other code for each |
| `Shop.Pair<T, int>.Swap` | every class for the first, `int` for the second |
| `Shop.Loops.For<struct>` | a struct that nobody has written, see [below](#a-struct-that-nobody-has-written) |
| `Shop.Box<T>`, `Shop.Box<int>` | all methods of the type |
| `Shop.Sorter.Sort` | every class, as `Sort<T>` |
| `Shop.Box<int>.Has.inMemory` | `int` alone, with [one memory](one-memory.md) as the models for every class have it |

A type is written as in C#, with its namespace: `int?`, `(int, string)`, `System.Collections.Generic.List<int>`, `Shop.Order[]`. Where `where T : struct` leaves no class, the command says so and names types that fit, such as `<Shop.Sum, int>` for `where TJoins : struct, IJoins<T>`.

## What `T` is in the model

```csharp
public static T OrElse<T>(T? x, Func<T> other) where T : class => x ?? other();
```

```lean
def Compiled.Samples.Generic.OrElse_of_any_T.inMemory (m : Dotnet.Memory) (T : String) (x other : BitVec 64) :
    Dotnet.Outcome (Dotnet.End (BitVec 64)) :=
  if x = 0#64 then
    if other = 0#64 then .value (.throws m.next (m.addThrown "System.NullReferenceException"))
    else m.unknown (BitVec 64) "virtual !TResult System.Func<!TResult>.Invoke()" (T, other)
  else .value (.value x m)
```

`T` is the **name of a type**, `"string"` or `"Shop.Order[]"`. A value of the type `T` is the number of an object in the memory `m`, and 0 is null. What depends on the class is a question about that name:

- `typeof(T) == typeof(string)` is `T = "string"`.
- `x is T`, a cast to `T` and `catch (T)` ask the memory whether the class of the object is below `T`.
- `new T[n]`, `new Box<T>()` and the static fields of `Box<T>` have `T` in the name of what they make or read: `"Shop.Box<" ++ T ++ ">"`.
- A `readonly` static field of `Box<T>` is a constant for each class: `Dotnet.onceSet ("Shop.Box<" ++ T ++ ">") cell`. Nobody knows whether two of them, for two classes, are the same object.
- `EqualityComparer<T>.Default` is the one that .NET chooses: another one for `string`, for a class with `IEquatable<T>`, and for the rest.
- A method of `T` itself, such as `Equals`, `CompareTo` or one of an interface behind `where`, is `m.unknown`. It may give another answer each time, throw, or change what it can reach. Nothing is known of it, and no proof can rest on more.

The model says nothing about a struct. If you put the name of one there, the statement is about nothing that .NET runs.

## A proof

```lean
/-- For every class: what is not null comes back, and the function is not called. -/
theorem OrElse_gives_the_first (m : Dotnet.Memory) (T : String) (x other : BitVec 64) (alone : Dotnet.OneThread) (h : x ≠ 0#64) :
    (Compiled.Samples.Generic.OrElse_of_any_T.inMemory.when m T x other alone).gives fun r m' => r = x ∧ m' = m := by
  simp [Compiled.Samples.Generic.OrElse_of_any_T.inMemory.when, Compiled.Samples.Generic.OrElse_of_any_T.inMemory, h, Outcome.gives]
```

`m` is the memory before the call and `m'` the one after it, so `m' = m` says that nothing was changed. `gives` says that the call returns. `ifGives` asks nothing of a call that throws. The name with `.when` has the
conditions of the model as parameters, here that no other thread writes to the same objects meanwhile. A claim whose statement leaves them out is refused.

In a test, C# cannot write `Generic.OrElse<T>`, so the claim names the method as a text. The method with any class in the place of `T` does as well:

```csharp
AboutNames = ["Samples.Generic.OrElse<T>"],
// or
About = [Generic.OrElse<string>],
```

Such a theorem takes the place of an old test that calls `OrElse<string>`. It does not take the place of one that calls it with a struct.

## A struct that nobody has written

A library often leaves a struct to whoever uses it:

```csharp
public static void For<TAction>(int from, int to, TAction action) where TAction : struct, IAction
```

Where no struct in the library fits, or when you write `struct` in the place of the type, the model is about `SomeStruct.Shop.IAction`. This is any struct that has the interfaces behind `where`, no others, and no field. What its methods do nobody
knows, so each call of them is `m.unknown`, also of `ToString`, `Equals`, `GetHashCode` and of a method that the interface has code for. What you prove then holds whatever they do.

```lean
m.unknown Unit "void SomeStruct.Shop.IAction.Shop.IAction.Invoke(int)" (action.1, action.2.1, action.2.2, i)
```

It does not hold for a struct with a field: .NET copies fields, and the model has none. Nor does it for one with more interfaces, since a method can ask whether it has them. For these, name your own struct.

## What such a model does not say

- **An array of a class below.** A variable of the type `T[]` can hold an array of a class below `T`. .NET looks at each object that is stored there, and throws when it does not fit. The model is `.lost` where the array is not exactly a `T[]`: every claim is false of it, so a
  proof has to assume that it is one.
- **A type that grows.** A method that calls itself with `List<T>`, then with `List<List<T>>`, and so on, is followed twice. What comes then is `m.unknown`.
- **Two answers of .NET that only a person can tell apart.** Where a class has one interface in two ways, as `C<T> : A<T>, I<string>` with `A<T> : I<T>`, another method runs for `string`. Such a call is `m.unknown`.
