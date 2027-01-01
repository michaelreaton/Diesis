# Calls that nobody knows

A model with one memory says what a method does to every object it can reach. Some of the code that a method calls is not there to be read, or has no model yet. This page says what the model has in such a place, and what you can still prove.

## What the model says

```csharp
static int Twice(Func<int, int> f, int n) => f(n) + f(n);
```

The class that is behind a delegate or an interface is known only to the running program. So the model has a call with a name and no meaning:

```lean
(m.unknown (BitVec 32) "virtual int System.Func<int, int>.Invoke(int)" (f, n)).goOn fun (r1 : BitVec 32) (m1 : Dotnet.Memory) =>
  (m1.unknown (BitVec 32) "virtual int System.Func<int, int>.Invoke(int)" (f, n)).goOn fun (r2 : BitVec 32) (m2 : Dotnet.Memory) =>
    .value (.value (r1 + r2) m2)
```

`m.unknown` can give any value of its type, throw any exception, or never end. Nothing says which, so a theorem about the method has to hold for all of them. Its answer depends on the whole memory, and the memory after a call is never the one
before it. So nobody can prove that `r1` and `r2` are the same, and in .NET they need not be.

The model asks first for what the program itself knows: the classes of the assembly behind an interface, and the methods that its code makes a delegate of. Each of these is followed as any other call. Only what is left is unknown.

Where the code itself has made the object, its class is known, and the call is no question: `new Loud().Say()` through a variable of the type `Voice` runs the method of `Loud`. The same holds for an object that a `readonly` static field got from
the static constructor, as the delegate in `static readonly Func<int, int> Twice = n => 2 * n;`.

It is also known when another method gives the object, or a field has it, and the code there says which class it can have. In `foreach (int one in UpTo(end))` with a method `UpTo` of your own that uses `yield`, every call of the loop runs the code
that the compiler has made of `UpTo`. A `private` or `readonly` field has what the code of its assembly writes there, so a call on `_first` is no question after `private readonly Link _first = new One();`. Where there can be objects of several
classes, the model asks which one it is, and has no unknown call behind the last. One way on which the object can come from anywhere else is enough, such as a constructor that stores what it is given, and the call is unknown as before.

## Which calls are unknown

- a call through an interface, a delegate or a virtual method, for an object of a class that the assembly does not know;
- native code (`[DllImport]`), and every other method that has no code in its file;
- a method of .NET when it, or anything in .NET that it calls, has no model.

**Where .NET begins.** The unknown call is the one that your code makes, such as `string.Format`, and not the first one without a model deep inside it. A border further in would say a little more, but about the inside of one release of .NET, in names
that no document has and that the next release may not have either. A method of .NET that has a model with all that it calls is no border: it is followed to its last instruction.

A method of your own program that has no model is not made an unknown call. Its callers have none either, and `diesis` says why.

## What such a call can change, and what it cannot

Unknown means unknown: the call may write to every array and to every field of every object and every static field. What the model says of the memory behind it is only what no code can change:

- an object keeps its type, and an array its length;
- a text keeps its characters, and a delegate its method. For a text that is so from the moment at which .NET has finished it. While .NET makes one, as in `string.Create`, whoever has the address of a character can write there. So `addBlankText`
  makes an object that is no text yet and that every unknown call can change, and `finishText` makes a text of it where the method of .NET gives it back. A finished text can change when the call itself gets a reference with which one can write to
  it, and the model names the texts for which that is so. Code that keeps an address and writes there when the text is finished breaks a rule of .NET, and no model speaks of it;
- a `readonly` static field keeps the object that the static constructor has made for it, where its code shows which one that is. Any other static field can have something else;
- a new object is none of those that were there before.

**What a method has given to nobody stays.** An array that the method has made itself, and whose number it has put nowhere else, cannot be found by any other code:

```csharp
static int Sum(Func<int, int> f)
{
    int[] all = new int[3];
    for (int i = 0; i < all.Length; i++) all[i] = f(i);
    return all[0] + all[1] + all[2];
}
```

Here the model has `(m.unknown ...).keeping fun m1 => m1.keep m all`: behind the call, `all` is as it was before it. An object counts as given away from the moment when its number goes into a field, an element, a static field, another object, a delegate, an
exception, a struct that is handed on, or to a call that may keep it. A method of the program that only reads or writes it gives it back. The array of a pool that was given back counts as given away. A `ref` to a variable is in the hands of a call only
while it runs, unless the call gives back a reference itself or gets a place where it can put one. With `ref pair.First` the call has all of `pair` in its hands. An object with a
variable that goes to code at an address (`delegate*`) counts as given away. In doubt, the object counts as given away.

With `Unsafe`, a call could keep the address behind a `ref` and write there later. Where a model says that a later call leaves the variable as it is, it has the condition `Dotnet.AddressesEnd`.

**A calculation changes nothing.** Some methods of .NET only make numbers of numbers, such as `Math.SinCos(x)`, and have no model yet. Nobody knows the number or whether there is an exception, but the memory behind the call is the one
before it: `m1.keepAll m`. The list of these types is short and written out in the code. A method that gets or gives an object, a reference or a text is never one of them, since it could keep it, change it, or ask for the culture of the thread.

## What this takes for granted

- **One thread.** Unknown code can start a thread that goes on when the call has ended. The model has the condition `Dotnet.OneThread` then. Only a static method of .NET itself that gets and gives nothing but numbers and texts does not ask for it, since it has nothing of the program in its hands.
- **Nobody writes to a text without a reference for it.** `unsafe` code can write to any text of which it knows the address. A model does not allow for that, and neither does .NET.
- **Nobody writes to a `readonly` static field after its static constructor**, by reflection, by `unsafe` code or through the class `Unsafe`. Diesis looks for every ordinary write in the code that it reads, and does not rely on the field if there is one.
- **Only the code of an assembly writes to its private fields**, and to its `readonly` ones, where the model has the class of an object from such a field. Reflection, `Unsafe` and an `UnsafeAccessor` in another assembly could put an object of another
  class there. A field with an attribute that is not for the compiler or for tools, such as `[JsonInclude]`, does not count, and neither do the fields of a class that has such an attribute or `[Serializable]`.
- **Memory is safe on the other side.** Unknown code can end the program or write anywhere, when it uses pointers wrongly. A theorem speaks of calls in which it does not.

## What can be proved

- That the method itself reads and writes within its arrays, whatever the calls give: `.lost` is on no way.
- What the method does when a call throws, and what it does to its own objects.
- Everything that holds for each answer: `Math.Clamp(rules.Rate(order), 0, 100)` is between 0 and 100 for any `IRules`.

What the call itself gives cannot be proved, and a theorem that needs it can say so as an assumption about `m.unknown` for this name.

A model that has nothing but one such call, as of `int Roll(Random dice) => dice.Next(6);`, is right and says next to nothing. Counts of how much has a model list these apart.

**Two runs in one statement.** What a call gives is a function of the memory that it begins with. So two runs that begin with the same `m` get the same answers, and one could prove that a method which asks for the time gives the same twice. .NET does
not say that. In a statement, no two runs of models with an unknown call or another answer that nobody knows may begin with the same memory: let the second one begin with the memory that the first one has left, or with a variable of its own. A
model that asks nothing can be run twice from one memory, and gives the same.
