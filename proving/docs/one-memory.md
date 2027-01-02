# Models with one memory

The [usual model](compiled-code.md#what-a-model-is) of a method gives each parameter a content of its own: an array is a list of numbers, an object is a record. That is short and easy to prove something about, and it is wrong as soon as two
names lead to one thing. So Diesis refuses such methods, or asks for a condition.

There is a second kind of model for them. It has **one memory in which all objects stand**, and an object is a number. Two names for one object are then two equal numbers, and what is written through one is read through the other. Nobody has to
know who else has an object. The price is that a statement speaks about a memory, so it is longer.

```bash
diesis --model Shop.dll Shop.Cart.Add.inMemory --out Shop.Tests/Proofs
```

The ending `.inMemory` asks for such a model, for a method or for all methods of a type. A method with type parameters always gets one, [for every class at once](generic-methods.md), or for the types that you name: `Shop.Box<int>.Has.inMemory`.

```lean
def Compiled.Shop.Cart.Add.inMemory (m : Dotnet.Memory) («this» : BitVec 64) (item : BitVec 64) : Dotnet.Outcome (Dotnet.End Unit) := …
```

`diesis --prove` and the claims of a test know both kinds. A theorem about a model with one memory names the memory before the call, and says with `gives` or `ifGives` what holds of the result and of the memory after it.

## The memory

`Dotnet.Memory` says for each number which object it is. An object has its type, its length when it is an array or a text, and its **cells**:

| In C# | In the memory |
|---|---|
| a field of a class | a cell of its own. The fields of the class below come first |
| an array of numbers, or of structs without references | one cell with all bytes, the lowest first, as x64 and Arm64 have it |
| an array of objects, or of structs with references | the cells of each element, one element after the other |
| a struct without references | bytes, each field where .NET puts it |
| a text | one cell with two bytes for each character, and a zero behind the last |
| a number, an enum or a `bool` in a field | a cell with its bytes |
| a delegate | the object that it calls the method on, and the method. .NET keeps more there, so what reads it, such as `Target`, is a call that nobody knows |
| a row of objects on the stack, such as `ReadOnlySpan<object> all = [a, b, c]` | an array of its own, which goes when the method ends |
| the static fields of a type | an object, `Dotnet.staticsOf "Shop.Cart"` |
| a `readonly` static field | the number or the text that the code gives it, or else `Dotnet.onceSet "Shop.Cart" cell`: always the same object, of which the model knows the class when the static constructor makes it |
| `ref`, a span, a pointer | an object, one of its cells, and how many bytes behind the beginning of that |

Because numbers are bytes, a `ulong[]` read as a `Span<byte>`, `Unsafe.ReadUnaligned` and a struct laid over others need no rule of their own.

## How a call ends

`Dotnet.End` has three ways, and each but the last has the memory as it is then:

- `.value r m'`: the call returns `r`.
- `.throws e m'`: it throws the exception with the number `e`. What was written before the exception is in `m'`, and `catch` and `finally` see it.
- `.lost`: the call reads or writes outside of an object, through a pointer, by `Unsafe`, or in a span that `MemoryMarshal` made longer than what it lies over. .NET does not look there, and may read anything or end the program. **Every claim about a result is false of it.** Whoever proves one has to prove that no way
  leads there, and that is memory safety.

## What nobody knows

Some answers are not in the code: how much stack is left, what time it is, what bytes stand in an array that .NET did not clear, which digits .NET writes for a `double`, what a struct has after
it was copied to a place that lies partly over the first one, since .NET copies it in pieces. The model asks an opaque function for them. Nothing can be proved about the answer but that it is one, so a claim has to hold for each. Each question is
another one: two calls may get two answers. An answer also depends on what was asked: for two numbers `x` and `y` of the type `double`, `$"{x}"` and `$"{y}"` are two texts of which nobody knows the characters, and the model does not say that they are
one text. For this it writes the question into the memory first.

An exception that the method throws itself has in it what its constructor keeps, as soon as the method can look at it. Of one that comes out of a call, or from .NET itself, only the class is known, and that there is no other exception in it. Its text and
its number are such answers.

## Texts

.NET writes the characters of a new text into a buffer and makes the text of that at the end. A model leaves out the buffer and says which characters the text has:

```csharp
static string Both(int a) => string.Create(CultureInfo.InvariantCulture, $"{a}-{a:x}");
```

```lean
let v1 : Array (BitVec 16) := (Dotnet.Text.of #[45#16] /- "-" -/).units
.value (.value m.next (m.addText (Dotnet.Text.of (((Dotnet.signed v1 (a.signExtend 64) 1#32).append v1).append (Dotnet.hexadecimal (a.setWidth 64) false 1#32)))))
```

`Dotnet.signed`, `Dotnet.hexadecimal` and the others are ordinary definitions, so one can calculate with them and prove something about them. They are there for:

- texts that are put together: `a + b`, `$"..."`, also with a width, a handler of your own or a room on the stack, `string.Format` with a format that stands in the code, `FormattableString`, and what a `StringBuilder` gets of these;
- whole numbers, `bool` and `char`, with the formats `D`, `G`, `X` and `B`, and the other way round `int.Parse` and `int.TryParse`;
- an enum with its names, and a name that is read;
- a date, a time of day and a length of time in a format that stands in the code;
- the name of a type;
- small and large letters, the search for a text in another one, and the order of two texts;
- the bytes of a text in UTF-8, UTF-16, ASCII and Latin-1, in base64 and in hexadecimal, and the text that bytes are.

Whether .NET makes a new text or gives one that is there is a part of it: `a + null` is `a` itself, and `7.ToString()` gives the same object twice.

A hole with an object runs the `ToString()` of its class, when that is known, and is a call that nobody knows otherwise. After a cast to a `sealed` class it is known.

**The culture.** How a negative number begins, what separates the parts of a date, and how letters and the order of texts go in a culture is not in the code. The model reads the sign of a number from the object that .NET has for the culture of the thread,
and asks an opaque function for what the library of the system says. `CultureInfo.InvariantCulture` is known where no such library is asked. A model that asks the culture of the thread has the condition `Dotnet.PlainCulture`.

**A text that is not finished.** `string.Create` gives the code a span over the characters of a text that nobody has yet. It is no `string` in the model until .NET gives it back, and every call that nobody knows can change it, as
[the page on such calls](unknown-calls.md#what-such-a-call-can-change-and-what-it-cannot) says.

**An array that nobody else has.** In `string.Format("{0}-{1}", new object[] { a, Name(b) })` a call stands between the two elements. The model knows what is in the array behind it, since the method has given it to nobody.

**Messages.** The text of a message of .NET itself is an answer that nobody knows. .NET writes some of them with an object of the program in it, and asks that object for its text. The model has that call, too.

## Where a model stops

Some instructions have no exact meaning here: a vector that is as long as the processor has it, a jump into the middle of a loop, an object that is taken as one of another class. The model follows the method up to such an instruction, and says of the
rest only that nobody knows it:

```lean
let v1 : BitVec 32 := m.length all
if v1.slt 100#32 then .value (.value v1 m)
else m.unknown (BitVec 32) "what Shop.Vectors.Sum(int[]) does from 9 on, because of a vector that is as long as the processor has it" all none
```

Everything can be proved about an array with less than 100 elements then, and nothing about a longer one. The text names the place in the compiled code and the reason. The call stands for all that the method does from there on, so it may write to every
object that the method can reach, throw, or not end. A method of .NET is never followed only in part: where one has no model, the call to it is one [that nobody knows](unknown-calls.md).

A model stops as well before `Math.Max(double.NaN, Next())`. .NET can leave out all that `Next` does when it finds that the other operand is a constant that is no number, [a known fault](https://github.com/dotnet/runtime/issues/133718). In
`Math.Max(x, Next())` with a parameter `x`, only a caller could give it such a constant, and the model asks by [a condition](#what-the-model-assumes) that this does not happen. What stands in a variable of the method itself .NET does not
know at that time, so nothing is asked there.

The same goes for `Add(prices[i], name.Equals("gift"))`. .NET compares with a constant text before it does what stands to the left ([133966](https://github.com/dotnet/runtime/issues/133966)), so a `name` that is null comes before an `i` that is too large.
The model ends before such a statement when the part to the left can throw or write. It goes on where nobody can see the order: when `name` is a variable that nothing else can change and that is known to be there. `==` is not affected. A count of zeros
beside a variable that another operand changes through a reference is such a case, too. A method with `int.Log2`, `long.Log2` or `nint.Log2` has no model at all, since .NET does not always do what their code says.

And it stops where a struct with a reference in it is taken as another type, as in `Unsafe.As<Row, int>(ref row)`, or gets a pointer. .NET orders the fields of such a struct itself, and the objects come before the numbers, so the first one in the
code is often not the first one in memory. `Unsafe.As<Memory<char>, ReadOnlyMemory<char>>(ref text)` goes on, since the two have the same kinds of fields one after the other, and so does `Unsafe.As<Row, string>(ref row)` when the first field of `Row`
in the code is a `string`.

A model does not say whether a struct and one of its fields stand at the same place. It also stops where the address of a struct in a variable becomes a number.

## A library that is not there

A program can use a library whose file is not beside it. A model with places has no way to say that nobody knows the library, so it is refused. With one memory, the code of the program says enough about it to go on:

- A call into that library is an answer that nobody knows, and the name of the method stands in it: `m.unknown (BitVec 32) "int Shop.Prices.Of(string)" name`.
- An enum is a number with 64 bits, since the code does not say how large it is. Any other struct is a number too, and the same value has the same one. Where the program reads a field of such a struct, the model stops.
- An object has the fields that the code names, at numbers that no other class uses. What class stands above its own one, nobody knows, so a question like `it is Exception` has an answer that nobody knows either.

The same program with the file beside it can have another model. A claim about the model without it does not become one about the other.

## The condition of a catch

.NET asks the condition of `catch (E e) when (c)` before any `finally` block runs that lies between the `throw` and the `catch`. A model asks it at that time as well. Where the exception comes out of a call that may have run such a block, and the condition
looks at what the block may have changed, its answer is one that nobody knows.

## What the model assumes

Of the memory at the beginning:

- It is one that .NET can have: each field and element has a value of its type in it, or null, and an object of .NET itself is one that .NET has made.
- **A private field has in it what the code puts there.** When only its own class can write to a field, the model knows which classes the objects in it have, and so which method a virtual call on one of them runs. Reflection and `Unsafe` could put something else there, and no model speaks about that.
- The program runs on a computer with 64 bits that has the lowest byte first, with the `System.Private.CoreLib` that Diesis has read. Its own code is a part of the models, so another version of .NET can give another model, and a proof is checked again then.
- **The static constructors have run.** .NET runs one at the first use of a type. Where the code does not tell that it ends, and that nobody else sees what it does, the condition `Dotnet.StartedType "Shop.Prices"` says that it has.
- A pointer that the method is given leads into an object, or right behind it, or is null, and the object stays where it is as long as the method runs.
- A `ref` to a struct with references in it leads to a place that .NET keeps for such a struct. A struct without references can lie anywhere in the bytes of an object.
- There is enough memory and enough stack.

Of what happens beside the call, by conditions that a theorem has to name:

- `Dotnet.OneThread`: no other thread writes to what the method reads, or reads what it writes. So no lock has to wait. A thread that the method starts begins when the method has ended. A model asks for it where the code has `lock`, `volatile`, `Interlocked` or a method of
  `Monitor` or `Thread`, and where it calls code that nobody knows and that could start a thread.
- `Dotnet.ReturnedArraysRest`: nobody uses an array any more that was given back to an `ArrayPool`.
- `Dotnet.StructsApart`: no struct is copied to a place that lies partly over the one where it was read, on a way that the model does not show. Only code with `Unsafe`, `MemoryMarshal` or pointers asks for it. Where the model shows it, nobody knows what the copy has in the part that belongs to both.
- `Dotnet.OperandsKept`: .NET leaves out no operand of `Math.Max` or `Math.Min` that does something.
- `Dotnet.InterfacesByClass`: the class of an object says which interfaces it has. .NET asks an object itself when its class is an `IDynamicInterfaceCastable` or belongs to COM, and such an object can say something else the next time. Code that asks an
  object of an unknown class for an interface has this condition, and so has code that puts such an object into an array of an interface. Where a method makes such an object itself, its model ends at the question.
- `Dotnet.PlainCulture`: the culture of the thread is one of .NET and not of a class that somebody has derived from `CultureInfo`, and what .NET keeps of a culture was asked for before.
- `Dotnet.LongVectors`: a `Vector<T>` has 32 bytes.
- `Dotnet.AddressesEnd`: an address ends with what makes it good. Whoever is given a place by `ref` does not use its address in a later call, and whoever has a pointer to an object that `fixed` holds does not use it after the `fixed`. A model asks for it
  where the method puts such a pointer into a field or gives it back, and where it says of a place that a later call leaves it as it is. Where the method itself uses a pointer after the `fixed`, its model ends.

A model with conditions is `Compiled.Shop.Cart.Add.inMemory.when`, and takes them as its last arguments. Nothing can prove them.

## What it leaves out

- The order in which the collector moves objects. Which of two references into different objects is the lower one, and how far apart they are, is an answer that nobody knows. Whether they are the same is known where both lead to a value.
- How long anything takes, and what other programs see.
- How .NET searches for the text of one of its own messages, and what it notes meanwhile in the static fields of `System.SR`.
- Which assembly has a type or a method, as long as only one has it. Where two have the same full name, the model writes the assembly behind it. In Lean, a hidden type of a library with a name that .NET or another library can have as well, as `System.Collections.HashHelpers` or what the compiler writes for itself, always has its library in the name of the model: `Compiled.System.Collections.HashHelpers.GetPrime.«in Shop».inMemory`. So has a type with the name of one in a library that its own one refers to.

## How it is tested

Each model of the samples runs beside its method, for a build with optimization and one without it, on objects that nobody chose: how the call ends, what it returns or throws, and all objects that it can reach have to be the same afterwards. That memory of the
tests, written in C#, is compared with the one in Lean on random rows of writes and questions. The translation itself is [tested and not proved](compiled-code.md#what-you-trust).
