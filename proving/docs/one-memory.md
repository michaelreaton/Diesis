# Models with one memory

The [usual model](compiled-code.md#what-a-model-is) of a method gives each parameter a content of its own: an array is a list of numbers, an object is a record. That is short and easy to prove something about, and it is wrong as soon as two
names lead to one thing. So Diesis refuses such methods, or asks for a condition.

There is a second kind of model for them. It has **one memory in which all objects stand**, and an object is a number. Two names for one object are then two equal numbers, and what is written through one is read through the other. Nobody has to
know who else has an object. The price is that a statement speaks about a memory, so it is longer.

```bash
diesis --model Shop.dll Shop.Cart.Add.inMemory --out Shop.Tests/Proofs
```

The ending `.inMemory` asks for such a model, for a method or for all methods of a type. A method with type parameters gets one model for each choice of types with which its own assembly uses it.

```lean
def Compiled.Shop.Cart.Add.inMemory (m : Dotnet.Memory) («this» : BitVec 64) (item : BitVec 64) : Dotnet.Outcome (Dotnet.End Unit) := …
```

**So far Diesis writes these models, and Lean can prove something about them.** A test cannot name one yet: `Verify` and `diesis --prove` know the usual kind only, and refuse a claim about the other.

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
| a delegate | the object that it calls the method on, and the method |
| the static fields of a type | an object, `Dotnet.staticsOf "Shop.Cart"` |
| `ref`, a span, a pointer | an object, one of its cells, and how many bytes behind the beginning of that |

Because numbers are bytes, a `ulong[]` read as a `Span<byte>`, `Unsafe.ReadUnaligned` and a struct laid over others need no rule of their own.

## How a call ends

`Dotnet.End` has three ways, and each but the last has the memory as it is then:

- `.value r m'`: the call returns `r`.
- `.throws e m'`: it throws the exception with the number `e`. What was written before the exception is in `m'`, and `catch` and `finally` see it.
- `.lost`: the call reads or writes outside of an object, through a pointer or by `Unsafe`. .NET does not look there, and may read anything or end the program. **Every claim about a result is false of it.** Whoever proves one has to prove that no way
  leads there, and that is memory safety. The model also ends so where a virtual call meets a class whose method has no model: it says nothing there and names the method in its comment.

## What nobody knows

Some answers are not in the code: how much stack is left, what time it is, what bytes stand in an array that .NET did not clear, how a number is written in the culture of the thread, what a struct has after it was copied to a place that lies partly over the first one, since .NET copies it in pieces. The model asks an opaque function for them. Nothing can be proved
about the answer but that it is one, so a claim has to hold for each. Each question is another one: two calls may get two answers.

## What the model assumes

Of the memory at the beginning:

- It is one that .NET can have: each field and element has a value of its type in it, or null, and an object of .NET itself is one that .NET has made.
- The program runs on a computer with 64 bits that has the lowest byte first, with the `System.Private.CoreLib` that Diesis has read. Its own code is a part of the models, so another version of .NET can give another model, and a proof is checked again then.
- **The static constructors have run.** .NET runs one at the first use of a type. Where the code does not tell that it ends, and that nobody else sees what it does, the condition `Dotnet.StartedType "Shop.Prices"` says that it has.
- A pointer that the method is given leads into an object, or right behind it, or is null.
- There is enough memory and enough stack.

Of what happens beside the call, by conditions that a theorem has to name:

- `Dotnet.OneThread`: where the code has `lock`, `volatile` or `Interlocked`, no other thread writes to what the method reads, or reads what it writes. A thread that the method starts begins when the method has ended.
- `Dotnet.ReturnedArraysRest`: nobody uses an array any more that was given back to an `ArrayPool`.
- `Dotnet.StructsApart`: no struct is copied to a place that lies partly over the one where it was read, on a way that the model does not show. Only code with `Unsafe`, `MemoryMarshal` or pointers asks for it.

A model with conditions is `Compiled.Shop.Cart.Add.inMemory.when`, and takes them as its last arguments. Nothing can prove them.

## What it leaves out

- The order in which the collector moves objects. Which of two references into different objects is the lower one, and how far apart they are, is an answer that nobody knows. Whether they are the same is known where both lead to a value.
- How long anything takes, and what other programs see.
- What the name of a type hides: two types with one full name in two assemblies are refused.

What has no exact meaning is refused, as with the other kind, and the message says what it was and where.

## How it is tested

Each model of the samples runs beside its method, for a build with optimization and one without it, on objects that nobody chose: how the call ends, what it returns or throws, and all objects that it can reach have to be the same afterwards. That memory of the
tests, written in C#, is compared with the one in Lean on random rows of writes and questions. The translation itself is [tested and not proved](compiled-code.md#what-you-trust).
