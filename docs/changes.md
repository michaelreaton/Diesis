# Changes

The newest come first. Lines about speed are explained in [performance](performance.md).

## Changes in 2.4.0

- **`CheckByRunning` keeps the copies in which it runs old tests** ([276](https://github.com/michaelreaton/Diesis/issues/276)). .NET can end the whole process after a copy of an assembly is unloaded
  while other tests run ([dotnet/runtime#140074](https://github.com/dotnet/runtime/issues/140074) and [135588](https://github.com/dotnet/runtime/issues/135588)). Two of our own test runs on .NET 10 ended in
  the middle. One of these faults can be the cause, and we do not know whether it was. Now nothing is unloaded. So each call of `CheckByRunning` keeps one copy of your project's assemblies until the tests
  end, with what their `static` fields hold, and other tests find these copies in `AppDomain.GetAssemblies()`. A copy of two small assemblies takes about 1 MB.
- **Damaged code gets a reason in place of an internal error.** A file in which a method is called with too few values ended in an internal error for some methods of .NET, such as
  `string.Concat(string[])` and `BitOperations.LeadingZeroCount`. No compiler writes such a file. It never got a model, and now it is refused with its reason.
- **Where a method catches the end of the memory, nothing of any length has a model.** .NET ends with an `OutOfMemoryException` when a text gets longer than 1,073,741,791 characters, or an array than
  2,147,483,591 elements. A model has no such limit. So a method with `try { return (a + b).Length; } catch (OutOfMemoryException) { return -1; }` had a model that never said `-1`, and our documents named
  this as known. Now such a method is refused when it makes a text, an array or a longer list in that `try`, or calls a method that does. That goes for `ToArray` of a span or a memory
  that the method was given, too: both can show what is no array, and have more elements than any array. And it goes for `ToString` of an enum whose names have more than a million characters together
  ([329](https://github.com/michaelreaton/Diesis/issues/329)). Short ones, such as `new int[4]`, and a `catch` for another exception keep their
  model. None of the 161,766 methods of 85 public libraries lost its model by it.

**Please update if you prove C# methods with `ref`, `in`, `out` or spans.** This version repairs [models of C# methods](../proving/docs/compiled-code.md) that did not say what .NET does:

- **Two places of different types that are one** ([279](https://github.com/michaelreaton/Diesis/issues/279)). `static int Read(ref Seat a, ref Coupon b) { b.Worth = 9; return a.Row; }` gives 9
  when both structs lie over each other in a third one with `LayoutKind.Explicit`, which needs no `unsafe`. The model of `Read` had no condition when `Seat` and `Coupon` have a text each: Diesis took two places for
  one only when they were of one type, when both had nothing but numbers, or when one type was inside the other. The same went for a number in a struct with a text that the method cannot name: a private field
  of another struct, the mark of a `Nullable<T>` that says whether it has a value, or a field that the model leaves out. Now two such places can be one unless one of them has nothing but objects in it and the
  other has none, which .NET never lays over each other. A theorem about such a method needs the condition `DifferentPlaces`. The test `CodeProofs` names the methods that you have to state again.
- **A struct in an `object`** ([287](https://github.com/michaelreaton/Diesis/issues/287)). A struct that is called by way of an interface is called in its object, so `public int Follow(object? other) { N = 9; return other is Counter c ? c.N : 0; }`
  of the struct `Counter` gives 9 when `other` is the object that it is called in. The models of 2.2.0 and 2.3.0 gave the old number and had no condition. The same went for a `ref`, an `out` or a span that `Unsafe.Unbox` gives. A theorem about a
  method that changes one of these and tests an `object` for a struct or a number needs `DifferentPlaces` now.
- **A memory over something that is no array** ([302](https://github.com/michaelreaton/Diesis/issues/302)). `static int Read(Memory<Seat> a, ref Coupon b) { b.Worth = 9; return a.Span[0].Row; }` gives 9 when a `MemoryManager<Seat>` gives a memory
  over the `Seat` that lies at one place with the `Coupon`. The model had no condition, because a memory was taken for one that is always over an array or a text. The same went for two memories, for a memory and a span, for a memory over the number
  or struct in an `object`, and for one over a field that the model leaves out. Now a memory can be over whatever a span can be over. A theorem about a method that is given a memory of structs, and changes that or something else, may need
  `DifferentPlaces` now. With numbers in both it needed that before.
- **An override that tests for another type** ([289](https://github.com/michaelreaton/Diesis/issues/289)). When `Meter.Read(object? a)` tests `a is uint` and `OtherMeter.Read` overrides it with `a is int`, a method that makes an `OtherMeter`,
  calls `Read(a)` and tests `a is uint` itself got a wrong model in 2.2.0 and 2.3.0: the number of the `uint` was given to the method that asks for an `int`. Both have one type in the model, and so have an enumeration and its number. It has no model now.
- **What `--propose` says about two methods** ([291](https://github.com/michaelreaton/Diesis/issues/291)). For `OrMinusOne(object? a) => a is int n ? n : -1` and the same with a `uint`, `--claim same` said in 2.2.0 and 2.3.0 that both give the same
  "for every int a". In .NET the first one gives 7 for `(object)7`, and the second one gives -1. The command asked for the types in the model, where an `int` and a `uint` have one, and not for those in the code. Since 2.0.0 it also compared a method
  that takes an `int` with one that takes a `uint`, and since 2.1.0 two methods that leave their result in different places, as `x = 5` and `y = 5` with two `ref` parameters. Such claims are refused now. The theorems that it wrote are true of the two
  models, so look at the C# types once more where you kept one. The sentence says `object` for such a parameter, and an example has a number with its type, as in `IsNotSeven((uint)7)`. Since 2.1.0 it also left out a text that a method does not use,
  and compared `a.Length` with `b.Length` for two methods that take both. Each parameter is compared with the one at the same place now. A claim about a method that can be overridden is true of that method alone, and says so now. An array and a list
  with the same elements are compared without `--claim same` too, and examples such as `(Level)(-1)` and `System.Int128.Parse("…")` are written so that C# reads them. A method that calls itself with such an `object` ended the program with an internal
  error, and is refused by name now.
- **What a method does before it throws** ([294](https://github.com/michaelreaton/Diesis/issues/294)). `--propose` said of two methods that they give the same or throw the same exception, when one of them adds something to a list before it
  throws and the other one does not. The caller finds the new element in the list. Such a claim is refused now. Where both may have changed the same things, the sentence says that it does not speak of what is in them after an exception. An
  `int` and a `ref int` were compared as if they were the same. Now `ref`, `out`, `in` and a value are compared only with the same one. `in` and the struct that a method is called on may stand for a value when neither method changes
  anything that it is given. And `--claim back` names the other type when one method gives a list and the other one takes an array. The theorems were true of the models. If you kept one about two methods, look at both once more.
- **Examples that are C#** ([294](https://github.com/michaelreaton/Diesis/issues/294)). The sentences and examples of `--propose` did not compile for many methods. A span of `-1` and `2` was `(4294967295, 2)`, what a method left behind a
  `ref` or an `out` was a number without a sign, and an enum had no name there. Now a span is `[-1, 2]`, and there are `int x = 0; Shop.IsOpen(ref x)`, `order.IsPaid()`, `order.Total`, `a + b` and `@for` for a parameter with such a name.
  A parameter has one name in the whole sentence, and `--given` takes it, too. A record is `new Price(0, "EUR")`, and an object that C# cannot make with these fields is told by them. `NO` could come with an `int?` that has no value and a
  `-1` in it, which .NET never makes: no example is like that now. And a method with a dictionary that has texts as keys ended `--propose` with an internal error, and gets its claim now. Our tests give every form to the C# compiler and run
  the examples.
- **A call stands there only where C# takes this very method for it** ([294](https://github.com/michaelreaton/Diesis/issues/294)). With `IsFree(long x)` beside `IsFree(int x, bool isMember = false)`, C# takes the second one for `Shop.IsFree(0)`. So
  the example is `Shop.IsFree((long)0)`. Where no such text is known, the sentence has words: `the method Shop.IsFree(int) with 0`. That is so for a method beside one with `[OverloadResolutionPriority]`, for a struct that C# would copy
  before the call, and for a list that is given to a method with an array. A condition such as "x and y are different places" is always said, also in a claim about two `out` parameters and nothing else, and it names the right ones
  when a parameter is called `self`. `--given "_x == 0"` asks which input is meant when two can be. And a method that returns nothing and has an `out bool ok` "leaves true in ok": it does not "return true".
- **A `long` that is made of a condition** ([284](https://github.com/michaelreaton/Diesis/issues/284)). For `long x = n is 1 or 2 ? 1L : 0L;` the model took `x ^ 1L` for a number of 32 bits, and so `x & y` and `x | y` with another one
  like it. Then `(uint)((ulong)~(x ^ 1L) >> 1)` was 2147483647 in the model, and is 4294967295 in .NET. Most methods with such a calculation were refused. They have a model now, with 64 bits.
- **A number that does not fit its type** ([285](https://github.com/michaelreaton/Diesis/issues/285), [288](https://github.com/michaelreaton/Diesis/issues/288)). A static constructor can use a class with `LayoutKind.Explicit` in which a
  `bool` and a `byte` are one place, without `unsafe`, and so give a `static readonly bool` the number 2. The models of 2.2.0 and 2.3.0 had the field as if each of the two had a place of its own. Such a constructor is refused now, as one that uses such a
  struct already was. The rest is code that the C# compiler does not write: in CIL a constructor can also write the 2 itself, and a method can hand over 256 for a `byte`. Where .NET takes the lower bits of a number, the model now takes them too, also for the
  methods of `BigInteger`, `decimal`, `Int128`, `UInt128` and `Math`. A number that does not fit and is put into an `object`, a `bool` with a byte that is neither 0 nor 1, a `long` that is
  given for a smaller number, and a constant that is used as a field have no model.
- **An array where a list belongs.** An array, a list, a span, a `Memory<T>` and a dictionary are all an array in a model. In CIL that the C# compiler does not write, a method can hand an array to a parameter for a list. .NET then reads the
  array as if it were a list, and the model gave the length of the array. The same went for a span or memory in place of an array. Where a method hands on one of these five, keeps it, gives it back or calls something on it, Diesis now compares
  the types, and refuses the method when they do not fit. The guide names [the places where it does not compare them yet](../proving/docs/compiled-code.md#spans). A write through a `ReadOnlySpan<T>` is refused as well: it can end
  the process when a text or a table of the program is behind it, and C# has no such write without `Unsafe` or `MemoryMarshal`.
- **What a constructor has not written yet.** In CIL, the constructor of a struct can use the object in a field before it has put one there, and a method can write into an interpolated text that it has not begun. .NET throws a
  `NullReferenceException` then, or writes into an object of somebody else, and the model said nothing of it. Such methods are refused now. The C# compiler writes no such code. One case is open: a `Memory<T>` in such a field.
- **Two questions, one in the other, before an exception** ([303](https://github.com/michaelreaton/Diesis/issues/303)). After `if (a) { text = ...; if (b) throw ...; }`, Diesis took what is known where `a` holds for what is known always: the culture of an
  interpolated text, and what stands in the array of a `string.Format`. So the model named the exception of the method, and .NET could throw the one that it throws for a date which the calendar of the culture does not have, or the one
  from the `ToString` of an object. C# can have such code. The same happened when an interpolated text began for the invariant culture in a `try` block, and after it again for another culture.
- **A copy of an interpolated text** ([304](https://github.com/michaelreaton/Diesis/issues/304)). After `a = b = isLong ? new DefaultInterpolatedStringHandler(...) : new DefaultInterpolatedStringHandler(...)`, both variables have one array of .NET, and
  each gives it back. Later two others get the same array. A method that makes such a copy is refused, and so is an exception whose constructor does.
- **What the constructor of an exception does** ([305](https://github.com/michaelreaton/Diesis/issues/305)). A model says of an exception that it is thrown, and nothing of its constructor. So Diesis looked for what such a constructor must not do, and did not find everything:
  a `Source` or `HelpLink` that a class of its own overrides, a `struct` that is not written, and a `static` field that is written as if it belonged to the object. Now it is the other way round: a constructor is accepted when each of its
  instructions is one of those that are known to do nothing else. In the 99 libraries with which we count, the same 840 of 1,147 constructors are accepted as before.
  Four forms of CIL that the C# compiler does not write are still open, such as an object of an `abstract` class: .NET throws another exception there than the model says.
- **A message of .NET with one of your values in it** ([310](https://github.com/michaelreaton/Diesis/issues/310)). `ArgumentOutOfRangeException.ThrowIfGreaterThan(a, b)` and its relatives write both values into the message before they throw. For a type of your own that is its `ToString`, which can
  throw something else or change something, and the model did not say so. Such a call is refused now, and so is one with a `DateTime`, which the calendar of the culture may not have. With numbers, `bool`, `char`, enums and texts it has a model as before.
- **An object that is null, and something else that fails.** `shelf.Books.Count += values[i]` can fail in two ways at once: `Books` is null, and `i` is outside. C# reads the left side first, and so the model said that
  `NullReferenceException` comes. But on x64, .NET may throw the exception of the right side first (reported as [dotnet/runtime#140140](https://github.com/dotnet/runtime/issues/140140)). So it is, too, when the read and
  the write are two statements, `int count = shelf.Books.Count; shelf.Books.Count = count + values[i];`, and then the same method can throw another exception once it is optimized. .NET 10 also does it with
  `shelf.Books.Position.X = values[i]` and with a `ref` to a field ([dotnet/runtime#125124](https://github.com/dotnet/runtime/issues/125124) and [125343](https://github.com/dotnet/runtime/issues/125343), repaired in
  .NET 11). Such a method is refused now when the object may be null, on every machine and version, and also when its methods, properties or lambdas do the same. Two things can fail without looking like it, and there 2.3.0
  has a wrong model, too, when the code knows that the object is null. The first use of a class runs its static constructor. With `static class Prices { public static readonly int First = 9 / Zero(); }`, the line
  `if (shelf.Books == null) shelf.Books!.Count += Prices.First;` throws a `TypeInitializationException`, and the model said `NullReferenceException`. And `HasFlag` throws for a value of another enum: with two fields of the type `Enum`,
  `if (shelf.Books == null) shelf.Books!.Position.IsOpen = days.First.HasFlag(days.Second);` throws an `ArgumentException` on .NET 10, and the model said `NullReferenceException`. Both are refused now. [The guide](../proving/docs/compiled-code.md) says how to write such a method so that it has a model, and names four forms that are refused although it is certain which exception comes.
  Where no object can be null, nothing changes.
- **Null in code without `#nullable`: a theorem about such code can need one more case.** Code with `#nullable` switched off does not say what may be null. Up to 2.3.0 a model took every field of it for never null, and the guide
  said so. So the model of `int Count() => _prices.Length;` gave a number, where .NET throws a `NullReferenceException` for an object that was made with `new Cart(null)`. Now a field of such code may be null, unless the code of its
  assembly gives a reason that it never is: nobody else can write to it, and every constructor and method writes something that is there, as in `_prices = prices ?? throw new ArgumentNullException();`. What is not certain is no reason,
  such as a field that is filled by `Fill(out _prices)`, or after the object was handed to a method. A parameter of such code may be null when the code asks about it: `a == null ? -1 : a.Length` had the model `a.size`, and has both answers now. A property of an interface may be null, too. In a model the field or parameter is an `Option` then, with `none`
  for null. The test `CodeProofs` names the methods that you have to state again, and [the guide](../proving/docs/compiled-code.md#a-field-that-may-be-null) shows how a theorem says that a field is there. In code with `#nullable`
  switched on, its own fields and parameters stay as they are. It changes where it uses an object of a class without these marks, and the private fields of the classes of .NET have none. So a model can have an `Option` there, too.
  And the refusal above is for all code. In 99 libraries, 15,582 methods had a model that stand in a class with such marks: 18 lose it, 9 of them by that refusal, and 3,112 have another text.

**An internal error in place of a model** ([280](https://github.com/michaelreaton/Diesis/issues/280)). When a method writes `(byte)(isNew ? 1 : 0)` into a field on one way, and leaves it as it was on another way that
calls a method which can throw, Diesis ended with an error of its own. The same happened with the other numbers of 8, 16, 64 or 128 bits, `char` and enums. These methods have a model now.

**Methods that have a model now:**

- More of LINQ: `Take`, `Skip`, `TakeWhile`, `SkipWhile`, `Distinct`, `Last`, `Single` and their relatives with `OrDefault`
  ([142](https://github.com/michaelreaton/Diesis/issues/142)), `Max` and `Min` for all whole numbers up to 64 bits and for `char`, and LINQ over the characters of a
  `string`, as in `s.All(char.IsAsciiDigit)` and `string.Concat(s.Reverse())`. We compared .NET 10 and 11 call by call, also with the smaller LINQ that a trimmed
  program gets. Where they call the lambdas for different elements, a lambda that can fail or that changes something is refused.
- `OrderBy`, `OrderByDescending`, `ThenBy`, `ThenByDescending`, `Order`, `OrderDescending` and `Reverse` of LINQ, by numbers, enums, `char` and `bool`, and `Array.Sort`,
  `List.Sort` and `Sort` of a span for whole numbers, enums, `char` and `bool`. With LINQ, equal ones stay as they were. For `double` and `float`, `Array.Sort` and the
  other two are an unknown function. Theorems say that all elements are still there and that none stands before a smaller one. We compared .NET 10 and 11 with a stable
  sort, in eight settings with 2,077,992 calls each. An order of texts is refused, because each culture has its own
  ([142](https://github.com/michaelreaton/Diesis/issues/142)).
- Texts that are compared [without regard to case](../proving/docs/compiled-code.md#texts-without-regard-to-case): `Equals`, `StartsWith`, `EndsWith`, `Contains`, `IndexOf` and `LastIndexOf` with
  `StringComparison.OrdinalIgnoreCase`, for a `string` and for a span, `string.Compare` of two whole texts, `CompareTo` of two spans, and `StringComparer.OrdinalIgnoreCase`
  ([264](https://github.com/michaelreaton/Diesis/issues/264)). For ASCII the model knows the answer, and `diesis --propose` proves that `"a.PDF"` is a PDF and what the last four characters of any PDF are. For other
  characters the answer depends on the computer, so a claim can use that equal texts have one length, and not that `"é"` is equal to `"É"`. Of the number from `Compare` the model knows the sign only, also for null. `Replace`, and
  dictionaries and sets with such a comparer, stay refused. 59 more of the 161,766 methods of 85 public libraries have a model with this.
- [Which of two texts comes first](../proving/docs/compiled-code.md#which-text-comes-first) by the numbers of their characters: `string.CompareOrdinal`, `string.Compare` and `CompareTo` of two spans with `StringComparison.Ordinal`,
  and `StringComparer.Ordinal`. The model knows the order, and of the number its sign. Each way to ask has a number of its own, and all have the same sign. In .NET 11 also `StartsWith` and `EndsWith` of a character with a `StringComparison`. Both comparers can be kept in a variable or in a
  `static readonly` field, and `new Dictionary<string, int>(StringComparer.Ordinal)` has the model of one without a comparer.
  Fourteen more methods of the same libraries have a model with it.
- `string.Concat` of spans, and with it `Path.Combine` and `Path.Join` of two or three parts, on Linux, macOS and Windows, each with its own rules ([265](https://github.com/michaelreaton/Diesis/issues/265)). `diesis --propose` finds that
  `Path.Combine("/srv/shop", name)` is not always below `/srv/shop`. Nine more methods of the same libraries have a model with it.
- Writes through a part of an array, as in `BinaryPrimitives.WriteUInt32BigEndian(to.AsSpan(at), n)`, and loops that go on with the rest of a span or memory, as in
  `rest = rest[1..]` ([250](https://github.com/michaelreaton/Diesis/issues/250)). The array may be null. A part of a `string` that a loop has cut can be given back.
- An `out` struct that is filled field by field, as the code for vectors and matrices does it: `result.X = left.X + right.X; result.Y = …`. Where `result` could
  be the variable `left`, the theorem states that it is another one. 1,214 methods in 99 public libraries got a model by this. A struct in a local variable
  can be filled like that also in a method with `SkipLocalsInit`.
- Null in code without `#nullable`, see above. And a call that hands over null, as in `Print(order, null)`, is about a model of the method with a case for it, also where C# says that the parameter is never null.

**The classes of the kernel are no longer public.** The package `Diesis.Kernel` brings `Diesis.Core.dll` and `Diesis.Load.dll` with it, which [are no interface](what-it-checks.md#known-gaps). A C# program that
used their classes itself could make the kernel call a false statement a theorem: by adding a constant without a check, by taking back terms that a constant still named, with a number that is no term, or by
declaring something in the middle of a check. That took such a program. A file cannot do it, and `diesis`, the GitHub action, `ProofChecker` and `ProofSession` never did. Now everything that checks, adds or
withdraws a constant is `internal`. What is still public reads the terms of a file or makes terms, and a test lists all of it. The same holds for `Diesis.Second.dll`: the second kernel always checks the whole file now, and a program cannot make an answer of it by hand. The kernel also refuses such numbers itself now. Reflection and unsafe code get around
this, as they do in any .NET library. If your program used these classes, `ProofChecker.Check` and `ProofSession.Check` do the same.

**A question to a session can declare a structure.** `question.Structure("Point", ("x", nat), ("y", nat))` adds the type, `Point.mk`, `Point.x`, `Point.y` and the recursor
([guide](library.md#ask-many-questions-about-one-library)). All other inductive types still have to come from Lean.

**Compressed exports** ([298](https://github.com/michaelreaton/Diesis/issues/298)). `diesis --prove` writes its exports as `.ndjson.gz`, and `diesis --check-export` called such a file "not well formed". Now every command and the library read a
file that `gzip` compressed, with the verdict that the plain file gets. A damaged file, one that was cut off and several compressed files in a row get no verdict (exit code 66). .NET gives the text of a file that was cut off up to there and reports no error,
so Diesis reads the frame of the format itself: the compressed part has to end where the checksum begins, and the checksum and the length have to fit. Where a compressed export comes from a pipe or a stream, the answer is DECLINED, with what to do.
The tool from NuGet ended with an error of its own when the export came from a pipe, compressed or not. It reads a plain one now.

## Changes in 2.3.0

**Please update if you prove C# methods.** This version repairs [models of C# methods](../proving/docs/compiled-code.md) that did not say what .NET does. 2.2.0 named the first two of these as
known. We and our reviewers found the others beside them, and no user has reported one:

- **Types that are written in one way and are not the same** ([259](https://github.com/michaelreaton/Diesis/issues/259)). Two libraries of a program can each have an
  `internal enum Level` in one namespace, made of `byte` in one and of `sbyte` in the other. A type can have the name `@int`, and `A<int>.B` is not `A.B<int>`. Diesis
  compared types by their text in many places: where a type stands for a type parameter, in casts and `is`, where it looks for the method that an interface or a `virtual`
  call leads to, and where a proof takes the place of an old test. Now it asks in which library a type is defined, and where. When a library is not there, or one assembly refers to it in two
  versions, nobody can tell two of its types apart, and a method for which that matters is refused.
- **A `readonly` field that a constructor hands on by `ref` or `out`, together with its object** ([260](https://github.com/michaelreaton/Diesis/issues/260)). With
  `Fill(this, ref _count)` in a constructor or an `init` setter, the method that is called sees the field change. Its theorem now asks that both are different places, as for
  other fields: `(apart : DifferentPlaces "box" "count")`. The test `CodeProofs` names the methods that you have to state again. The same goes for a constructor that keeps its object
  somewhere before, so that the method could know it from there. Only a constructor that uses `this` for nothing but its fields and the constructor below it is taken for one that does not. And if
  a program calls a constructor of a class for an object that is finished, or that somebody has already, no `readonly` field in the whole program counts as fixed. CIL can do that with a plain call, and C# only with
  `[UnsafeAccessor]`. With that attribute a program can also get a `ref` to a field. No field with the name that it gives counts as fixed any more, or as one that only its own library can name. And where a library has the
  attribute `IgnoresAccessChecksTo`, which .NET obeys although it has no such class itself, every field of the program counts as one that all its libraries can name.
- **A `static readonly` field that a method reads too early.** While a static constructor runs, a method that it calls can find a field without its value. The model of the method had the last
  value. Diesis refuses it now, if the field changed after it was read.
- **A claim about a type of another library with the same name.** `CodeProofs` checked the claim with the first type of that name. Now what a theorem says about a type in `AboutTypes` has to be about that
  type in its own library. Other methods in the statement are looked for in the libraries that the claim names, then in those that these refer to, and a claim is refused when two fit.
- **An old test that a proof did not replace.** A theorem about an object says nothing about the fields that its structure leaves out, nothing about `static` ones, and nothing about objects of another type or with other type arguments. An old test that
  reads such a field, by its name or through a property without a body, an event or the `==` of a record, was called replaced, and so was one in which code of the compiler calls a method that Diesis cannot name.
  The same happened when it calls such a method by way of an interface or of a class above, and for an object that it gets from a method: `Shop.Newest().ToString()` names only `object.ToString`. `CheckByRunning` did not name
  these properties either. Such a test has to stay now, or the claim names the type in `ApartTypes`. `CheckByRunning` still takes a theorem about `Box<int>` for one about every `Box<T>`: .NET does not say which one ran.
- **An old test with an object whose class its code does not name** ([271](https://github.com/michaelreaton/Diesis/issues/271)). `Shop.Newest().Cost() + new Gift().Cost()` was called replaced by a theorem that says nothing about
  `Price.Cost`: `Newest` gives back an interface, and the gift, the only class with a `Cost` that the test names, stood for the price. Now such an object counts as one of every class of the project below its declared type. That
  goes for what a method or a field of the project gives, an `out` variable, the parameter of a lambda, an exception that is caught, and what a cast finds. Such a test stays, and the message names the method of
  the interface. Write the class into the test, as in `((Price)Shop.Newest()).Cost()`, and the message names `Price.Cost` in its place.
  **Some ways are left**, and `Check` can still miss a method there: a field of the test that a helper of the test fills, when other code calls the helper with an object of another class; an object that the test
  has given to the project before, and gets back; a list that a generic method of the project changes, or one that casts it; `TryGet<T>(out T value)` of a package; a type parameter with a class of
  the project as its limit; and a class that is a list of its own type. `CheckByRunning` finds these, because it sees what runs. The next version goes by another rule: an object has a known class only where the code shows how it was made.
- **Two types of exceptions with one name, in two libraries.** A model says of an exception only what its type is called, so two methods that throw one of these each could be
  proved to be the same. Models of both have no place in one file any more.
- **A signature with the long form of a type**, `valuetype System.Int32` for `int`. .NET takes both for one type, and Diesis took them for two. No compiler writes the long form, and a method with it is refused.
- **A library that is signed with a key of .NET and is not from there.** The secret half of one of these keys is public, and NumSharp, for example, uses it. Diesis took such a library for a part of .NET and did not
  look at what its code does to its own `readonly` fields. Now a library is a part of .NET only when it was also built from the same state of the sources as the core library.
- **An attribute that .NET knows by its name.** The runtime finds `InlineArrayAttribute` and a few others by the name and the namespace beside it, also when the attribute stands in another type or is generic. Diesis
  went by the whole name, and took such a struct for a plain one. For these attributes, and for `InternalsVisibleTo`, it compares as the runtime does now. No C# compiler writes such an attribute by itself.
- **A type of the program that has the name of one of .NET**, such as `System.Int32` or `System.Nullable`, in a text with a format, as in `$"{x:N2}"`. .NET asks the type
  itself, which can fail.

**`diesis --propose` finds more examples with texts** ([263](https://github.com/michaelreaton/Diesis/issues/263)). It puts characters in front of the texts that the code names, and joins two of them. So it finds
`"/.invoice.pdf"` against the claim that a name that ends in `.invoice.pdf` has no `/`. It also tries two records
that are equal, or differ in one part only.

**A request when it finds a bug.** Beneath the first example against a claim about your code, `diesis --propose` prints one more line. It asks you to name Diesis where you report or repair the bug, so that the maintainers can repeat what you found
and others learn that their code can be checked, too. [It is a request and not a condition](../README.md#credit), and the licence is the same as before.

**Lean 4.33.1, 4.34.0 and 4.34.1.** Diesis checks their exports and projects now. Their kernel has the rules of 4.35.0 and one more: it may run compiled code
for `Lean.reduceBool` and `Lean.reduceNat`. Diesis never does that, so a file in which a declaration uses one of these names is declined, and the report names both
([details](lean-versions.md#lean-4331-to-4350)).

**`--lean` holds a file to the version it names.** The tool `diesis` has one kernel for Lean 4.35.0 and 4.36.0, and now for 4.33.1 to 4.34.1 too. With `--lean 4.35.0`
it still took a file that said 4.36.0, and the other way round, although the documents say that a file of another version is declined. The two have
the same rules, so no verdict was wrong. For 4.33.1 to 4.34.1 it would matter, and now the kernel knows which version was asked for and declines every other one. That holds for `--changed` too,
which has a record of an earlier run. Only `--arena-export` and `--show` still [read other versions](design.md#17-one-tool-for-all-lean-versions).

**In a project, every module has to come from the project's own Lean.** `diesis` compared the compiled modules with each other, and Lean's own `Init.olean` only with the versions that it knows.

**`diesis --why` and `diesis --seal`** find the version of an export by themselves now, as the other commands do. Before, they declined an export of Lean 4.37 or 4.38 unless `--lean` named the version.

**Old headers of the Arena.** The kernel of 4.36.0 took some exports of 4.29.1 and 4.34.0-rc2, and of 4.34.1 and 4.35.0 without their commit, because the Lean Kernel
Arena has such files. Now only `--arena-export` does. Make an export of 4.29.1 again with Lean 4.33.1 or later.

**A file without a declaration** is still accepted, because nothing in it is wrong. But the last line said "every declaration was checked", which sounds like more
than it is. It says "the file has no declaration, so nothing was checked" now, in every command and in the library, and the reason in a JSON report is
`no-declarations`. The report of `diesis --changed` has a `reason` now, as the others have.

**Diesis Largo is faster.** [Largo](../proving/largo/README.md), our checker with a proof of consistency in Lean, accepts Mathlib in 1,923 s by the clock and 1,898 s of
processor time. With 2.2.0 it was 2,805 s and 2,580 s. The clock runs inside the checker, from the reading of its own basic library to the answer, and the processor time is that of the
whole process.
The library of con-leche takes 132 s of processor time in place of 309 s, because the rules can open the bytes of a text now. These are single runs with one
thread, less than a day apart, on a computer that was overloaded with other work. Measured on the same day, 100,000 declarations of Mathlib take 27% fewer instructions than with 2.2.0.
[All numbers](../proving/largo/DETAILS.md#what-it-accepts)

- What Largo proves is the same, and so are its answers for the tests of the Lean Kernel Arena: 551 of 564 right, 13 declined, none wrong.
- It needs a little more memory for Mathlib, 12.1 GiB in place of 11.6, and more for cslib, 6.1 in place of 4.5. It keeps what the levels of a constant make of its type.
- A search finds the steps of a check, and what it does not find goes a slower way. After one constant that was too deep for the stack, and sometimes after one that was too large, 2.2.0 did not
  search any more in the rest of the file. No answer was wrong because of it. Now only that constant is left out.
- The search asks for no product that could have more than 128 MiB. Before, a much larger one ended the check with an exception. One that would just fit is not asked for either, so a
  theorem about two numbers that together have one bit more than that can be declined now.
- With `--trees`, a damaged line ended the program with an exception. The file is declined now, and so is an empty one, as an empty export is.
- `--why` and `--trace` print MiB and say so. They called it MB.
- The list of [what you trust](../proving/largo/README.md#what-you-trust) names every file of the reader. It had left out `LineReader.cs`, `Trees.cs` and `TreeFile.cs`.

## Changes in 2.2.0

This version is about [proofs of C# methods](../proving/docs/compiled-code.md): more methods have a model, more claims are proved without help, and the
models that 2.1.1 had wrong are refused. The kernel does the same checks with [fewer instructions](performance.md#changes-for-220).

**Please update, whatever you use Diesis for.** This version repairs a wrong verdict of the kernel, and models of C# methods that did not say what .NET does.

**Several workers could accept a proof of `False`.** When more than one worker checks an exported file, 2.0.0, 2.1.0 and 2.1.1 can accept a false theorem without
naming an axiom. Several workers check with `--jobs`, with `--changed`, in the [GitHub Action](github-action.md), and in the library with `Threads`. `--changed` and
the action take up to eight by themselves. The file has to be made for it: with 1.4 million terms or more, and none of them in its last 64 KB. Diesis gives every
loaded term a number, so that it knows quickly which terms are the same. Without a term near the end it guesses from the size of the file how many there are. It
guessed too many here, and the places that were left over stood for terms that it made later, all with one number.

- Lean's own exporter can write a file that ends like that, if its last declaration is a type with several hundred constructors: with 900 of them, the last 133 KB had no term. So somebody who
  wants to mislead you may get there with a Lean project as well. We have not built one. The verdict on an honest file was right all the same: where every proof is right, there is nothing
  wrong to accept. For `Init` and for the first 100,000 declarations of Mathlib every number belongs to a loaded term.
- One worker refuses the file, and so does 1.7.4, the version before 2.0.0. The second kernel refuses it too, but 2.1.1 asks it about a file of this size only with `--second all`.
- `diesis` in a project folder is not affected. It reads what Lean has compiled, without these numbers.

We found this ourselves on 31 December 2026, in a review before this version. A model of another maker suspected the place, and two more made files that show it.
There are numbers for loaded terms only now, and `PlacesWithoutATermTests` checks such files with a right and with a false proof.

**If you prove C# methods:** in eleven cases a proof could say something false about the method. We found them ourselves, by
looking for examples where a model and .NET differ; no user has reported one. Two more are known and not repaired yet. They are the last ones in this list.

**An object that is not finished** ([217](https://github.com/michaelreaton/Diesis/issues/217)). We asked for a model of 161,766 methods of 85 public
libraries, and none of the 33,262 that get one is of this kind:

- **A constructor or an `init` setter that calls a method which stores its object or gives it back.** Whoever has the object sees its `readonly` fields
  change after that, and the model had them as they were at the call. The same goes for a property of the object that runs in braces before the last
  `init` setter. All of these are refused now.
- **An `init` setter that takes an array or object out of a `readonly` field and then calls another `init` setter, which puts a new one there.**

**A `readonly` field, or an array in a `static readonly` one, that is written in a way that we did not see**
([222](https://github.com/michaelreaton/Diesis/issues/222)). The model still had the values that stand in the code. Diesis now follows such an array, and
every reference to such a field, to each place where it goes. It does not rely on the values where one of these can happen:

- A program makes a `ReadOnlySpan` over the array or the field, a reference of that with `MemoryMarshal.GetReference`, and writes there. Or it gets the
  array out of an `Expression<...>`.
- The elements are structs whose own `Equals` or `CompareTo` writes to them, and `Array.IndexOf`, `Contains` or another search compares them where they
  stand. A `readonly struct` can do that, too.
- The array itself is what a search looks for, and a comparer or an object of the program writes to it.
- A constructor writes to a field of another object of its class, or leaves a span over one of its own behind.
- Another assembly of the program writes to a field that it can name, or the program to one of .NET, such as `TimeSpan.Zero`.

**A write to a dictionary that has a comparer of its own** ([226](https://github.com/michaelreaton/Diesis/issues/226)). `d[key] = value` asks the comparer,
and one of your own can throw or change something. The model said nothing of it. A theorem about a method that writes to a dictionary from somewhere else has
the condition `(keys : UsualKeys)` now, and the test `CodeProofs` names the methods that you have to state again. A dictionary that the method made itself
needs nothing.

**The attribute `[CompilerGenerated]` on code of a person, or of a generator** ([232](https://github.com/michaelreaton/Diesis/issues/232)). Diesis took it as a
proof that the C# compiler had written the code, and left out some questions. An `Equals` with the attribute that says that an object is not equal to itself
had a model that said it is. The same went for a record compared with `null`, the type that a record gives for its comparison, properties with the word
`field`, an `Equals` with the attribute for another type, whose `?` was lost, so that it seemed never to be given `null`, and classes that look like those
behind lambdas: when their static constructor fails, of which 2.1.1 had repaired only one form, when a delegate is made for a method of such a class without
an object, which .NET refuses, and when generic code keeps its delegates in one field for all types, so that everybody gets the one of whoever came first.
The attribute only says where to look now, and the code decides. A method with the attribute is also named where Diesis lists the methods without a proof. Only in a record, one that has the attribute and
the name of a method that the compiler writes there, such as `ToString`, still counts as the compiler's in such a list.

**`Math.Max` and `Math.Min` beside a "not a number"** ([231](https://github.com/michaelreaton/Diesis/issues/231)). When .NET knows while it compiles that one
argument is no number, it leaves out the other one, and an exception or a write with it. Diesis refused that for `double.NaN` itself, and not for what is
calculated from constants, given back by a method or handed to one, also when only a part of it is known, as in `double.PositiveInfinity * (n & 0)`. It
follows these ways now. An operand that always fails is left out in the same way beside `Math.MinMagnitude`, `MathF.Min` and `Vector128.Max`, which have no
model in other places, and is refused there, too. So is a method with `nint.Log2` anywhere in its code, like one with `int.Log2` or `long.Log2`, also when it
never comes to that call: when .NET sees a negative constant there, it mostly does not run the method at all. `best = Math.Max(best, a[i])` keeps its model, and so does every one of the 36,865 methods of 85 public libraries that had one.

**`string.Equals` with a constant text, beside an operand that changes something** ([233](https://github.com/michaelreaton/Diesis/issues/233)). In
`Rename(item) + (string.Equals(item.Name, "ab") ? 1 : 0)`, .NET 10 and 11 can compare first and rename then. That is a fault of theirs, repaired in .NET 12.
2.1.0 refused some of these expressions. Now all are refused in which the text that is compared may change, or may be null where the call ends with an
exception for null, also when the constant comes from the caller. `==` is not affected. The same is refused for `LeadingZeroCount` and `TrailingZeroCount`,
of `BitOperations` and of the number types, when the variable is changed by `ref` or `out` in the same expression, which goes wrong on x64 processors
without LZCNT or BMI1.

**A type that .NET does not load** ([241](https://github.com/michaelreaton/Diesis/issues/241)). C# compiles a type with `LayoutKind.Explicit` that has a
`string` and an `int` at the same offset, one of that kind with type parameters, one with more than 128 MB, and one that needs itself without an end. .NET
loads none of them, and a method that names one can end with an exception, also where it only calls a static method, has a `catch` for one or has it after
`where`. Such methods are refused now. To be on the safe side, so are some with types that .NET does load, for example those of more than 64 MB. The guide
names them.

**`Math.Pow` with a number that was made of bits** ([230](https://github.com/michaelreaton/Diesis/issues/230)). In a model, all bits that stand for "not a
number" gave the same number. `Math.Pow(1, x)` tells some of them from others, so two calls that give different results in .NET could be proved to give the
same. A model says no more now than that such bits give no number, and a method that makes a number of bits and calls `Math.Pow` is refused.

**A static method of an interface that is called for a type parameter** ([236](https://github.com/michaelreaton/Diesis/issues/236)). With `static virtual int
Next(int x) => x + x;` in the interface, the type that stands for `T` can have another `Next`. `T.Next(x)` had the right model, but
`new Func<int, int>(T.Next)` could have the method of the interface.

**A method for which an `internal` or `private` interface has code** ([237](https://github.com/michaelreaton/Diesis/issues/237)). With
`int Off(int price) => price - 1;` in the interface, `discount.Off(price)` had this code in the model, although the class of the object can have another
`Off`. Such a call is refused now, as it was for a `public` interface.

**A method that makes an object with a finalizer** ([240](https://github.com/michaelreaton/Diesis/issues/240)). As soon as nobody has the object any more,
.NET may call `~Lease()`, also while the method still works with an array that it took out of the object. The model said nothing of what `~Lease()` writes
there. Such a method is refused now. For a method that is given such an object, the documents now say what its model takes for granted: that somebody else
keeps the object until the method ends.

**A `Memory<T>` or span that a method reads before it writes it.** C# does not allow that, but Visual Basic does. .NET gives an empty one, and the model had null for it,
which a `Memory<T>` cannot be. Such a method is refused now.

**Known, and not repaired in this version.** Both need unusual code, and 2.1.1 has them, too. We found them in the last review and did not want to keep the
repair of the kernel waiting for them:

- **Two types that look the same to Diesis** ([259](https://github.com/michaelreaton/Diesis/issues/259)). Two libraries of a program can each have an
  `internal enum Level` in one namespace, made of `byte` in one and of `sbyte` in the other. Where both stand for a type parameter, as in `Level?`, or where an object is
  asked whether it is one, Diesis can take the second for the first. The same goes for a type with the name `@int`, and for `A<int>.B` beside `A.B<int>`.
- **A `readonly` field that a constructor hands on by `ref` or `out`, together with its object** ([260](https://github.com/michaelreaton/Diesis/issues/260)).
  With `Fill(this, ref _count)` in a constructor or an `init` setter, the model of `Fill` takes for granted that `_count` of the object stays as it is.

**A tool that ended with an error:** a method that carries a number in an object over a loop, as in `object box = x`, has a model now
([223](https://github.com/michaelreaton/Diesis/issues/223)). A loop after which a variable may have no object any more, as in
`for (…) last = given;` with a `Stamp? given`, ended with an internal error. It is refused with its reason now
([249](https://github.com/michaelreaton/Diesis/issues/249)).

**Refused in 2.1.0 and 2.1.1 without need:** a method of two numbers that asks `a == b` first and gives a `bool`
([195](https://github.com/michaelreaton/Diesis/issues/195)), and a loop in a class with a field for an object without fields
([196](https://github.com/michaelreaton/Diesis/issues/196)).

**A model that Lean could not read:** a parameter with the name `given`, `requires`, `ensures` or `throws` made a text that Lean refuses, because it has another
meaning for these words behind the name of a definition. They stand in `«»` now, as other words of Lean do.

**A message that charged the wrong test:** when `CheckByRunning` names a method that another test may have called at the same time, it says so
([190](https://github.com/michaelreaton/Diesis/issues/190)).

**No warning with the newer test runner** ([238](https://github.com/michaelreaton/Diesis/issues/238)). With `Microsoft.Testing.Platform` as the runner in
`global.json`, the old test ran in place of a proof that does not fit any more, and `dotnet test` did not say so. It does now, for test projects in C#,
from version 2.3 of the platform and the SDK of .NET 11 on. Older ones do not pass on what a passing test program says, and `DIESIS_PROOFS_REQUIRED=1` helps
there. A build server was not affected: the test fails there, with every runner.

**`diesis --propose` when a file cannot be written:** several ways to prove a claim run side by side. When one of them failed, for example on a full disk, the
others went on, and the message could be that of another fault ([247](https://github.com/michaelreaton/Diesis/issues/247)). They are stopped now, and the
message names the folder that cannot be written, and no longer the library.

**An old test that a class inherits:** with `Otherwise = new InvoiceTests().Total`, what the constructor of `InvoiceTests` calls counts now, also when the
test itself stands in a class above it. The same goes for `T.Next(x)` in a test: what the type that stands for `T` has for it counts. Three more things count:
code that an interface has for a method of another interface, the first value of a `static` property, and the `Equals` that you wrote for a record that a test
compares with `==`. Before, a claim could take the place of such a test without a word about these methods.

**New in models:**

- Calls of `virtual` methods. Where the code does not say which class the object has, the theorem states it: `(exact : ExactClass "Shop.Invoice")`.
- A choice between two arrays, objects, places or delegates, as in `(isLeap ? Leap : Usual)[month]`.
- `catch (X) when (...)` and `throw;`, also in a loop that tries again ([140](https://github.com/michaelreaton/Diesis/issues/140)).
- `goto` into the middle of a loop and out of several loops ([176](https://github.com/michaelreaton/Diesis/issues/176)).
- `DateTime.AddDays` and its relatives, and `TimeSpan.FromDays` and its relatives, with a whole number
  ([177](https://github.com/michaelreaton/Diesis/issues/177)).
- Looking for a key in a `Dictionary<K, V>`: `d[key]`, `ContainsKey`, `TryGetValue` and `Add`. For a dictionary that the method is given, the theorem
  states that it has no comparer of its own: `(keys : UsualKeys)` ([124](https://github.com/michaelreaton/Diesis/issues/124)).
- Equality of records with texts in them, such as `record Money(decimal Amount, string Currency)`, with other records, and with structs and classes of
  your own that implement `IEquatable` of themselves ([146](https://github.com/michaelreaton/Diesis/issues/146)).
- `Array.IndexOf` and `Array.Reverse`, the same for a list, `List.Contains`, and `Array.Clear` of a part of an array
  ([122](https://github.com/michaelreaton/Diesis/issues/122)).
- `float`, in the same way as `double`: a model says which calculations are made, in which order and in which size
  ([125](https://github.com/michaelreaton/Diesis/issues/125)).
- `char.IsLetter`, `IsDigit`, `IsWhiteSpace` and their relatives, and `string.IsNullOrWhiteSpace`. The first 128 or 256 characters are known, and white space for all of
  them. About the others a model says only that the same character has the same answer each time
  ([228](https://github.com/michaelreaton/Diesis/issues/228)).
- Searches in a text by the numbers of its characters: `IndexOf`, `LastIndexOf`, `Contains`, `StartsWith`, `EndsWith` and `Replace`, for a text with
  `StringComparison.Ordinal`. Also `Trim`, `Remove`, `Insert`, `PadLeft`, `PadRight` and `new string(c, count)`. `LastIndexOf` with a start is still refused
  ([227](https://github.com/michaelreaton/Diesis/issues/227)).
- `IndexOfAny` of a text, `Trim` with several characters, and the methods of `System.Text.Ascii`. `ToLowerInvariant` and `ToUpperInvariant` have a model where the text is
  known to be ASCII, as in `Ascii.IsValid(s) ? s.ToLowerInvariant() : null`. For others the answer depends on the machine.
- `Path.GetFileName`, `GetExtension` and `GetFileNameWithoutExtension` on Linux and macOS. A proof with one of them does not count on Windows, and the old test runs there.
- An object that keeps an array, a list or another object that it is given.
- `Equals(object? obj)` and other methods that test an object for one type.
- Texts with values in them, such as `$"no row {row}"`, as the message of an exception. What such a text says is still not in a model
  ([143](https://github.com/michaelreaton/Diesis/issues/143)).
- Static constructors with loops, tables and calls of the program's own methods. They are followed to their end.
- A private array that an object made for itself needs no condition about different places any more.

Of the 202,185 methods of 99 public libraries, 47,873 have a model now, 8,237 more than with 2.1.1. 93 that had one are refused now, 66 of them for one struct of
one library. The [progress report](../proving/docs/progress.md) has the count for each library. For 85 of them we ran the methods beside their models, 36,591 on .NET 11 and
36,450 on .NET 10, with more than two million inputs on each, and all gave the same. The others could not be run here, most of them because a library that they need was not there.

**More claims proved without help.** The new tactic `by_its_walk` goes through a method in the order in which it runs, and finds by itself what holds before
every round of a loop. Of 500 true claims about public libraries that we work with it proves 393, and of 113 others that we had kept aside 74
([209](https://github.com/michaelreaton/Diesis/issues/209)).

**Diesis Largo is fast enough for whole libraries** ([205](https://github.com/michaelreaton/Diesis/issues/205)). [Largo](../proving/largo/README.md) is our checker with
a proof of consistency in Lean. 2.1.1 was too slow for the large libraries. Now it accepts Mathlib in 2,580 s of processor time with 11.6 GiB of memory, and gives the right answer
for 551 of 564 tests of the Lean Kernel Arena, up from 542. The other 13 are declined, and none is wrong. The rules of con-leche stand as methods in C# now, each
one proved, and a search without a proof asks for one after the other. The claim is about what a theorem says, not about which proof of it was checked.

**New commands and tools:**

- `diesis --changed-tests` runs only [the tests that a change can reach](../proving/docs/changed-tests.md). It needs no proofs.
- `diesis --slow-tests` says for each slow test whether a proof could take its place.
- `proving/Diesis.Proving.Agreement` runs the methods of any library beside their models and compares them
  ([188](https://github.com/michaelreaton/Diesis/issues/188)).
- A build server can [keep the answer of the second kernel](../proving/docs/compiled-code.md#a-build-server-that-remembers).

**One kernel in the source** ([180](https://github.com/michaelreaton/Diesis/issues/180)). The source still had the earlier forms of the kernel, which only
a build with `DiesisV5=false` and similar options used, and that build had stopped working. They are gone, with the options. Packages and the builds of our
tests had the newest one before, so leaving out the others changes no answer. Whoever builds Diesis from its source gets the same kernel as in the
packages now, without an option.

## Changes in 2.1.1

This version repairs [models of C# methods](../proving/docs/compiled-code.md) that did not say what .NET does, and updates [Diesis Largo](../proving/largo/README.md).

**Please update if you prove C# methods with 2.1.0 or older.** In these cases a proof could say something false about the method. We found them by
attacking our own models; no user has reported one. Each has a test now that fails without its repair:

- **A span over a field, or over the bytes of an array.** `new Span<int>(ref box.Count)` shows a field of an object, and `MemoryMarshal.AsBytes(values)`
  shows the numbers of an array as bytes. The model of a method that is given such a span and also what it lies in, and writes to one of them, was right
  for two different places only and did not say so ([211](https://github.com/michaelreaton/Diesis/issues/211)). Its theorem now asks that they are different
  places. The same holds for `Memory<T>`, and for `ref`, `in` and `out` to a number of another type. A method that you proved and that has the condition now
  is named by the test `CodeProofs`: write `(apart : DifferentPlaces "box" "shown")` into its theorem.
- **A method of an interface with a body of its own**, asked through a generic struct or a generic `sealed` class. When a method of the type looked like
  the one of the interface only for this type argument, the model took it, and .NET does not ([210](https://github.com/michaelreaton/Diesis/issues/210)).
  The choice is compared with the one of the .NET runtime now, for all types of five assemblies of .NET.
- **A static constructor that fails**, in a struct with a property that only gives or sets an array or object, in a record that is compared with `null`,
  and in a `[CompilerGenerated]` class with a trivial constructor. .NET throws a `TypeInitializationException`, and the model gave a value
  ([212](https://github.com/michaelreaton/Diesis/issues/212)).
- **A field that lies over the length of a `Memory<T>`** in a type with `LayoutKind.Explicit` ([213](https://github.com/michaelreaton/Diesis/issues/213)).
  Such a type is refused now.
- **A `ref Memory<T>` or `ref ReadOnlyMemory<T>` to a field** that is later reassigned or cleared with `default`
  ([214](https://github.com/michaelreaton/Diesis/issues/214)). The model kept seeing the old value instead of the field; such a reference is refused now.
  By-value copies and references to a local `Memory<T>` variable still have a model.

**Diesis Largo** now runs compiled con-leche functions in one proved loop with verified cut-offs and memoization (542 right of 564 Arena tests with 0 wrong, up from 487).

The verdicts of the kernel are not affected by any of this, and its code is the same as in 2.1.0.

## Changes in 2.1.0

This version is mainly about [proofs of C# methods](../proving/docs/compiled-code.md): many more methods have a model, and some models of 2.0.0 that
were wrong for certain calls are repaired.

**Please update if you prove C# methods with 2.0.0.** In these cases its model did not say what .NET does, so a proof could say something false.
All were found by comparing models with the running .NET or by reading the translator, and each has a test now:

- **One object handed in twice.** A method with two parameters of one class, or two `ref` parameters of one type, that writes to one of them and puts
  the old value back, or ends with an exception after the write. The model was right for two different objects only and did not say so
  ([168](https://github.com/michaelreaton/Diesis/issues/168)). Such a method now asks in its theorem that the two are different places.
- **`throw new AggregateException(null)`** and a few other exceptions of .NET whose constructor throws an exception itself. The model named the wrong
  one ([164](https://github.com/michaelreaton/Diesis/issues/164)).
- **`int.Log2` and `long.Log2` of a negative number.** .NET 10 and 11 do not always throw there as their code says
  ([167](https://github.com/michaelreaton/Diesis/issues/167)). Both are refused now. `uint.Log2`, `ulong.Log2` and `BitOperations.Log2` are not affected.
- **`Math.Max` and `Math.Min` with the constant `double.NaN`.** .NET leaves out what the other operand does, so `Math.Max(a[i], double.NaN)` does not throw
  for an `i` outside of the array, and the model said that it does. Such a call is refused now when the other operand can throw or change something.
- **One object with two names inside of a method.** An object that is taken out of a list or a copy of it and handed to a helper that writes to it and puts the old value back, and an object that
  has itself in a field of a base type ([181](https://github.com/michaelreaton/Diesis/issues/181)).
- **An object that a call replaces by an equal one.** A method that keeps `h.Box`, calls another one that does `h.Box = new Box { X = h.Box.X }`, and then writes to one of the two. The model took them for one
  object ([193](https://github.com/michaelreaton/Diesis/issues/193)).
- **Null where the model had an object.** After `Array.Clear(boxes)` the elements are null ([182](https://github.com/michaelreaton/Diesis/issues/182)). So is an object in `x.GetValueOrDefault()` when `x` is null, one in a property with `[AllowNull]` or
  `[MaybeNull]` or with a getter like `field ??= Load()` ([186](https://github.com/michaelreaton/Diesis/issues/186)), and one that a call returns, such as `default(KeyValuePair<int, Item?>).Value` ([187](https://github.com/michaelreaton/Diesis/issues/187)). The model gave a number where .NET throws a `NullReferenceException`.
- **A write into an array of a derived type.** `Array.Fill` and generic code throw an `ArrayTypeMismatchException` when a `Base` goes into what really is a `Derived[]`. The model wrote it.
- **`<=` and `>=` of `double` in generic code**, as with `INumber<T>`. The model said true when one of the two is not a number ([183](https://github.com/michaelreaton/Diesis/issues/183)).
- **A class whose static constructor fails**, for example because it makes a delegate from null. .NET ends every use of the class with a `TypeInitializationException`, and the model gave a value ([184](https://github.com/michaelreaton/Diesis/issues/184)).
- **A call through an interface in generic code**, when the class has a method that only looks like the one of the interface. The model took that one ([185](https://github.com/michaelreaton/Diesis/issues/185)).

The verdicts of the kernel are not affected by any of this.

**New in models:** `string` and its characters, `Span<T>`, `ReadOnlySpan<T>` and `Memory<T>` with their searches and copies, `stackalloc`, `BigInteger`,
what rounding a `decimal` gives digit by digit, LINQ over arrays and lists, `try` with `catch` and `finally`, exception types of your own, methods that
call themselves, `==` and `Equals` of sealed records, `typeof(T)`, counts and turns of bits, `BinaryPrimitives`, structs with offsets of their own,
`Enum.HasFlag`, and `new DateTime(year, month, day)`. [The table in the guide](../proving/docs/compiled-code.md) says for each what is covered and what is refused by name.
`HasFlag` in a generic method is refused for enums of 8 and 16 bits, where .NET 10 and 11 can give a wrong answer
([dotnet/runtime#138344](https://github.com/dotnet/runtime/issues/138344)).

**What C# writes with a `?` can be null in a model.** That goes for parameters, fields, results and properties of an interface. `a?.b`, `??` and tests for
null have a model, and a use of null throws as in .NET.

**Conditions that nothing can prove.** Some methods have a model that is right for some calls only: two references that must be to different places,
an interface whose properties must give the same each time, or numbers near the largest size of a `BigInteger`. The model then has a second name that
ends in `.when`, and every theorem about it states the condition. `diesis --propose` and `diesis --model --start` write it by themselves.

**Proofs written for 2.0.0** need their models written again with `diesis --model ASSEMBLY.dll --out FOLDER`, and a few need a change:

- A parameter or field with a `?` is an `Option` now. The message names it and shows the call that says the same as before.
- What a `decimal` operation gives is known now, where it was an unknown function. Proofs that unfold it can need `by_rounding`.
- A field that is a `string` is in the model now, and has no line among the fields that were left out.
- A property of an interface with a body in the interface can give anything, since a class may fill it in another way.
- A method that needs one of the conditions above has to be named with `.when`.
- A few methods that had a model are refused now, because it was wrong or could not be told to be right. The message names what stands in the way.

`diesis --prove` names each finished theorem that it does not count, and says why. Before, it said nothing about a theorem that names a method only through
a definition of its own ([170](https://github.com/michaelreaton/Diesis/issues/170)). `--version` says which versions of Lean are supported.
Nothing in the framework is decided by the clock any more: a search ends after a number of tries, the same on every machine.

**The kernel is faster and needs less memory:** see [performance](performance.md#changes-for-210). Three edge cases of the public term types,
which no file can lead to, end in an exception where memory next to a table was read or written before
([171](https://github.com/michaelreaton/Diesis/issues/171)). A program reaches them only when it makes up numbers of terms, or fills the table of names.

## Changes in 2.0.0

Diesis can prove what a C# method does, for every input. `diesis --propose` reads the compiled condition of a test, looks for a value that breaks it, and tries to prove it.
It proves claims about arithmetic and bits by itself, and some about loops.
`diesis --model` writes what any method does in Lean, for proofs by hand. `diesis --prove` checks what is proved, and
the new package `Diesis.Proving` compares the proof with the loaded code in every `dotnet test`, on .NET 10 and 11. `Diesis.Kernel` has a build for .NET 10 too. It is made for calculations over numbers, arrays, lists and objects. The
translation is tested and not proved, and what has no model is refused by name. See [your first proof](../proving/docs/first-proof.md) and
[what it can do, and what you trust](../proving/docs/compiled-code.md).

Diesis now contains a second, small kernel, written from Lean's source without the first one's code. A verdict
counts only if both agree, otherwise the file is declined and the report names the declaration and what each says. The
report also says when a file was too large to be checked twice. See [the second kernel](second.md).

`diesis` without arguments, in the folder of a built Lean project, checks all theorems of the
project. No export is needed: Diesis reads the compiled modules of Lean 4.35.0 to 4.38.0-rc1 itself.
It answers with one line, or with the finding, its file and line and the next step. It refuses to
say PASS when the compiled modules are not what the source files say. It also says which theorems
are new or mean something else since the last PASS, and which ones say nothing because their
hypotheses contradict each other. For the latter the kernel has checked a proof of `False` from
them. [Section 16 of the design](design.md#16-a-project-folder-without-an-export) has the details.
One tool, `Diesis`, has the kernels for all supported Lean versions and takes the one that the
project or the export asks for, or the one given with `--lean`. The tools with one kernel are still
there. All earlier options stay as they are. Reasons for a rejected declaration name the constants,
which they gave as numbers before.

One of the kernel's shortcuts is proved in Lean: when the check of an application may answer for the
same application under other variables. The proof is about the rule in a model, not about the code. It
is in [`proofs/reuse`](../proofs/reuse/README.md), which says what is left out, and Diesis checks it
with every change.

The library package has a `ProofSession`. It checks a library once and then checks new declarations on
top of it, question after question, without checking the library again. A question leaves nothing
behind, and several threads may ask at the same time. `DeclarationInfo.IsProved` says that something is a
theorem that rests on nothing but Lean's three axioms. A question is an export, or is built in C# with `Term`
and `Question`. See the [library guide](library.md).

`diesis mcp` is a server for AI agents, by the Model Context Protocol over standard input and output. Its tools check the
project, check one new file on top of what the project imports, and say what a theorem states and rests on. If it is not proved,
the open proofs below it are named, first the one that rests on no other. A check of a project now names first what most
theorems rest on, and no longer goes by the order of the files. The server's `check` keeps what the project takes from outside for the
next call. If the call asks for the second kernel, it checks everything anew, as the command does.
See the [README](commands.md#give-it-to-an-ai-agent).

A check on several threads no longer stalls on a machine that is busy with other work. The runtime's collector had
one thread for each processor, and with 32 processors in use the check of a tiny file could take more than half a
minute. It now has at most eight. Checks on one thread, and machines with up to eight processors, are as before.

Builds for Lean 4.35 and 4.36 accepted some equations that Lean refuses, and now refuse them. Two proofs of one statement are always
equal, but a recursor that computes data from a proof can compute with one of them and be stuck with the other. Lean lets both sides
compute first and compares what is left. The checker compared the arguments first, or remembered the two proofs as equal. It
now keeps apart an equality that rests on two proofs. All the equations we know hold in the type theory, and no false
statement is known to follow. Lean 4.38 has no such recursors. In builds for 4.37 the difference stays in the first kernel
(see [the design](design.md)), and the second kernel declines such files.

A file with quotients is accepted, as Lean does, whatever name the constructor of its `Eq` has. It had to be `Eq.refl` before.

Three more things are refused as Lean refuses them. Nothing false could be proved with them. Up to Lean 4.37 a file
without quotients cannot give the names `Quot.mk`, `Quot.lift` and `Quot.ind` to something of its own. In the data of an
annotation a number cannot have an exponent above 100,000. And in the first line of a file for Lean 4.38, members that
nothing uses must still be written in a way that Lean can read.

## Changes in 1.7.4

**This version repairs wrong verdicts. Please update.** Version 1.7.3 accepts some files made by hand that
Lean's own checker refuses. We know of no false statement that can be proved with one. Lean does not
write such files.

A string literal is checked by Lean 4.38's rule, in builds for that version. There it stands for its
UTF-8 bytes and no longer for its characters. The two are the same in Lean's library. In a file that
declares another `Char.ofNat` or `String.ofList` they can differ, and such a file could be accepted
although Lean refuses it. The fingerprint of a declaration with a string literal is another than
before in builds for 4.38. A byte array literal is now another term than its bytes written out, so a
recursor that has one in place of the other is refused. An inductive type is refused if a byte array
literal in one of its constructors stands for a term in which the type is nested.

A type is refused, as Lean does, if it is nested in a type with a constructor that does not begin with
its type's name. A private constructor is one. Lean refuses such a type because of the way it names its
own copies; nothing false could be proved with it.

A constructor with the name of a nested recursor of its own family (`Tree.rec_1`) is refused. It ended the
program with an internal error before.

## Changes in 1.7.3

**This version repairs wrong verdicts. Please update.** Every earlier version accepts some files that
Lean's own checker refuses. They state something that the checker derives itself and state it wrongly
or in other words. The checker used what it had derived and never what the file said, so no false
statement could be proved with them, and the verdict on Mathlib is the same as before. Lean does not
write such files. The checker now refuses:

- a constructor stated with a wrong number of fields, and from Lean 4.38 a type stated as recursive
  that is not, or the other way round;
- a recursor or one of its rules that is equal to the derived one after computing but written
  differently, or whose universe parameters have other names;
- a quotient constant written differently from Lean's, a quotient in a file without the right `Eq`,
  and another declaration under the name of a quotient constant;
- a type or constructor that uses a name below `_nested`, which Lean reserves;
- an inductive type, recursor, quotient constant or `Eq` whose universes are equal but written
  otherwise, such as `max u u` for `u`;
- a text that Lean's own reader refuses: a key twice in one object, a member left out (such as
  `levelParams` or `isUnsafe`), a blank line, a number literal with a sign or a space, a bound variable
  numbered 1048575 or higher, and from Lean 4.38 table numbers that are not consecutive.

Some files were refused although Lean accepts them, and are now accepted: names with a number of 2^63
or more, definitions with a height of 2^31 or more, and for Lean 4.35 to 4.37 numbers with an
exponent, such as `1e0`, and number literals with underscores.

Small files that share one part many times could take minutes and gigabytes. Such a file writes a
chain of `let` expressions or universes in which every step names the one before it twice, or compares
universes with many `imax`. Each shared part is now worked through once. A full check of Mathlib takes
about 0.3% more instructions for this and the other repairs.

A record of an inductive group without types was refused. It declares nothing, and like Lean the checker
now passes over it.

A projection from a value of a type with an index was refused although Lean accepts it up to 4.37, and is
now accepted for those versions. Lean 4.38 refuses it, and so does the checker.

A file with an annotation (`mdata`) inside an inductive type or a quotient constant is now left
undecided, with exit code 2. Lean looks at annotations there and this checker does not keep them. Only
`leanexport --export-mdata` writes annotations.

The size of a numeral is counted as Lean counts it, in whole words of eight bytes. Lean refuses to
compute a power whose base times the exponent takes more than 128 MB, so `2 ^ (2 ^ 24 + 1)` is now left
undecided. It was computed before.

A declaration that writes a universe like `max u u` has another fingerprint than before.

[Findings](findings.md), F-018, has the details.

## Changes in 1.7.2

This version repairs two faults. Neither makes a verdict wrong.

- A small invalid file could keep the checker busy for minutes and take gigabytes. A file states the
  type and the rules of a recursor, and they are compared with those that the checker derives. If one
  of them named a variable without a binder, the comparison did work for every number up to that of the
  variable. Such a recursor is now refused at once.
- `Whnf`, `Infer` and `IsDefEq` of a fork look at the environment as of the declaration that the fork
  checked last. If a program switched the value checker off, checked an earlier declaration and
  switched it on again, a question could be answered from a constant that comes after that
  declaration. This concerns only programs that use the kernel's own classes and do this. The command line and
  the library package do not.

The speed is unchanged.

## Changes in 1.7.1

**This version repairs wrong verdicts. Please update.** Every earlier version accepts some invalid
files, among them proofs of `False`. The Lean Kernel Arena added tests for this on 24 December 2026.
The files are made by hand. Lean does not produce such declarations from ordinary source, and the
verdict on Mathlib is the same as before.

- A constant may have the anonymous name. The checker used this name for every built-in constant
  that a file does not declare, such as `Bool.true`, `Nat.ble`, `Quot.lift` or `optParam`, and so took
  a constant with the anonymous name for the built-in. It accepted three invalid files of the Arena
  and refused a valid one.
- A file that gives the anonymous name to the universe of a recursor's motive ended with an internal
  error instead of a verdict.
- A recursor stated with the same universe parameter twice was accepted. We know of no proof of
  `False` from this.

1.7.0 could also run almost without end on a small valid file for Lean 4.38, where functions that call
several functions of the same kind are nested about twenty deep. That is repaired too. Earlier
versions and the builds for other Lean versions do not have this fault.

The speed on Mathlib is unchanged.

## Changes in 1.7.0

The native build takes 16.1% fewer instructions on full Mathlib than 1.6.0 in a local measurement
with eight workers, 105.44 in place of 125.70 billion, and 11% less time. The workers of a large
file keep what they have found for longer, related declarations are checked closer together, and most
steps of the checker became shorter. Some comparisons that never seemed to end are now short: 444
small Arena inputs together take 65% fewer instructions.

This costs memory on large files. Mathlib needs 9.0 GB in place of 6.4, and 9.5 in place of 6.8
with the NuGet tools. Those take 6% less time on Mathlib than before, 10% less on `Init` and about
the same on the first 100,000 declarations of Mathlib.
See the [release measurements](performance.md#diesis-170).

`diesis --why AXIOM EXPORT` says how theorems come to rest on an axiom, and
which unfinished proof frees the most of them. See
[Find out which proof to finish first](commands.md#find-out-which-proof-to-finish-first).

`diesis --seal NAME EXPORT` finds the proofs that fail when a definition can no longer
unfold. See [Which proofs need a definition to unfold?](commands.md#which-proofs-need-a-definition-to-unfold).

`diesis --changed EXPORT` checks an export again after an edit and leaves out what is still the same.
On Mathlib, a changed proof near the end took 3.8 s instead of 41 s. A change that a
large part of the library rests on gains nothing. See
[Check again after an edit](commands.md#check-again-after-an-edit).

`--jobs N` now also speeds up a check with `--target`, `--all-theorems`, `--allow-axioms`,
`--expect-kind`, `--expect-statement` or `--json`. All theorems of `Init` took 8 s with four threads in
place of 25 s, and the report is the same. Before, such a check ran on one thread. With a manifest or a
memory limit it still does.

A comparison that failed in one declaration can no longer be the reason to refuse a later one. The
checker keeps results from one declaration to the next, and a term that stayed stuck after such a
failure was kept too. We know of no export where this happened, and it could not make the checker
accept anything. A refusal after an earlier failure is now checked again from the start, so some
invalid files take longer to be refused.

The build for Lean 4.36 also checks exports of Lean 4.35.0, and it now treats a proof given to a
recursor as Lean 4.36 does. See [Lean versions](lean-versions.md).

A GitHub Action checks the proofs of a Lean project on every push and pull request. It marks an
unfinished proof or a new axiom at its line. See [the action](github-action.md).

The package `Diesis.Kernel` offers the checker to .NET programs. See [the library](library.md).

## Changes in 1.6.0

The native build takes 15.1% fewer instructions on full Mathlib than 1.5.0 in
a local measurement with eight workers, 126.40 in place of 148.84 billion.
Workers now go through a large file by the tree of names, so that each one
meets related declarations together and repeats less. Checking an
application, reading compiled argument types and handling universe levels
take fewer steps. The compiler of the native build also uses counts from a
training run.

The NuGet tools run on the .NET runtime. With its workers on one processor
socket, 1.6.0 took 7% less time than 1.5.0 there on Mathlib, 2% less on its first
100,000 declarations and 9% more on `Init`. Files of the size of the last two need
8 to 12% more memory. On our server with two sockets, runs spread over both took
8 to 22% longer. The notes of 1.6.0 gave only those figures.
See the [release measurements](performance.md#diesis-160).

## Changes in 1.5.0

Full Mathlib takes 12.6% fewer instructions than with 1.4.0 in a local
measurement of the native build with eight workers. Decisions by
`Decidable.decide` are now reduced with values, the end of a chain of
projections is remembered, and the reader works out once which variables a
term uses. The 480 small Arena inputs together take 56.5% fewer. Version
1.5.1 has the same checker and brings the Arena results above to the NuGet
pages.

Fewer instructions are not always less time. With `--arena-export` the first
thread does more of the early work alone, and that mode took longer than 1.4.0
on our shared machine. `--check-export` shares that work as before. One
stress test with deeply nested decisions, `magma-list-pair-n21`, now needs
about 2 GB of memory in place of 0.35 GB.
See the [release measurements](performance.md#diesis-150).

## Changes in 1.4.0

`diesis --compare OLD NEW` checks a new export and tells you which theorems of
the old one still mean the same, and which definition is to blame for the
others. See [Compare two versions of a library](commands.md#compare-two-versions-of-a-library).

The eight workers of a check no longer repeat so much of each other's work.
They share finished checks and compiled code, and each takes a longer run of
neighbouring declarations. Files with more than 100 million terms are read on
the fast path to the end. In a local measurement of the native build, full
Mathlib took 12.8% fewer instructions than with 1.3.2 and 8.9% less memory.
See the [release measurements](performance.md#diesis-140).

An impredicative proposition may now be nested in a structure, as in the
Arena's `renovation/105_NPImpTree`. Lean 4.38.0-rc1 still refuses this. Lean
has since [changed the rule](https://github.com/leanprover/lean4/pull/17366),
and Diesis follows the new one.

A constructor that uses a nested field through its container, for example by
projecting out of `b : Box T` while it defines `T`, is now rejected as in Lean.
Earlier versions accepted some such declarations.

## Changes in 1.3.2

The reader now names every term by its first copy in the file, so the checker
no longer has to find copies while it works. A declaration that repeats an
earlier one under another name is answered by the check of the same terms.
Fields read from a record are remembered, and the hottest paths of the checker
do less bookkeeping. On the first 100,000 declarations of Mathlib this uses
8.58% fewer instructions than 1.3.1 in a local measurement.

1.3.2 also finishes a valid file that made 1.3.1 run out of memory, on sums
such as `x + 2^64`. Its Arena entry runs a native build, compiled ahead of
time from the same source. The NuGet tools run on the .NET runtime.
See the [release measurements](performance.md#diesis-132).
