# How much C# Diesis can read

Before Diesis can prove anything about a method, it needs a *model* of it: what the compiled code does, written in Lean. Our goal is a model for
all C# code that has a definite meaning. This page says how far we are. We count again for each release.

<!-- the count: written by proving/scripts/count-models.py -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../docs/images/progress-dark.svg">
  <img alt="Methods with a model, of 202,185 in 99 public .NET libraries. Version 2.0.0: 30,648, 15 %. Version 2.1.1: 39,636, 20 %. Version 2.2.0: 47,873, 24 %. Version 2.3.0: 48,030, 24 %." src="../../docs/images/progress-light.svg" width="816">
</picture>

| Version | Date | Methods with a model | Of all 202,185 | Without the generic ones |
|---|---|---:|---:|---:|
| 2.0.0 | 26 December 2026 | 30,648 | 15.2 % | 19.0 % |
| 2.1.0 | 27 December 2026 | 39,682 | 19.6 % | 24.6 % |
| 2.1.1 | 28 December 2026 | 39,636 | 19.6 % | 24.5 % |
| 2.2.0 | 31 December 2026 | 47,873 | 23.7 % | 29.6 % |
| 2.3.0 | 1 January 2027 | 48,030 | 23.8 % | 29.7 % |

Last counted for version 2.3.0, on 1 January 2027.

- 40,675 of the methods are generic: they or their type have a type parameter, as `Max<T>` has. Diesis reads these for one concrete type at a time, such as `Max<int>`, and
  the count asks for none. They count as not read, and the last column leaves them out.
- 3,082 of the 48,030 have a model under a condition that Diesis names, such as that two arrays are not the same one.
<!-- end of the count -->

- From version 2.3.0 on, we count each library with what it needs beside it; counted as before, 2.3.0 has 47,844 models, 29 fewer than 2.2.0.
- Versions 2.1.1 and 2.3.0 lost models that the ones before them had. Those [did not say what .NET does](../../docs/changes.md#changes-in-211), or
  [could not be known to say it](../../docs/changes.md#changes-in-230). A smaller number is better than a wrong model, and that will happen again. Of the 29, 19 have their
  model back, because the library with the type that they use now lies beside theirs.
- **A model is not a proof.** It is what a proof can be about.

## What works, and what is next

| | Has a model | Not yet |
|---|---|---|
| **Numbers** | Integers of every size, `BigInteger`, `decimal`, enums and flags, counts of bits. Of `double`, which calculations are made | [Division and remainder of decimals](https://github.com/michaelreaton/Diesis/issues/141), how near a `double` is to the exact result |
| **Texts** | `string` and its characters, much of what looks for ASCII, names in a path | [Numbers written into a text](https://github.com/michaelreaton/Diesis/issues/143), whatever depends on the culture |
| **Memory** | `Span<T>`, `Memory<T>`, `stackalloc`, `BinaryPrimitives` | [Writing through a part of an array](https://github.com/michaelreaton/Diesis/issues/250), [a span as a field](https://github.com/michaelreaton/Diesis/issues/150), pointers |
| **Collections** | Arrays, `List<T>`, LINQ over both, a dictionary that is written to by key | [More of LINQ](https://github.com/michaelreaton/Diesis/issues/142), [`int[,]`](https://github.com/michaelreaton/Diesis/issues/126) |
| **Types** | Classes, structs, records, generic types for a concrete type, interfaces in generic code | An interface or a delegate where only the running program knows which method it is |
| **The way through** | Loops, recursion, `try` with `catch`, `when` and `finally`, your own exceptions | [Two methods that call each other](https://github.com/michaelreaton/Diesis/issues/145), `async`, several threads |

[Compiled code and its models](compiled-code.md) has the exact borders. It describes the code on `main`, so some of it is in no version yet.

We work on two larger steps:

- **[A model for a method that calls something unknown](https://github.com/michaelreaton/Diesis/issues/208).** Today one call that Diesis cannot
  read stops the whole method. A model could say instead that any answer may come back, and a proof would have to hold for all of them.
- **[A model for every method of Diesis's own kernel](https://github.com/michaelreaton/Diesis/issues/255).** It is C# as well, written for speed, and
  the hardest that we know. We want to prove one day that it never accepts a proof of `False`. [More on that](#our-own-kernel) is below.

And because the step from compiled code to Lean is [tested and not proved](compiled-code.md#what-you-trust), we also want to
[prove it](https://github.com/michaelreaton/Diesis/issues/199), method by method.

## Our own kernel

<!-- our own kernel: written by proving/scripts/count-models.py -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../docs/images/kernel-dark.svg">
  <img alt="Of the 2,632 methods of Diesis's own kernel, 536 have a model in Lean, 20 %, and 7 have a proof about their answers." src="../../docs/images/kernel-light.svg" width="816">
</picture>

| | Methods | Counted on |
|---|---:|---|
| `Diesis.Core`, all methods that a person wrote | 2,632 | 1 January 2027 |
| Have a model | 536 | 1 January 2027 |
| Have a proof about their answers | 7 | 31 December 2026 |

The count is for the kernel of version 2.3.0, built for Lean 4.38.0-rc1. 26 of the 536 have a model under a condition. The seven are in
[four proofs about Diesis itself](../kernel/README.md).
<!-- end of our own kernel -->

It takes three steps to the goal, and the first one is not done: a model of every method, a statement of what the kernel as a whole must never
do, and its proof.

## What stops the other methods

<!-- what stops them: written by proving/scripts/count-models.py -->
The first thing that Diesis met and cannot read, for the 113,480 methods that are not generic and have no model. Many of them hold more than one
such thing, so a step that removes one reason gives fewer models than the number beside it.

| Reason | Methods |
|---|---:|
| Which method runs is not known before the program runs: interfaces, virtual methods, delegates | 26,694 |
| An array or object that is changed and that more than one place can reach | 21,164 |
| Static fields, and constructors whose class Diesis cannot read | 20,400 |
| Direct work with memory: pointers, layouts, instructions of the processor | 18,245 |
| What only the running program knows about a type | 10,708 |
| A reference that may be null where nothing says so | 8,018 |
| No code to read, because it is not C# or in an assembly that was missing | 2,353 |
| Other reasons | 5,898 |
<!-- end of what stops them -->

## How we count

`diesis --model` is asked for each method of these 99 libraries that has code and that a person wrote, not the compiler. It counts when there is a
model. Beside each library lies what it needs, in the versions that NuGet chooses. [The list](../libraries.json) has every file with its source and
its SHA-256, and `python3 proving/scripts/count-models.py --again` counts again on your machine.

We chose the libraries for the kinds of code in them: calculations, dates, texts, packing, parsers, crypto, games, blockchains, and parts of .NET itself.
It is no random choice, and your own code will have another share.

Having a model says nothing about whether it is right. So where we can make the inputs, we also run a method in .NET and in its model, and compare.

<!-- the runs beside .NET: written by proving/scripts/count-models.py -->
In the last such run these were 36,458 methods of 85 of the libraries, with 2,351,014 inputs, and no answer was different. That run was made with
version 2.3.0 on .NET 11. On .NET 10 it was 36,440 methods with 2,345,782 inputs, and no difference either. [`Diesis.Proving.Agreement`](../Diesis.Proving.Agreement) makes such runs.
<!-- end of the runs beside .NET -->

<!-- the libraries: written by proving/scripts/count-models.py -->
<details>
<summary><b>All 99 libraries</b></summary>
<br>

The share is of the methods that are not generic.

| Library | Version | Methods | With a model | Generic | Share |
|---|---|---:|---:|---:|---:|
| FluentDateTime | 3.0.0 | 264 | 236 | 0 | 89 % |
| C5 | 3.0.0 | 1,818 | 34 | 1,775 | 79 % |
| ByteSize | 2.1.2 | 77 | 60 | 0 | 78 % |
| BitFaster.Caching | 2.6.1 | 1,120 | 76 | 1,003 | 65 % |
| IdGen | 3.0.7 | 81 | 52 | 0 | 64 % |
| MurmurHash | 1.0.3 | 85 | 51 | 1 | 61 % |
| ScottPlot | 5.1.59 | 5,826 | 3,358 | 274 | 60 % |
| S2Geometry | 1.0.3 | 779 | 426 | 74 | 60 % |
| OpenTK.Mathematics | 4.9.4 | 3,764 | 2,260 | 1 | 60 % |
| SharpDX.Mathematics | 4.2.0 | 1,857 | 977 | 0 | 53 % |
| LanguageExt.Core | 4.4.9 | 20,208 | 1,393 | 17,531 | 52 % |
| Fractions | 8.3.2 | 198 | 103 | 0 | 52 % |
| Spectre.Console | 0.57.2 | 1,907 | 811 | 293 | 50 % |
| NAudio.Core | 3.4.0 | 1,669 | 801 | 28 | 49 % |
| PublicHoliday | 4.2.0 | 1,425 | 688 | 2 | 48 % |
| MonoGame.Framework | 3.8.6.1 | 4,404 | 1,772 | 194 | 42 % |
| ICSharpCode.SharpZipLib | 1.4.2 | 1,385 | 575 | 10 | 42 % |
| CommunityToolkit.HighPerformance | 8.4.2 | 714 | 63 | 560 | 41 % |
| Nethermind.Evm.Precompiles | 2.3.0 | 246 | 99 | 3 | 41 % |
| HdrHistogram | 2.5.0 | 343 | 138 | 1 | 40 % |
| HashDepot | 3.2.0 | 53 | 21 | 0 | 40 % |
| NodaTime | 3.3.7 | 2,144 | 781 | 147 | 39 % |
| zxing | 0.16.11 | 1,976 | 742 | 37 | 38 % |
| ExcelNumberFormat | 1.2.0 | 108 | 41 | 0 | 38 % |
| QRCoder | 1.10.0 | 466 | 174 | 4 | 38 % |
| Neo.Json | 3.11.6 | 124 | 44 | 6 | 37 % |
| Itenso.TimePeriod | 2.1.6 | 1,298 | 454 | 63 | 37 % |
| Silk.NET.Maths | 2.23.0 | 1,308 | 13 | 1,271 | 35 % |
| MathNet.Numerics | 5.0.0 | 7,548 | 2,155 | 1,369 | 35 % |
| Snappier | 1.3.3 | 209 | 67 | 15 | 35 % |
| RoaringBitmap | 0.0.9 | 113 | 38 | 0 | 34 % |
| Markdig | 1.8.0 | 1,575 | 469 | 174 | 33 % |
| NetTopologySuite | 2.6.0 | 7,115 | 2,235 | 375 | 33 % |
| Nethermind.Evm | 2.3.0 | 3,412 | 639 | 1,456 | 33 % |
| Nethermind.Int256 | 2.3.0 | 883 | 278 | 29 | 33 % |
| BouncyCastle.Cryptography | 2.7.0 | 23,860 | 7,340 | 228 | 31 % |
| Humanizer | 3.0.10 | 2,369 | 718 | 48 | 31 % |
| Nethermind.Core | 2.3.0 | 3,519 | 785 | 819 | 29 % |
| System.Net.Primitives | .NET 10.0.16 | 470 | 130 | 20 | 29 % |
| SharpCompress | 0.50.12 | 6,260 | 1,744 | 204 | 29 % |
| protobuf-net.Core | 3.4.68 | 1,791 | 347 | 580 | 29 % |
| FuzzySharp | 2.0.2 | 169 | 28 | 70 | 28 % |
| Nethermind.Specs | 2.3.0 | 580 | 159 | 16 | 28 % |
| SimpleBase | 5.6.4 | 267 | 71 | 13 | 28 % |
| Cronos | 0.13.0 | 135 | 37 | 0 | 27 % |
| Google.Protobuf | 3.37.1 | 3,257 | 783 | 361 | 27 % |
| MongoDB.Bson | 3.14.2 | 4,200 | 898 | 772 | 26 % |
| IPAddressRange | 6.3.0 | 84 | 22 | 0 | 26 % |
| Terminal.Gui | 2.6.0 | 6,325 | 1,506 | 529 | 26 % |
| OxyPlot | 2.2.1 | 1,606 | 383 | 115 | 26 % |
| CsvHelper | 34.1.0 | 865 | 158 | 244 | 25 % |
| Neo.VM | 3.11.5 | 547 | 136 | 10 | 25 % |
| Polly.Core | 8.9.1 | 502 | 58 | 268 | 25 % |
| System.Private.Uri | .NET 10.0.16 | 342 | 80 | 14 | 24 % |
| NewId | 4.0.1 | 99 | 24 | 0 | 24 % |
| DateTimeExtensions | 6.0.3 | 682 | 163 | 5 | 24 % |
| MessagePack | 4.1.2 | 2,476 | 174 | 1,731 | 23 % |
| NodaMoney | 2.11.0 | 454 | 105 | 2 | 23 % |
| Microsoft.Extensions.Primitives | 5.0.1 | 183 | 40 | 10 | 23 % |
| Open.Numeric.Primes | 4.0.4 | 192 | 36 | 34 | 23 % |
| Nethermind.Serialization.Rlp | 2.3.0 | 1,067 | 193 | 218 | 23 % |
| NCrontab | 3.4.0 | 55 | 10 | 10 | 22 % |
| Nethermind.Trie | 2.3.0 | 1,291 | 269 | 57 | 22 % |
| Semver | 3.0.0 | 286 | 59 | 6 | 21 % |
| System.Collections | .NET 10.0.16 | 725 | 12 | 667 | 21 % |
| Akka | 1.5.76 | 4,324 | 722 | 734 | 20 % |
| Ulid | 2.0.1 | 67 | 13 | 2 | 20 % |
| DotNetty.Common | 0.7.6 | 1,042 | 163 | 204 | 19 % |
| Crc32.NET | 2.1.0 | 63 | 12 | 0 | 19 % |
| Nethermind.Consensus | 2.3.0 | 2,249 | 402 | 127 | 19 % |
| Quartz | 4.10.1 | 7,262 | 1,280 | 451 | 19 % |
| Enums.NET | 5.0.0 | 967 | 68 | 602 | 19 % |
| Nethermind.Blockchain | 2.3.0 | 2,531 | 442 | 121 | 18 % |
| NumSharp | 0.81.0 | 21,335 | 3,473 | 2,135 | 18 % |
| ClosedXML | 0.105.1 | 6,432 | 1,099 | 310 | 18 % |
| Neo.Extensions | 3.11.6 | 103 | 16 | 13 | 18 % |
| Ical.Net | 5.2.4 | 1,182 | 175 | 120 | 16 % |
| K4os.Compression.LZ4 | 1.3.10 | 350 | 56 | 8 | 16 % |
| Neo | 3.11.6 | 2,207 | 345 | 96 | 16 % |
| System.Text.Json | .NET 10.0.16 | 3,411 | 456 | 616 | 16 % |
| Nerdbank.Streams | 2.14.416 | 883 | 130 | 79 | 16 % |
| ExtendedNumerics.BigDecimal | 3004.0.1.330 | 193 | 31 | 0 | 16 % |
| Nethermind.TxPool | 2.3.0 | 1,156 | 135 | 301 | 16 % |
| Nethermind.Crypto | 2.3.0 | 237 | 36 | 5 | 16 % |
| Hashids.net | 1.7.0 | 38 | 5 | 3 | 14 % |
| System.Formats.Cbor | .NET 10.0.16 | 271 | 37 | 6 | 14 % |
| Nethermind.Serialization.Json | 2.3.0 | 422 | 53 | 41 | 14 % |
| System.Net.IPNetwork | 5.0.2 | 230 | 30 | 0 | 13 % |
| Nethermind.State | 2.3.0 | 1,327 | 160 | 64 | 13 % |
| K4os.Hash.xxHash | 1.0.8 | 62 | 7 | 0 | 11 % |
| Neo.IO | 3.11.6 | 98 | 3 | 69 | 10 % |
| Sqids | 3.2.1 | 45 | 4 | 0 | 9 % |
| ZstdSharp | 0.9.1 | 1,254 | 72 | 11 | 6 % |
| MoreLinq | 4.4.0 | 787 | 3 | 716 | 4 % |
| TimeZoneConverter | 8.0.1 | 59 | 2 | 0 | 3 % |
| Neo.Cryptography.BLS12_381 | 3.9.0 | 326 | 8 | 5 | 2 % |
| Combinatorics | 2.0.0 | 55 | 0 | 50 | 0 % |
| Masuit.Tools.Core | 2026.4.8 | 47 | 0 | 39 | 0 % |
| Polly.Contrib.WaitAndRetry | 1.1.1 | 10 | 0 | 0 | 0 % |

</details>
<!-- end of the libraries -->
