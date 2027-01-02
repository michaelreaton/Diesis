# Bugs found in other libraries

What the search for bugs in public .NET libraries with Diesis has found so far. Each line links to the public report, which has a small
example. We repeated each bug in the running library, in its newest version of that day, before reporting it.

So far there are 21 reports. Nine are repaired, six of them in a version that is out, and one more is confirmed. For six of the other eleven, somebody has
proposed a repair. We tried each repair that is out with the example of its report and with many other inputs, and found nothing wrong any more.

**State** says what the maintainers have answered: *open* means that nobody has confirmed the report yet, *confirmed* that a maintainer
agrees, *repaired* that the repair is in their source, *released* that a version with it is out, and *declined* that they see it as intended.
Last looked at for version 2.3.0, on 2 January 2027.

## Found in a model that Diesis wrote

An AI agent read what `diesis --model` had written in Lean about the compiled methods of the blockchain [Neo](https://github.com/neo-project/neo) and
saw what they do wrong. For the first one Diesis then found an example by itself, in the shipped library.

| Library | What happens | Reported | State |
|---|---|---|---|
| Neo | [An amount loses digits without an error when it is negative](https://github.com/neo-project/neo/issues/5014) | 27 Dec 2026 | [repaired](https://github.com/neo-project/neo/pull/5018) the same day. Somebody else had [proposed the same repair](https://github.com/neo-project/neo/pull/4746) before |
| Neo | [Asking for a Murmur hash twice gives two different ones](https://github.com/neo-project/neo/issues/5016) | 27 Dec 2026 | [repaired](https://github.com/neo-project/neo/pull/5017) the same day |

## Found by Diesis itself

We wrote down what a method should do, going by its name and parameters and before reading its code, and asked
[`diesis --propose`](first-proof.md). It answered NO with an input for which the method is wrong. .NET then gave
the same wrong answer.

| Library | What happens | Reported | State |
|---|---|---|---|
| DNTPersianUtils.Core | [The next Tuesday, or any other day, is always a Saturday](https://github.com/VahidN/DNTPersianUtils.Core/issues/120) | 27 Dec 2026 | [released](https://www.nuget.org/packages/DNTPersianUtils.Core/7.1.2) in 7.1.2 on 28 Dec |
| moment.net | [Adding five business days to a Saturday or Sunday gives a day on a weekend](https://github.com/bolorundurowb/moment.net/issues/34) | 27 Dec 2026 | open |
| DateTimeExtensions | [Rounding up moves a time that is already round](https://github.com/joaomatossilva/DateTimeExtensions/issues/296) | 27 Dec 2026 | open. A [repair](https://github.com/joaomatossilva/DateTimeExtensions/pull/300) is proposed |
| Exceptionless.DateTimeExtensions | [Rounding up moves a time that is already round](https://github.com/exceptionless/Exceptionless.DateTimeExtensions/issues/184) | 27 Dec 2026 | confirmed: marked as a bug with priority p0. A [repair](https://github.com/exceptionless/Exceptionless.DateTimeExtensions/pull/186) is proposed |
| Horseshoe.NET | [An age is one year too low on the birthday itself](https://github.com/route595/Horseshoe.NET/issues/1) | 27 Dec 2026 | open |
| Orbital7.Extensions | [The closest weekday is never found, and rounding up to a quarter of an hour can go back in time](https://github.com/orbital7/orbital7.extensions/issues/3) | 27 Dec 2026 | [released](https://www.nuget.org/packages/Orbital7.Extensions/11.0.1) in 11.0.1 on 28 Dec |
| Math.NET Numerics | [A remainder is wrong for large divisors, because a sum overflows](https://github.com/mathnet/mathnet-numerics/issues/1176) | 27 Dec 2026 | open |
| essentialMix | [The least common multiple of 1 and 6 is 1, and four more. Diesis found four of the five](https://github.com/asm2025/essentialMix/issues/9) | 27 Dec 2026 | open |

## Found on the way

These came out of the same search, by running the methods in .NET with many inputs, or by comparing two libraries with each other.
Diesis did not find them: for several of these methods it has no model.

| Library | What happens | Reported | State |
|---|---|---|---|
| NPOI | [`DAYS` is one day short across the end of daylight saving time](https://github.com/nissl-lab/npoi/issues/2076) | 27 Dec 2026 | [repaired](https://github.com/nissl-lab/npoi/pull/2077) on 29 Dec |
| ClosedXML | [`MID` returns nothing when it starts at the last character](https://github.com/ClosedXML/ClosedXML/issues/2925) | 27 Dec 2026 | open. A [repair](https://github.com/ClosedXML/ClosedXML/pull/2926) is proposed |
| NodaMoney | [Splitting an amount gives very unequal shares, and the last one can be negative](https://github.com/RemyDuijkeren/NodaMoney/issues/126) | 27 Dec 2026 | open. A [repair](https://github.com/RemyDuijkeren/NodaMoney/pull/128) is proposed |
| NodaMoney | [A currency that is not registered ends the program with a stack overflow](https://github.com/RemyDuijkeren/NodaMoney/issues/127) | 27 Dec 2026 | open |
| Math.NET Numerics | [The variance of an `int[]` overflows for ordinary values](https://github.com/mathnet/mathnet-numerics/issues/1177) | 27 Dec 2026 | open. A [repair](https://github.com/mathnet/mathnet-numerics/pull/1180) is proposed |
| Qowaiv | [An age is wrong by a year around some birthdays when a leap year is involved](https://github.com/Qowaiv/Qowaiv/issues/832) | 27 Dec 2026 | open. A [repair](https://github.com/Qowaiv/Qowaiv/pull/840) is proposed |
| EWSoftware.PDI | [Days in January before week 1 are counted as week 1](https://github.com/EWSoftware/PDI/issues/28) | 27 Dec 2026 | [released](https://github.com/EWSoftware/PDI/releases/tag/v2026.12.28.0) in 2026.12.28 the next day |
| DateTimeExtensions | [Some public holidays of Ireland, Turkey and Britain count as working days](https://github.com/joaomatossilva/DateTimeExtensions/issues/297) | 27 Dec 2026 | open. Repairs are proposed for [Turkey](https://github.com/joaomatossilva/DateTimeExtensions/pull/298) and [Ireland](https://github.com/joaomatossilva/DateTimeExtensions/pull/299) |
| DNTPersianUtils.Core | [The question for the last day of a month is always answered with no](https://github.com/VahidN/DNTPersianUtils.Core/issues/121) | 27 Dec 2026 | [released](https://www.nuget.org/packages/DNTPersianUtils.Core/7.1.2) in 7.1.2 on 28 Dec |
| BigDecimal | [Equal values have different hash codes](https://github.com/AdamWhiteHat/BigDecimal/issues/98) | 27 Dec 2026 | [released](https://www.nuget.org/packages/ExtendedNumerics.BigDecimal/3005.0.0.362) in 3005.0.0.362 on 29 Dec |
| Atc | [The last days of December are in week 53 in years that have 52](https://github.com/atc-net/atc/issues/386) | 27 Dec 2026 | [released](https://github.com/atc-net/atc/releases/tag/Atc%40v4.7.0) in 4.7.0 the same day |

## Did you find one with Diesis?

Please [name it in your report](../../README.md#credit) if you can. That is a request and not a condition.

## What this list does not say

- A NO of Diesis is about the claim that we wrote, and a claim can be wrong as well. So nothing is listed that a person or an AI agent has
  not looked at again in the running library and in its documentation.
- A library that is not listed was not shown to be free of bugs, and one that is listed is not worse than others. We looked at some
  methods of some libraries, mostly about dates, numbers and money.
