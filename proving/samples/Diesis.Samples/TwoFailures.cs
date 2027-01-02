// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;

namespace Diesis.Samples;

internal struct Corner
{
    public int X, Y;
    public Corner(int x) { X = x; Y = 1; }
    public void Move(int[] by, int i) { X += by[i]; }
    public void Put(int[] by, int i) { X = by[i]; }
    public void Step() { X++; }
    public readonly int Sum() => X + Y;
    public readonly int SumWith(int[] by, int i) => X + by[i];
}

internal interface IRests
{
    void Rest();
}

internal sealed class Chest(int count) : IRests
{
    public int Count = count, Least;
    public long Weight;
    public Corner Corner;
    public int[] Row = [1, 2];
    public int Size { get; set; }
    public int Stock { get => Count; set => Count = value; }
    public void Add(int[] by, int i) { Count += by[i]; }
    public void AddInTwoSteps(int[] by, int i) { int count = Count; Count = count + by[i]; }
    public void AddWhatItFinds(int[] by, int i) { int found = by[i]; Count += found; }
    public void AddOne() { Count++; }
    public void Set(int count) { Count = count; }
    public int Get() => Count;
    public void Rest() { }
    public int With(int[] by, int i) => Count + by[i];
}

internal sealed class Scales(double weight)
{
    public double Weight = weight;
    public void Share(double by) { Weight /= by; }
}

internal sealed class Attic(int floor)
{
    public Chest? Chest;
    public int[]? Boxes;
    public int Floor = floor;
    public int Count { get => Chest!.Count; set => Chest!.Count = value; }
}

internal class Teller
{
    public virtual int CountOf(Chest? chest) => 0;
}

internal sealed class Reader : Teller
{
    public override int CountOf(Chest? chest) => chest!.Count;
}

internal class Desk
{
    public int Take(Chest? chest, int[] by, int i) => Taken(chest, by, i);
    public virtual int Taken(Chest? chest, int[] by, int i) => 0;
}

internal sealed class TidyDesk : Desk
{
    public override int Taken(Chest? chest, int[] by, int i) => 1;
}

internal class Larder
{
    public int Take(Chest? chest, int[] by, int i) => Taken(chest, by, i);
    public virtual int Taken(Chest? chest, int[] by, int i) => 0;
}

internal sealed class BusyLarder : Larder
{
    public override int Taken(Chest? chest, int[] by, int i) => chest!.Count += by[i];
}

/// <summary>Two methods with one name. The second one cannot run in the place of the first.</summary>
internal class Stand
{
    public int Drop(Chest? chest, int[] by, int i) => Dropped(chest, by, i);
    public virtual int Dropped(Chest? chest, int[] by, int i) => 0;
    public virtual int Dropped(object? some, int[] by, int i) => ((Chest)some!).Count += by[i];
}

internal sealed class TidyStand : Stand
{
    public override int Dropped(Chest? chest, int[] by, int i) => 1;
}

/// <summary>A class of the program can stand behind a <c>Type</c>, and have its own code for a property.</summary>
internal sealed class CountingType(Type of) : TypeDelegator(of)
{
    public int Asked = 1;
    public override string? Namespace { get { Asked += 10 / Asked; return base.Namespace; } }
}

#nullable disable
/// <summary>Code without marks. The constructor shows that the field may be null.</summary>
internal sealed class OldAttic
{
    public Chest Chest;
    public int Floor;
    public OldAttic(int floor) { Floor = floor; }
}
#nullable restore

/// <summary>Its static constructor can fail. Then .NET throws a <c>TypeInitializationException</c> where the class is used first.</summary>
internal sealed class Opening
{
    public static readonly int Hour;
    public static int Changes;
    static Opening() { Hour = 9 / Environment.TickCount; }
    public static int Later() => 10;
    private readonly int _hour = 8;
    public int Sooner() => _hour;
}

/// <summary>The same for a class with an initializer. C# writes the static constructor.</summary>
internal static class Closing
{
    public static readonly int Hour = 17 / Environment.TickCount;
}

/// <summary>Two values of any enum. <c>HasFlag</c> throws when they are of two.</summary>
internal sealed class Kinds(Enum first, Enum second)
{
    public readonly Enum First = first, Second = second;
}

/// <summary>An object is null, and something behind it can fail, too. Which of the two exceptions comes is not certain: on x64, .NET may throw the one of the right side first, although C# reads the left side first.</summary>
internal static class TwoFailures
{
    private static int Sum(int a, int b) => a + b;
    private static int CountOf(Chest? chest) => chest!.Count;
    private static void SetCount(Chest? chest, int count) => chest!.Count = count;
    private static int CountOfOne(int count) { Chest? chest = count > 5 ? new Chest(count) : null; return chest!.Count; }
    private static void Put(ref int place, int value) => place = value;
    private static void Raise(ref int place, int by) => place += by;
    private static void Ignore(ref int place) { }
    private static int CountIn(Attic attic) => attic.Chest!.Count;
    private static ref int PlaceIn(Attic attic) => ref attic.Chest!.Count;
    private static int Told(Teller teller, Chest? chest) => teller.CountOf(chest);
    private static void AddIfNone(Chest? chest, int[] by, int i) { if (chest == null) chest!.Count += by[i]; }
    private static void AddToTheNext(Chest? chest, Chest? next, int[] by, int i) { bool isThere = chest != null; chest = next; if (isThere) chest!.Count += by[i]; }
    private static void AddUnlessAChest(object? some, int[] by, int i) { var chest = some as Attic; if (chest == null) ((Chest)some!).Count += by[i]; }

    public static void AddsAnElement(Attic attic, int[] by, int i) { attic.Chest!.Count += by[i]; }
    public static void AddsToAWideOne(Attic attic, int[] by, int i) { attic.Chest!.Weight += by[i]; }
    public static void AddsToAParameter(Chest? chest, int[] by, int i) { chest!.Count -= by[i]; }
    public static void SpelledOut(Attic attic, int[] by, int i) { attic.Chest!.Count = attic.Chest.Count + by[i]; }
    // The first two throw NullReferenceException as long as .NET has not optimized them, and then the other exception.
    public static void ReadsAndThenAdds(Attic attic, int[] by, int i) { int count = attic.Chest!.Count; attic.Chest.Count = count + by[i]; }
    public static void ReadsAndThenAddsAQuotient(Attic attic, int by) { int count = attic.Chest!.Count; attic.Chest.Count = count + 5 / by; }
    public static void ReadsBothAndThenAdds(Attic attic, int[] by, int i) { int count = attic.Chest!.Count; int found = by[i]; attic.Chest.Count = count + found; }
    public static void InTwoStatements(Attic attic, int[] by, int i) { Chest chest = attic.Chest!; int count = chest.Count; chest.Count = count + by[i]; }
    public static void InThreeStatements(Attic attic, int[] by, int i) { Chest chest = attic.Chest!; int count = chest.Count, found = by[i]; chest.Count = count + found; }
    public static void OnOneWay(Attic attic, int[] by, int i, bool isMore) { attic.Chest!.Count += isMore ? by[i] : 0; }
    public static void ThroughAProperty(Attic attic, int[] by, int i) { attic.Chest!.Size += by[i]; }
    public static void ThroughAWrittenProperty(Attic attic, int[] by, int i) { attic.Chest!.Stock |= by[i]; }
    public static void ThroughMethods(Attic attic, int[] by, int i) { attic.Chest!.Set(attic.Chest.Get() + by[i]); }
    public static void ThroughMethodsWithNull(Attic attic, int[] by, int i) { SetCount(attic.Chest, CountOf(attic.Chest) + by[i]); }
    public static void ThroughASum(Attic attic, int[] by, int i) { attic.Chest!.Count = Sum(attic.Chest.Count, by[i]); }
    public static void InAMethodOfTheObject(Attic attic, int[] by, int i) { attic.Chest!.Add(by, i); }
    public static void InStepsOfTheObject(Attic attic, int[] by, int i) { attic.Chest!.AddInTwoSteps(by, i); }
    public static void ThroughAStruct(Attic attic, int[] by, int i) { var corner = new Corner(); corner.X = attic.Chest!.Count; attic.Chest.Count = corner.X + by[i]; }
    public static void AddsAQuotient(Attic attic, int by) { attic.Chest!.Count += 5 / by; }
    public static void AddsWithACheck(Attic attic, int by) { attic.Chest!.Count += checked(by * 1_000_000); }
    public static void AddsALetter(Attic attic, string text, int i) { attic.Chest!.Count += text[i]; }
    public static void AddsInALoop(Attic attic, int[] by) { for (int i = 0; i < 3; i++) attic.Chest!.Count += by[i]; }
    public static int AddsAndCatches(Attic attic, int[] by, int i) { try { attic.Chest!.Count += by[i]; return 0; } catch (NullReferenceException) { return 1; } catch (IndexOutOfRangeException) { return 2; } }
    public static void WritesIntoAStruct(Attic attic, int[] by, int i) { attic.Chest!.Corner.X = by[i]; }
    public static void AddsInAStruct(Attic attic, int[] by, int i) { attic.Chest!.Corner.X += by[i]; }
    public static void MovesAStruct(Attic attic, int[] by, int i) { attic.Chest!.Corner.Move(by, i); }
    public static void PutsAStruct(Attic attic, int[] by, int i) { attic.Chest!.Corner.Put(by, i); }
    public static void ThroughAReference(Attic attic, int[] by, int i) { ref int place = ref attic.Chest!.Count; place = by[i]; }
    public static void HandsOverAPlace(Attic attic, int[] by, int i) { Put(ref attic.Chest!.Count, by[i]); }
    public static void HandsOverAPlaceToAdd(Attic attic, int[] by, int i) { Raise(ref attic.Chest!.Count, by[i]); }

    // An earlier use of the object does not make it certain.
    public static void AfterAReadOfNothing(Attic attic, int[] by, int i) { _ = attic.Chest!.Least; attic.Chest.Count += by[i]; }
    public static void AfterACallOfNothing(Attic attic, int[] by, int i) { attic.Chest!.Rest(); attic.Chest.Count += by[i]; }
    public static void AfterAReadInAMethod(Chest? chest, int[] by, int i) { _ = CountOf(chest); chest!.Count += by[i]; }

    // A question whether it is null that does not help.
    public static void AsksWhetherThereIsNone(Attic attic, int[] by, int i) { AddIfNone(attic.Chest, by, i); }
    public static void AsksBeforeItIsAnother(Chest? chest, Attic attic, int[] by, int i) { AddToTheNext(chest, attic.Chest, by, i); }
    public static void AsksWhetherItIsAnAttic(Attic attic, int[] by, int i) { AddUnlessAChest(attic.Chest, by, i); }

    // As far as is known here.
    public static void AsksFirst(Attic attic, int[] by, int i) { if (attic.Chest!.Count > 3) attic.Chest.Count += by[i]; }
    public static void HandsOverAPlaceForNothing(Attic attic) { Ignore(ref attic.Chest!.Count); }
    public static void ThroughItsOwnField(Attic attic, int[] by, int i) { attic.Floor = attic.Chest!.Count; attic.Chest.Count = attic.Floor + by[i]; }
    public static void BehindATry(Attic attic, int floor) { int count; try { count = attic.Chest!.Count; } finally { attic.Floor = floor; } attic.Chest!.Count = count; }

    // The method that is called finds the null.
    public static void AddsToWhatItsPropertyHas(Attic attic, int[] by, int i) { attic.Count += by[i]; }
    public static void ReadsInAnotherMethod(Attic attic, int[] by, int i) { int count = CountIn(attic); attic.Chest!.Count = count + by[i]; }
    public static void WritesWhereAnotherMethodSays(Attic attic, int[] by, int i) { PlaceIn(attic) = by[i]; }
    public static void AsksAnother(Attic attic, Teller teller, int[] by, int i) { attic.Chest!.Count = Told(teller, attic.Chest) + by[i]; }
    public static void AsksADelegate(Chest? chest, int[] by, int i) { Func<Chest?, int> count = static c => c!.Count; chest!.Count = count(chest) + by[i]; }
    public static void WithoutMarks(OldAttic attic, int[] by, int i) { attic.Chest.Count += by[i]; }
    public static void WritesNoneInAnotherMethod(int count, int[] by, int i) { Chest? chest = count > 5 ? new Chest(count) : null; chest!.Count = CountOfOne(count) + by[i]; }
    public static void TakesTheLimitedValue(Scales? scales, double by) { scales!.Weight = Math.Clamp(scales.Weight, 0, by); }
    public static void AddsAStaticNumber(Attic attic) { attic.Chest!.Count += Opening.Hour; }
    public static void AddsWhileAStaticNumberIsWritten(Attic attic) { int count = attic.Chest!.Count; Opening.Changes = 3; attic.Chest.Count = count + 1; }
    public static void AddsWhatIsInTheStaticPlace(Attic attic) { int count = attic.Chest!.Count; ref int changes = ref Opening.Changes; attic.Chest.Count = count + changes; }
    public static void AddsAnInitializedNumber(Attic attic) { attic.Chest!.Count += Closing.Hour; }
    public static void WritesAStaticNumberIntoAStruct(Attic attic) { attic.Chest!.Corner.X = Opening.Hour; }
    public static void WritesAStaticNumberThroughAReference(Attic attic) { ref int place = ref attic.Chest!.Count; place = Opening.Hour; }
    public static void AddsWhatAStaticMethodGives(Attic attic) { attic.Chest!.Count += Opening.Later(); }
    public static void AddsWhatANewObjectGives(Attic attic) { attic.Chest!.Count += new Opening().Sooner(); }
    public static void AsksForTheFlagOfAnyEnum(Attic attic, Kinds kinds) { if (attic.Chest == null) attic.Chest!.Corner.X = kinds.First.HasFlag(kinds.Second) ? 1 : 0; }
    public static void AddsTheLengthOfAnArrayThatIsTooLarge(Attic attic) { attic.Chest!.Count += new int[int.MaxValue].Length; }
    public static int CallsItself(int count, int by) { Chest? chest = count > 5 ? new Chest(count) : null; if (count > 0) chest!.Count = CallsItself(count - 1, by) + 10 / by; return chest!.Count; }
}

/// <summary>An object is null, and it is certain which exception comes.</summary>
internal static class OneFailure
{
    private static void Raise(ref int place, int by) => place += by;
    private static int Look(in int place) => place;
    private static int CountIn(Attic attic) => attic.Chest!.Count;
    private static void AddIfAny(Chest? chest, int[] by, int i) { if (chest != null) chest.Count += by[i]; }
    private static void AddIfItWasThere(Chest? chest, int[] by, int i) { bool isThere = chest is not null; if (isThere) chest!.Count += by[i]; }
    private static int CountOrNone(Chest? chest) => chest?.Count ?? 0;

    public static void AddsANumber(Attic attic, int by) { attic.Chest!.Count += by; }
    public static void AddsALength(Attic attic, int[] by) { attic.Chest!.Count += by.Length; }
    public static void AddsAPart(Attic attic, int by) { attic.Chest!.Count += by / 5; }
    public static void AddsWhatIsNullToo(Attic attic, Attic other) { attic.Chest!.Count += other.Chest!.Count; }
    public static void AddsToAnother(Attic attic, int[] by, int i) { attic.Chest!.Count = attic.Chest.Least + by[i]; }
    public static void AddsBefore(Attic attic, int[] by, int i) { int found = by[i]; attic.Chest!.Count += found; }
    public static void WritesAnElement(Attic attic, int[] by, int i) { attic.Chest!.Count = by[i]; }
    public static int ReadsWithAnElement(Attic attic, int[] by, int i) => attic.Chest!.Count + by[i];
    public static int ReadsInAStruct(Attic attic, int[] by, int i) => attic.Chest!.Corner.X + by[i];
    public static int LooksTwice(Attic attic, int[] by, int i) { _ = attic.Chest!.Least; return attic.Chest.Count + by[i]; }
    public static void AddsToARow(Attic attic, int[] by, int i) { attic.Boxes![0] += by[i]; }
    public static void AddsOne(Attic attic) { attic.Chest!.AddOne(); }
    public static void SetsAnElement(Attic attic, int[] by, int i) { attic.Chest!.Set(by[i]); }
    public static int ReadsInAMethod(Attic attic, int[] by, int i) => attic.Chest!.With(by, i);
    public static void AddsWhatItFinds(Attic attic, int[] by, int i) { attic.Chest!.AddWhatItFinds(by, i); }
    public static void WritesANumberIntoAStruct(Attic attic, int value) { attic.Chest!.Corner.X = value; }
    public static void AddsANumberInAStruct(Attic attic, int value) { attic.Chest!.Corner.Y += value; }
    public static void StepsAStruct(Attic attic) { attic.Chest!.Corner.Step(); }
    public static int SumOfAStruct(Attic attic) => attic.Chest!.Corner.Sum();
    public static int SumOfAStructWith(Attic attic, int[] by, int i) => attic.Chest!.Corner.SumWith(by, i);
    public static void ThroughAReference(Attic attic, int value) { ref int place = ref attic.Chest!.Count; place += value; }
    public static void HandsOverAPlace(Attic attic, int value) { Raise(ref attic.Chest!.Count, value); }
    public static int LooksAtAPlace(Attic attic) => Look(in attic.Chest!.Count);
    public static int ReadsInAnotherMethod(Attic attic, int[] by, int i) => CountIn(attic) + by[i];
    public static void AddsToItsOwn(Attic attic, int[] by, int i) { attic.Floor = CountIn(attic) + by[i]; }
    public static void AddsANumberToWhatItsPropertyHas(Attic attic, int value) { attic.Count += value; }
    public static void AfterAQuestion(Attic attic, int[] by, int i) { if (attic.Chest is { } chest) chest.Count += by[i]; }
    public static void AsksBeforeALoop(Attic attic, int[] by) { if (attic.Chest is not { } chest) return; for (int i = 0; i < by.Length; i++) chest.Count += by[i]; }
    public static void AsksATeller(Attic attic, Teller teller, int[] by, int i) { attic.Chest!.Count = teller.CountOf(attic.Chest) + by[i]; }
    public static void AfterAQuestionInAMethod(Attic attic, int[] by, int i) { AddIfAny(attic.Chest, by, i); }
    public static void AfterAnAnswerThatIsKept(Attic attic, int[] by, int i) { AddIfItWasThere(attic.Chest, by, i); }
    public static void OfNothing(int[] by, int i) { AddIfAny(null, by, i); }
    public static int ReadsAndAsks(Attic attic) => attic.Chest!.Count + CountOrNone(attic.Chest);
    public static void AsksAndWrites(Attic attic, int[] by, int i) { attic.Chest!.Count = CountOrNone(attic.Chest) + by[i]; }
    public static int ReadsTheNameOfAType(bool isThere, int[] by, int i) { Type? type = isThere ? typeof(int) : null; return type!.Name.Length + by[i]; }
    public static void WritesTheNameOfAType(Attic attic, bool isThere, int[] by, int i) { Type? type = isThere ? typeof(int) : null; attic.Chest!.Count = type!.Name.Length + by[i]; }
    public static bool AsksAType(bool isThere, int[] by, int i) { Type? type = isThere ? typeof(Corner) : null; return type!.IsValueType && by[i] > 0; }
    public static int MakesAnotherOne(Attic attic, int[] by, int i) => new Chest(attic.Chest!.Count + by[i]).Count;
    public static int ReadsWithASpan(Attic attic, int[] by, int i) { ReadOnlySpan<int> row = by; return CountIn(attic) + row[i]; }
    // For every number it ends soon, since a test runs it.
    public static int CallsItselfWithoutNull(int count, int by) => (count & 7) == 0 ? typeof(int).Name.Length : CallsItselfWithoutNull((count & 7) - 1, by) + typeof(int).Name.Length / by;
}

/// <summary>The same with numbers that have a point.</summary>
internal static class OneFailureOfReals
{
    public static void HalvesAsADouble(Attic attic) { attic.Chest!.Count = (int)(attic.Chest.Count / 2.0); }
    public static void DividesAsADouble(Attic attic, double by) { attic.Chest!.Count = (int)(attic.Chest.Count / by); }
    public static void DividesADouble(Scales? scales, double by) { scales!.Weight /= by; }
    public static void DividesByADouble(Scales? scales, Scales by) { scales!.Weight = 1 / by.Weight / scales.Weight; }
    public static void DividesInAMethod(Scales? scales, double by) { scales!.Share(-by * 2); }
    public static void TakesTheAbsoluteValue(Scales? scales, double by) { scales!.Weight = Math.Abs(scales.Weight - by); }
}

/// <summary>
/// An object is null, or it is certain that it is not, and nothing else can come before the <c>NullReferenceException</c>. All of these are right, and Diesis refuses them: it does not keep what it knows of the field of an object in a loop, which
/// objects are others than the one that is null, and what has happened first.
/// </summary>
internal static class RefusedAllTheSame
{
    public static void AddsInALoopBehindAQuestion(Attic attic, int[] by) { if (attic.Chest == null) return; for (int i = 0; i < by.Length; i++) attic.Chest.Count += by[i]; }
    public static void MakesTheNextOne(Attic attic, int[] by, int i) { attic.Chest = new Chest(1) { Least = attic.Chest!.Least + by[i] }; }
    public static int WritesAnotherFieldAndReadsIt(Attic attic, int[] by, int i) { int count = attic.Chest!.Count; attic.Chest.Least = count + by[i]; return attic.Chest.Least; }
    public static void WritesIntoOneThatIsThere(Chest? chest, Chest other, int[] by, int i) { other.Count = chest!.Count + by[i]; }
}

/// <summary>
/// Each method reads the count of an object in another method, and writes it back behind something that can fail. Where the other method asks whether there is an object, that decides whether it is certain which exception comes. <c>none</c> is null,
/// and <c>any</c> may be. Only the rule is asked about these, not the whole translator: some of them have no model for another reason.
/// </summary>
internal static class Questions
{
    public static void CertainAsks(Chest? none, int[] by, int i) { none!.Count = IfThere(none) + by[i]; }
    public static void CertainAsksOfAny(Chest? any, int[] by, int i) { any!.Count = IfThere(any) + by[i]; }
    public static void CertainKeepsTheAnswer(Chest? any, int[] by, int i) { any!.Count = IfItWasThere(any) + by[i]; }
    public static void CertainKeepsTheAnswerAboutNone(Chest? none, int[] by, int i) { none!.Count = IfItWasThere(none) + by[i]; }
    public static void CertainAsksForAType(Chest? any, int[] by, int i) { any!.Count = IfAChest(any) + by[i]; }
    public static void CertainAsksTwice(Chest? any, int[] by, int i) { any!.Count = IfThereTwice(any) + by[i]; }
    public static void CertainHasNoOtherMethod(Desk desk, Chest? none, int[] by, int i) => TakeFrom(desk, none, by, i);
    public static void CertainHasOneWithOtherTypes(Stand stand, Chest? none, int[] by, int i) => DropFrom(stand, none, by, i);

    public static void OpenHasAMethodOfADerivedClass(Larder larder, Chest? none, int[] by, int i) => TakeFrom(larder, none, by, i);
    public static void OpenReads(Chest? none, int[] by, int i) { none!.Count = Always(none) + by[i]; }
    public static void OpenAsksTheOtherWay(Chest? none, int[] by, int i) { none!.Count = IfNone(none) + by[i]; }
    public static void OpenAsksTheOtherWayOfAny(Chest? any, int[] by, int i) { any!.Count = IfNone(any) + by[i]; }
    public static void OpenKeepsTheOtherAnswer(Chest? any, int[] by, int i) { any!.Count = IfNoneWasThere(any) + by[i]; }
    public static void OpenKeepsTheOtherAnswerAboutNone(Chest? none, int[] by, int i) { none!.Count = IfNoneWasThere(none) + by[i]; }
    public static void OpenIsAnotherByThen(Chest first, Chest? none, int[] by, int i) { none!.Count = OfTheNext(first, none) + by[i]; }
    public static void OpenIsOneOfTwo(Chest first, Chest? any, int[] by, int i) { any!.Count = OfEither(any, first, i) + by[i]; }
    public static void OpenIsTheOtherOfTwo(Chest first, Chest? any, int[] by, int i) { any!.Count = OfTheOther(any, first, i) + by[i]; }
    public static void OpenAsksAboutWhatAMethodGives(Chest first, Chest? any, int[] by, int i) { any!.Count = BesideTheSame(any, first) + by[i]; }
    public static void OpenIsNoAttic(object some, Chest? none, int[] by, int i) { none!.Count = BesideNoAttic(some, none) + by[i]; }
    public static void OpenIsNoAtticOfAny(Chest? any, Chest? none, int[] by, int i) { none!.Count = BesideNoAttic(any, none) + by[i]; }
    public static void OpenHasTwoAnswers(Chest? none, int[] by, int i) { none!.Count = IfSaid(none, i > 2) + by[i]; }
    public static void OpenIsTheOneBefore(Attic attic, Chest? none, int[] by, int i) { none!.Count = OfTheOneBefore(none, attic) + by[i]; }
    public static void OpenChangesByReference(Chest first, Chest? none, int[] by, int i) { none!.Count = OfTheChanged(first, none) + by[i]; }
    public static void OpenHasATypeOfTheProgram(Attic attic, Type? none, int[] by, int i) { attic.Floor = PartsOf(none) + by[i]; }

    public static void OpenIsInAStaticFieldByThen(Chest? none, int[] by, int i) { Look(none); s_kept = none; AddToTheKept(by, i); }
    public static void CertainIsNoStaticField(Chest? none, int[] by, int i) { Look(none); AddToNone(by, i); }

    private static Chest? s_kept;
    private static void Look(Chest? chest) { _ = chest!.Least; }
    private static void AddToTheKept(int[] by, int i) { s_kept!.Count += by[i]; }
    private static void AddToNone(int[] by, int i) { by[0] += by[i]; }
    private static int PartsOf(Type? type) => type!.Namespace!.Length;
    private static int TakeFrom(Desk desk, Chest? chest, int[] by, int i) => desk.Take(chest, by, i);
    private static int TakeFrom(Larder larder, Chest? chest, int[] by, int i) => larder.Take(chest, by, i);
    private static int DropFrom(Stand stand, Chest? chest, int[] by, int i) => stand.Drop(chest, by, i);
    private static int Always(Chest? chest) => chest!.Count;
    private static int IfThere(Chest? chest) => chest != null ? chest.Count : 0;
    private static int IfThereTwice(Chest? chest) { if (chest is null) return 1; return chest != null ? chest.Count : 0; }
    private static int IfNone(Chest? chest) => chest == null ? chest!.Count : 0;
    private static int IfItWasThere(Chest? chest) { bool isThere = chest != null; return isThere ? chest!.Count : 0; }
    private static int IfNoneWasThere(Chest? chest) { bool isThere = chest != null; return isThere ? 0 : chest!.Count; }
    private static int IfAChest(object? some) => some is Chest chest ? chest.Count : 0;
    private static int OfTheNext(Chest? chest, Chest? next) { bool isThere = chest != null; chest = next; return isThere ? chest!.Count : 0; }
    private static int OfEither(Chest? chest, Chest? other, int i) { Chest? one = i > 0 ? chest : other; return one != null ? chest!.Count : 0; }
    private static int OfTheOther(Chest? chest, Chest? other, int i) { Chest? one = i > 0 ? other : chest; return one != null ? chest!.Count : 0; }
    private static int BesideTheSame(Chest? chest, Chest? other) => FirstOf(other, chest) != null ? chest!.Count : 0;
    private static int BesideNoAttic(object? some, Chest? chest) { var attic = some as Attic; return attic == null && some != null ? chest!.Count : 0; }
    private static int IfSaid(Chest? chest, bool isMore) { bool reads = false; if (isMore) reads = true; return reads ? chest!.Count : 0; }
    private static int OfTheChanged(Chest? chest, Chest? next) { Chest? one = chest; Change(ref one, next); return chest != null ? one!.Count : 0; }
    private static int OfTheOneBefore(Chest? chest, Attic attic)
    {
        attic.Chest = chest;
        Chest? before = null;
        for (int i = 0; i < 3; i++)
        {
            Chest? now = attic.Chest;
            if (now != null && i > 0) return before!.Count;
            before = now;
            attic.Chest = new Chest(1);
        }
        return 0;
    }

    private static Chest? FirstOf(Chest? chest, Chest? other) => chest;
    private static void Change(ref Chest? chest, Chest? to) => chest = to;
}
