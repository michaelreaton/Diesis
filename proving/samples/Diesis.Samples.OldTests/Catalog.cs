// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading.Tasks;

namespace Diesis.Samples.OldTests;

/// <summary>The old tests as a claim names them.</summary>
internal static class Catalog
{
    public static Action<string> Of(string name, Func<int, int> given) => name switch
    {
        nameof(OldTests.Sign) => static _ => OldTests.Sign(),
        nameof(OldTests.SignThroughHelpers) => static _ => OldTests.SignThroughHelpers(),
        nameof(OldTests.SignAndMidpoint) => static _ => OldTests.SignAndMidpoint(),
        nameof(OldTests.SignAndFail) => static _ => OldTests.SignAndFail(),
        nameof(OldTests.SignThroughATypeParameter) => static _ => OldTests.SignThroughATypeParameter(),
        nameof(OldTests.SignThroughAnInheritedMethod) => static _ => OldTests.SignThroughAnInheritedMethod(),
        nameof(OldTests.SignThroughATypeOfTheProject) => static _ => OldTests.SignThroughATypeOfTheProject(),
        nameof(OldTests.SignThroughAnInterfaceBelow) => static _ => OldTests.SignThroughAnInterfaceBelow(),
        nameof(OldTests.SignThroughAnObjectWithAnInterfaceBelow) => static _ => OldTests.SignThroughAnObjectWithAnInterfaceBelow(),
        nameof(OldTests.SignAndAValueOfAType) => static _ => OldTests.SignAndAValueOfAType(),
        nameof(OldTests.SignAndEqualRecords) => static _ => OldTests.SignAndEqualRecords(),
        nameof(OldTests.SignAndTwoRecords) => static _ => OldTests.SignAndTwoRecords(),
        nameof(OldTests.SignAndTwoRecordsOfAType) => static _ => OldTests.SignAndTwoRecordsOfAType(),
        nameof(OldTests.SignAndAWrittenProperty) => static _ => OldTests.SignAndAWrittenProperty(),
        nameof(OldTests.SignAndAPropertyOfAnotherType) => static _ => OldTests.SignAndAPropertyOfAnotherType(),
        nameof(OldTests.SignAndTwoValuesOfAnotherType) => static _ => OldTests.SignAndTwoValuesOfAnotherType(),
        nameof(OldTests.SignAndHiddenProperties) => static _ => OldTests.SignAndHiddenProperties(),
        nameof(OldTests.PaymentsAdd) => static _ => OldTests.PaymentsAdd(),
        nameof(OldTests.Copied) => static _ => OldTests.Copied(),
        nameof(OldTests.InLambda) => static _ => OldTests.InLambda(),
        nameof(OldTests.AsDelegate) => static _ => OldTests.AsDelegate(),
        nameof(OldTests.Later) => static _ => OldTests.Later().GetAwaiter().GetResult(),
        // Nobody waits for these. C# has a warning only where it calls an async method of the same project, and does not use what that gives back.
        "LaterThrownAway" => static reason => { _ = OldTests.Later(); },
        "LaterThrownAwayAsValue" => static reason => { _ = OldTests.LaterAsValue; },
        "LaterThrownAwayWithNumber" => static _ => OldTests.LaterWithNumber(),
        "LaterThrownAwayOfAny" => static _ => Task.Run(static () => OldTests.LaterWithNumber()),
        "LaterKept" => static _ =>
        {
            Task later = OldTests.LaterWithNumber();
        },
        "LaterOfDelegate" => static _ => Kept.Later(),
        "LaterInVoid" => static async _ => await OldTests.Later(),
        nameof(OldTests.OverloadsProved) => static _ => OldTests.OverloadsProved(),
        nameof(OldTests.OverloadOfChar) => static _ => OldTests.OverloadOfChar(),
        nameof(OldTests.OverloadOfUint) => static _ => OldTests.OverloadOfUint(),
        nameof(OldTests.OverloadOfLong) => static _ => OldTests.OverloadOfLong(),
        nameof(OldTests.OverloadOfOtherRange) => static _ => OldTests.OverloadOfOtherRange(),
        nameof(OldTests.EitherOfInt) => static _ => OldTests.EitherOfInt(),
        nameof(OldTests.EitherOfLong) => static _ => OldTests.EitherOfLong(),
        nameof(OldTests.EitherThroughHelper) => static _ => OldTests.EitherThroughHelper(),
        nameof(OldTests.SignAndLoadedFirst) => static _ => OldTests.SignAndLoadedFirst(),
        nameof(OldTests.SignAndFile) => static _ => OldTests.SignAndFile(),
        nameof(OldTests.SignAndUsual) => static _ => OldTests.SignAndUsual(),
        nameof(OldTests.SignAndBytes) => static _ => OldTests.SignAndBytes(),
        nameof(OldTests.SignAndOtherBuild) => static _ => OldTests.SignAndOtherBuild(),
        nameof(OldTests.SignAndName) => static _ => OldTests.SignAndName(),
        nameof(OldTests.SignAndExpression) => static _ => OldTests.SignAndExpression(),
        nameof(OldTests.SignAndHandle) => static _ => OldTests.SignAndHandle(),
        nameof(OldTests.SignAndProcess) => static _ => OldTests.SignAndProcess(),
        nameof(OldTests.SignAndConverter) => static _ => OldTests.SignAndConverter(),
#if NET11_0_OR_GREATER
        nameof(OldTests.SignAndRun) => static _ => OldTests.SignAndRun(),
        nameof(OldTests.SignAndForget) => static _ => OldTests.SignAndForget(),
#endif
        nameof(OldTests.SignAndOwnProcess) => static _ => OldTests.SignAndOwnProcess(),
        nameof(OldTests.SignAndNative) => static _ => OldTests.SignAndNative(),
        nameof(OldTests.SignAndHiddenNative) => static _ => OldTests.SignAndHiddenNative(),
        nameof(OldTests.SignAndFinalizer) => static _ => OldTests.SignAndFinalizer(),
        nameof(OldTests.SignAndNotWaited) => static _ => OldTests.SignAndNotWaited(),
        nameof(OldTests.SignAndExit) => static _ => OldTests.SignAndExit(),
        nameof(OldTests.Endless) => static _ => OldTests.Endless(),
        nameof(OldTests.SignWhileOthersRun) => static _ => OldTests.SignWhileOthersRun(),
        nameof(OldTests.Iterated) => static _ => OldTests.Iterated(),
        nameof(OldTests.InLocalType) => static _ => OldTests.InLocalType(),
        nameof(OldTests.InStaticConstructor) => static _ => OldTests.InStaticConstructor(),
        nameof(OldTests.InGenericType) => static _ => OldTests.InGenericType(),
        nameof(OldTests.ThroughInterface) => static _ => OldTests.ThroughInterface(),
        nameof(OldTests.ThroughUnknownObject) => static _ => OldTests.ThroughUnknownObject(null!),
        nameof(OldTests.ThroughBaseType) => static _ => OldTests.ThroughBaseType(),
        nameof(OldTests.SignAndHidden) => static _ => OldTests.SignAndHidden(),
        nameof(OldTests.SignOfGiven) => _ => OldTests.SignOfGiven(given(3)),
        nameof(OldTests.Fields) => static _ => OldTests.Fields(),
        nameof(OldTests.GenericCode) => static _ => OldTests.GenericCode(),
        nameof(OldTests.GivenDelegate) => _ => OldTests.GivenDelegate(given),
        nameof(OldTests.Reflected) => static _ => OldTests.Reflected(),
        nameof(OldTests.WithObjectOfTheClass) => static _ => new OldTests().WithObjectOfTheClass(),
        nameof(OldTests.Nothing) => static _ => OldTests.Nothing(),
        nameof(SignOfAnObject) => new SignOfAnObject().IsBelowZero,
        nameof(SignAfterMidpoint) => new SignAfterMidpoint().IsBelowZero,
        nameof(SignAfterHidden) => new SignAfterHidden().IsBelowZero,
        nameof(SignOfGivenObject) => new SignOfGivenObject { Also = "Midpoint" }.IsBelowZero,
        "SignOfFreshObject" => new SignOfGivenObject().IsBelowZero,
        nameof(SignOfGivenTime) => new SignOfGivenTime { Time = new DateTime(5) }.IsBelowZero,
        "SignOfFreshTime" => new SignOfGivenTime().IsBelowZero,
        nameof(SignOfGivenList) => new SignOfGivenList().IsBelowZero,
        nameof(SignForIntegers) => new SignForIntegers().IsBelowZero,
        _ => TestClasses.Of(name),
    };
}
