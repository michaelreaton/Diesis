#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# Runs `diesis --propose` with Lean, from old tests to checked proofs, and says what is not as it should be:
#
#   dotnet build proving/Diesis.Proving.Tests/Diesis.Proving.Tests.csproj -c Release
#   bash proving/scripts/propose.sh [FOLDER WITH Diesis.Proving.dll AND Diesis.Proving.Tests.dll]
#
# It needs elan. A false claim must never come out as proved, and what is said to be proved has to pass both kernels.
# The claims are in groups, each with a folder of its own, and four groups run at the same time.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export bin="${1:-$here/Diesis.Proving.Tests/bin/Release/net11.0}"
work="$(mktemp -d)"
export work
trap 'rm -rf -- "$work"' EXIT

try() { # WANTED ARGUMENTS...   a name that begins with a dot is one of the class Proposed
    local wanted="$1" said; shift
    set -- "${@/#./Proposed.}"
    said="$(dotnet "$bin/Diesis.Proving.dll" --propose "$bin/Diesis.Proving.Tests.dll" "${@/#Proposed/Diesis.Proving.Tests.Proposed}" --out "$work/$group/Proofs" 2>&1)" || true
    if grep -q "^  $wanted" <<< "$said"; then echo "ok: $wanted $*"; else echo "WRONG, wanted $wanted: $*"; echo "$said"; bad=1; fi
}

group() ( # NAME
    set -uo pipefail
    group="$1" bad=0 theorems=()
    mkdir -p "$work/$group"
    # The library is built once, by the first group.
    if [[ -d "$work/library" ]]; then cp -r "$work/library" "$work/$group/Proofs"; fi
    case "$group" in
        lambdas)
            try PROVED .OldRoundtrip
            try PROVED .Zigzag .Unzigzag --claim back
            try PROVED .Up8 .Up8Simple
            theorems=(OldRoundtrip_holds Zigzag_and_back Up8_same_as_Up8Simple)
            ;;
        limits)
            try PROVED .HasRoom --given '0 <= used <= capacity'
            try PROVED .Share --given '0 <= part <= whole && 1 <= whole'
            theorems=(HasRoom_holds Share_holds)
            ;;
        money)
            for name in TwiceIsOnce TwiceIsOnceAwayFromZero HalfACentAtMost HalfACentAtMostAwayFromZero LessThanACent; do try PROVED "ProposedMoney.$name"; theorems+=("${name}_holds"); done
            for name in LessThanHalfACent HalfACentAtMostToZero InTwoSteps PartsAddUp; do try NO "ProposedMoney.$name"; done
            ;;
        spans)
            try PROVED ProposedSpans.RunningTotal --claim first-part
            try NO ProposedSpans.TotalOfAll --claim first-part
            try NO ProposedSpans.ASpanKeepsWhatWasThere
            for name in AWriteIntoAPartIsInTheArray ANumberInTheMiddleIsReadBack; do try PROVED "ProposedSpans.$name"; done
            for name in AWriteIntoAPartIsBehindIt ANumberInTheMiddleIsReadBackwards; do try NO "ProposedSpans.$name"; done
            theorems=(RunningTotal_of_first_part AWriteIntoAPartIsInTheArray_holds ANumberInTheMiddleIsReadBack_holds)
            ;;
        questions)
            try PROVED .OldEveryNumber
            try PROVED .OldDraws
            try PROVED .OldTank
            theorems=(OldEveryNumber_holds OldDraws_holds OldTank_holds)
            ;;
        running)
            try PROVED ProposedLoops.RunningTotal --claim first-part
            try PROVED ProposedLoops.Differences --claim first-part
            try PROVED ProposedLoops.Records --claim first-part
            theorems=(RunningTotal_of_first_part Differences_of_first_part Records_of_first_part)
            ;;
        windows)
            try PROVED ProposedLoops.Windows --claim first-part
            try PROVED ProposedLoops.MeansOfMeans --claim first-part
            try PROVED ProposedLoops.Gains --claim first-part
            try PROVED ProposedLoops.ShareOfHighValues --claim first-part
            theorems=(ShareOfHighValues_of_first_part Windows_of_first_part MeansOfMeans_of_first_part Gains_of_first_part)
            ;;
        twice)
            try PROVED ProposedLoops.Windows ProposedLoopsAgain.Windows --claim same
            try PROVED ProposedLoops.MovingSum ProposedLoopsAgain.MovingSum --claim same
            try PROVED ProposedLoopsAgain.HalvingSteps ProposedLoopsAgain.HalvingStepsWithBits --claim same
            theorems=(Windows_same_as_Windows MovingSum_same_as_MovingSum HalvingSteps_same_as_HalvingStepsWithBits)
            ;;
        itself)
            try PROVED .Gcd .GcdByLoop --claim same
            try PROVED .GcdByLoop .Gcd --claim same
            try PROVED .Gcd .GcdTurned --claim same
            try PROVED .QuotientOrZero .QuotientOrZeroAsked --claim same
            try PROVED .SamePair .SamePairAsked --claim same
            # True, but the call is not the last thing that the method does.
            try OPEN .SumTo .SumToAtOnce --claim same
            theorems=(Gcd_same_as_GcdByLoop GcdByLoop_same_as_Gcd Gcd_same_as_GcdTurned QuotientOrZero_same_as_QuotientOrZeroAsked SamePair_same_as_SamePairAsked)
            ;;
        queries)
            for name in Added AddedPositive HasNegative AllBelow CountAbove Largest Mean SumOfSome HowManyAfter UntilNegative LastOne LastAbove OnlyOne Different InOrder SomeInOrder LastFirst; do
                try PROVED "ProposedQueries.$name" "ProposedQueriesAgain.$name" --claim same
                theorems+=("${name}_same_as_$name")
            done
            ;;
        texts)
            try PROVED ProposedTexts.Sum ProposedTexts.SumTurned
            try PROVED ProposedTexts.Parts ProposedTexts.PartsByIf
            # That IndexOf gives -1 or a place takes a statement about a search through a text of any length.
            try OPEN ProposedTexts.HasAt ProposedTexts.HasAtByIndex --claim same
            for name in HasParts ACommentHasTwoSlashes ASourceIsNotEmpty EqualBothWays EqualHaveOneLength EmptyIsNullOrEmpty CapitalOnce; do try PROVED "ProposedTexts.$name"; done
            theorems=(Sum_same_as_SumTurned Parts_same_as_PartsByIf HasParts_holds ACommentHasTwoSlashes_holds ASourceIsNotEmpty_holds EqualBothWays_holds EqualHaveOneLength_holds EmptyIsNullOrEmpty_holds CapitalOnce_holds)
            ;;
        anycase)
            # StringComparison.OrdinalIgnoreCase, with texts of the code and with any two.
            for name in AFileInCapitalsIsAPdf APdfEndsInTheseFour ASchemeIsOneOfTwo YesHasThreeLetters EqualIsEqualInAnyCase EqualInAnyCaseBothWays EqualInAnyCaseHaveOneLength ComparedAsEqualIsEqualInAnyCase TheWaysSayTheSame TheSpansSayTheSame NullIsBeforeEveryText EveryTextIsAfterNull; do
                try PROVED "ProposedInAnyCase.$name"
                theorems+=("${name}_holds")
            done
            # Of the number that Compare gives for null, .NET promises the sign only.
            try OPEN ProposedInAnyCase.NullGivesMinusOne
            try PROVED ProposedInAnyCase.Rate ProposedInAnyCase.RateBySwitch --claim same
            theorems+=(Rate_same_as_RateBySwitch)
            ;;
        inorder)
            # StringComparison.Ordinal: which of two texts comes first, by the numbers of their characters.
            for name in NoneComesFirstWhenTheyAreEqual OnlyOneComesFirst SpansAreEqualWhenNoneComesFirst NeitherBeforeNorBehindItIsIt TheComparerSaysTheSame TheSpansSayTheSame NullIsBeforeEveryText CapitalsComeFirst SmallAndCapitalLettersInOrder; do
                try PROVED "ProposedInOrder.$name"
                theorems+=("${name}_holds")
            done
            # .NET promises the sign of such a number only, and not that two ways to ask give one number.
            for name in NullGivesMinusOne TheComparerGivesTheSameNumber; do try OPEN "ProposedInOrder.$name"; done
            for name in TheShorterOneComesFirst CaseMakesNoDifference AnEmptyTextComesFirst; do try NO "ProposedInOrder.${name}Wrong"; done
            ;;
        paths)
            # A name that is rooted leaves the folder.
            for name in AnEmptyNameIsTheFolder ARootedNameIsAllThereIs; do try PROVED "ProposedPaths.$name"; theorems+=("${name}_holds"); done
            try NO ProposedPaths.ItStaysBelowTheFolderWrong
            ;;
        ascii)
            for name in WhiteSpaceIsSixCharacters ToLowerAddsThirtyTwo ACharacterIsAsciiBelow128; do try PROVED "ProposedAscii.$name"; theorems+=("${name}_holds"); done
            try PROVED ProposedAscii.FirstDelimiter ProposedAscii.FirstDelimiterByHelper --claim same
            for name in NameOf ExtensionOf; do try PROVED "ProposedAscii.$name" "ProposedAscii.${name}Span" --claim same; theorems+=("${name}_same_as_${name}Span"); done
            theorems+=(FirstDelimiter_same_as_FirstDelimiterByHelper)
            ;;
        letters)
            for name in ASpaceIsNoLetter ADigitIsNoLetter ALetterIsUpperOrLower ALineEndIsWhiteSpace WhiteSpaceIsNoLetter; do try PROVED "ProposedNames.$name"; theorems+=("${name}_holds"); done
            ;;
        bits)
            for name in ALongHasAtMost64Ones OnlyZeroHasNoOne OnlyZeroHasAllZerosAbove TheLowestOneIsWhereTheZerosEnd TheLogarithmIsThatOfAPowerNotAbove TurnedAndTurnedBack ANumberNeedsOneToTenBytes ThePowerIsNotBelow; do
                try PROVED "ProposedBits.$name"
                theorems+=("${name}_holds")
            done
            ;;
        places)
            # Only for different places: with one for both, the two methods of the first claim do something else.
            try PROVED ProposedPlaces.Exchange ProposedPlaces.ExchangeByACopy --claim same
            try PROVED ProposedPlaces.Raise ProposedPlaces.RaiseTurned --claim same
            # What is written to an array is calculated in two ways, once, twice, in a loop, and for a new list.
            try PROVED ProposedPlaces.Raise ProposedPlaces.RaiseByASum --claim same
            try PROVED ProposedWrites.Mark ProposedWrites.MarkTurned --claim same
            try PROVED ProposedWrites.Doubled ProposedWrites.DoubledBySum --claim same
            try PROVED ProposedWrites.Differences ProposedWrites.DifferencesTurned --claim same
            theorems=(Exchange_same_as_ExchangeByACopy Raise_same_as_RaiseTurned Raise_same_as_RaiseByASum Mark_same_as_MarkTurned Doubled_same_as_DoubledBySum Differences_same_as_DifferencesTurned)
            ;;
        choices)
            # One of two tables, one of two places, one of two arrays of the caller, and a loop that is entered in the middle.
            try PROVED ProposedChoices.DaysBefore ProposedChoices.DaysBeforeOnTwoWays --claim same
            try PROVED ProposedChoices.RaiseOne ProposedChoices.RaiseOneByIf --claim same
            try PROVED ProposedChoices.WriteToOne ProposedChoices.WriteToOneTurned --claim same
            try PROVED ProposedChoices.FromTheMiddle ProposedChoices.FromTheMiddleTurned --claim same
            theorems=(DaysBefore_same_as_DaysBeforeOnTwoWays RaiseOne_same_as_RaiseOneByIf WriteToOne_same_as_WriteToOneTurned FromTheMiddle_same_as_FromTheMiddleTurned)
            ;;
        tables)
            # A static constructor fills the table in a loop.
            try PROVED ProposedTables.NextFourIsByBits
            theorems=(NextFourIsByBits_holds)
            ;;
        searches)
            try PROVED ProposedSearches.TurnedList ProposedSearches.CopiedList --claim same
            try PROVED ProposedSearches.TurnedPair ProposedSearches.OtherPair --claim same
            try PROVED ProposedSearches.Found ProposedSearches.FoundByHand --claim same
            try PROVED ProposedSearches.Cleared ProposedSearches.ClearedAsAWhole --claim same
            # True, but the first copies an array onto itself, and the second needs that IndexOf never gives less than -1.
            try OPEN ProposedSearches.TurnedTwice ProposedSearches.LeftAlone --claim same
            try OPEN ProposedSearches.IsIn ProposedSearches.IsInByNumber --claim same
            theorems=(TurnedList_same_as_CopiedList TurnedPair_same_as_OtherPair Found_same_as_FoundByHand Cleared_same_as_ClearedAsAWhole)
            ;;
        floats)
            try PROVED ProposedFloats.Length ProposedFloats.LengthInSteps --claim same
            try PROVED ProposedFloats.Sum ProposedFloats.SumByNumber --claim same
            # True, but nothing is known about what these calculations give.
            try OPEN ProposedFloats.Length ProposedFloats.LengthTurned --claim same
            try OPEN ProposedFloats.IsItself ProposedFloats.IsANumber --claim same
            try OPEN ProposedFloats.Cut ProposedFloats.CutTwice --claim same
            theorems=(Length_same_as_LengthInSteps Sum_same_as_SumByNumber)
            ;;
        interfaces)
            # Only for objects whose properties give the same each time: a class can count how often it is asked.
            try PROVED ProposedPrices.Spread ProposedPrices.SpreadTurned --claim same
            theorems=(Spread_same_as_SpreadTurned)
            ;;
        dates)
            for name in AddDaysRoundTrip AddDaysRoundTripOrThrows AddSecondsRoundTrip AddDaysMatchesTicks AddHoursMatchesTicks AddMinutesMatchesTicks AddSecondsMatchesTicks AddMillisecondsMatchesTicks AddMicrosecondsMatchesTicks TimeSpanFromDaysDoubleMatchesInt; do
                try PROVED "ProposedDateAdd.$name"
                theorems+=("${name}_holds")
            done
            ;;
        classes)
            # Only for objects of exactly the class that the code names: one derived from it can have another method.
            try PROVED ProposedInvoices.Open ProposedInvoices.OpenWrittenOut --claim same
            try PROVED ProposedInvoices.AbroadWrittenOut ProposedInvoices.AbroadWithoutTax --claim same
            theorems=(Open_same_as_OpenWrittenOut AbroadWrittenOut_same_as_AbroadWithoutTax)
            ;;
        wrong)
            try NO .Gcd .GcdWrong --claim same
            try NO .SamePair .SamePairWrong --claim same
            try NO .QuotientOrZero .QuotientOrZeroAlways --claim same
            try '\(NO\|OPEN\)' .Gcd .GcdButOne --claim same
            for name in HasPartsWrong OneLengthIsEqualWrong NoTextHasASpaceWrong NothingIsQuotedWrong SameBeginningIsEqualWrong WhatContainsItBeginsWithItWrong TrimmedIsAsLongWrong; do try NO "ProposedTexts.$name"; done
            for name in EqualInAnyCaseIsEqual APdfIsInSmallLetters AnAnswerIsNotYes ItContainsTheSame; do try NO "ProposedInAnyCase.${name}Wrong"; done
            for name in ALongHasLessThan64Ones ThereIsAlwaysAnEnd ThePowerIsNeverBelow; do try NO "ProposedBits.$name"; done
            for name in NothingAboveAsciiIsADigit WhiteSpaceIsBelow256 EveryLetterIsUpperOrLower; do try NO "ProposedNames.$name"; done
            for name in WrongAddSecondsRoundTripForgetsMinValue WrongAddDaysRoundTripOffByOne WrongAddDaysOmitsCalendarGuard WrongAddDaysDropsKind WrongTimeSpanFromDaysDoubleExceptionType; do try NO "ProposedDateAdd.$name"; done
            try NO ProposedPlaces.Exchange ProposedPlaces.ExchangeAlmost --claim same
            try NO ProposedPlaces.Raise ProposedPlaces.RaiseByLess --claim same
            try NO ProposedWrites.Mark ProposedWrites.MarkBackwards --claim same
            try NO ProposedPrices.Spread ProposedPrices.SpreadAlways --claim same
            for name in DaysBefore RaiseOne FromTheMiddle; do try NO "ProposedChoices.$name" "ProposedChoices.${name}Wrong" --claim same; done
            try NO ProposedInvoices.Open ProposedInvoices.OpenWithoutTax --claim same
            try NO ProposedTables.NextFourWrong ProposedTables.NextFourByBits --claim same
            try NO ProposedTexts.Sum ProposedTexts.SumWrong
            try NO ProposedTexts.Parts ProposedTexts.PartsWrong
            try NO ProposedSearches.TurnedOnce ProposedSearches.LeftAlone --claim same
            try NO ProposedSearches.Found ProposedSearches.FoundFromTheEnd --claim same
            try NO ProposedSearches.ClearedAlmost ProposedSearches.ClearedAsAWhole --claim same
            for name in FromTheEnd InDoubles; do try NO ProposedFloats.Sum "ProposedFloats.Sum$name" --claim same; done
            try NO ProposedFloats.Length ProposedFloats.LengthByDouble --claim same
            # Rounded twice and not once: false for few numbers, which the search may miss.
            try '\(NO\|OPEN\)' ProposedFloats.Rounded ProposedFloats.RoundedTwice --claim same
            try '\(NO\|OPEN\)' ProposedFloats.OfLong ProposedFloats.OfLongTwice --claim same
            for name in TrimMakesShorter APointAtTheEndIsAnExtension; do try NO "ProposedAscii.$name"; done
            try NO .OldWrongRoundtrip
            try NO .Up8 .Up8ButOne
            try NO .HasRoom
            try NO .OldWrongDraws
            try NO .OldLeakyTank
            for name in Shares WithTheNext LaidFromTheEnd OtherForOneLength OneMore LastCorrected; do try NO "ProposedLoopsThatLookAhead.$name" --claim first-part; done
            for name in Windows MovingSum Records; do try NO "ProposedLoops.$name" "ProposedLoopsAlmost.$name" --claim same; done
            for name in Added AddedPositive HasNegative AllBelow CountAbove Largest Mean SumOfSome HowManyAfter UntilNegative LastOne LastAbove OnlyOne Different InOrder SomeInOrder LastFirst; do try NO "ProposedQueries.$name" "ProposedQueriesAlmost.$name" --claim same; done
            # The search can miss the one input for which this is false. Then the proof must fail.
            try '\(NO\|OPEN\)' .Up8Simple .Up8Hidden
            ;;
    esac
    # Open ones are left out here, and that is said by the exit status.
    dotnet "$bin/Diesis.Proving.dll" --prove "$work/$group/Proofs" > "$work/$group/tests.txt" 2> "$work/$group/said.txt" || true
    for theorem in ${theorems[@]+"${theorems[@]}"}; do
        if grep -q "Theorem = \"$theorem\"" "$work/$group/tests.txt"; then echo "ok: both kernels accept $theorem"; else echo "WRONG: no test for $theorem"; bad=1; fi
    done
    if [[ "$group" == wrong ]] && grep -q "Theorem = " "$work/$group/tests.txt"; then echo "WRONG: a false claim became a test"; bad=1; fi
    (( bad == 0 )) || cat "$work/$group/said.txt"
    exit "$bad"
)
export -f try group

bash -c 'group lambdas'
mkdir "$work/library"
cp -r "$work/lambdas/Proofs/." "$work/library"
# Without the claims, which are those of the first group alone.
rm -rf -- "$work/library/Compiled.lean" "$work/library/.lake/diesis" "$work/library"/*_*.lean "$work/library/.lake/build/lib/lean"/Compiled.*
printf '%s\n' limits questions running windows twice itself queries money spans texts anycase inorder paths ascii letters bits places choices tables searches floats interfaces classes dates wrong | xargs -P 4 -I{} bash -c 'group "$1" > "$work/$1.txt" 2>&1; status=$?; cat "$work/$1.txt"; exit "$status"' _ {}
