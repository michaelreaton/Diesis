// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Direct, exact <c>Dotnet.loop</c> models for OS- and locale-independent text operations (<c>char.IsWhiteSpace</c>,
/// <c>string.IsNullOrWhiteSpace</c>, <c>string.Trim*</c>, <c>string.IndexOfAny</c>/<c>LastIndexOfAny</c>,
/// <c>MemoryExtensions.IsWhiteSpace</c>/<c>Trim*</c>) and pure lexical Unix <c>System.IO.Path</c> helpers
/// (<c>GetFileName</c>, <c>GetExtension</c>, <c>GetFileNameWithoutExtension</c>, <c>TrimEndingDirectorySeparator</c>).
/// </remarks>
internal sealed partial class MethodTranslator
{
    private enum TrimKind
    {
        Start,
        End,
        Both,
    }

    private static readonly ModelType OptionalCharArray = ModelType.OptionalOf(ModelType.ArrayOf(ModelType.Bits16));

    /// <summary>Returns a direct model for supported <c>char</c>, <c>string</c>, <c>MemoryExtensions</c>, <c>Ascii</c>, or Unix <c>Path</c> methods, or null.</summary>
    private static MethodModel? TextModel(CilMethod method)
    {
        if (method.Assembly.Name != "System.Private.CoreLib") return null;
        MethodModel? model = method.TypeName switch
        {
            "System.Char" => CharTextModel(method),
            "System.String" => StringTextModel(method),
            "System.MemoryExtensions" => MemoryTrimOrWhiteSpaceModel(method),
            "System.Text.Ascii" => AsciiTextModel(method),
            "System.IO.Path" => PathLexicalModel(method),
            _ => null,
        };
        // None of them makes an array, so a span or memory that it gives shows a part of the one that it was given. A text that one of them makes is a part of another one.
        return model is null ? null : model with { GivesPart = model.Result.Kind == ModelTypeKind.Array, MakesNoLonger = true };
    }

    // ---- shared whitespace & helper builders ----------------------------------------------

    /// <summary>Whether a character is one of the 25 that <c>char.IsWhiteSpace</c> knows. They are the same in .NET 10 and 11, with each language and without.</summary>
    private static ModelValue IsWhiteSpaceExpr(ModelValues values, ModelValue ch) => values.Calculate(RealFunction.IsWhiteSpace, ch);

    private static ModelValue SliceArray(ModelValues values, ModelType element, ModelValue source, ModelValue start, ModelValue count)
        => values.Copy(source, start, values.NewArray(element, count), values.Literal(32, 0), count);

    private static TrimKind? TryTrimKind(string name) => name switch
    {
        "Trim" => TrimKind.Both,
        "TrimStart" => TrimKind.Start,
        "TrimEnd" => TrimKind.End,
        _ => null,
    };

    private static bool IsCharSpanOrMemory(CilType type)
        => (CodeTypes.ElementOfSpan(type) ?? CodeTypes.ElementOfMemory(type)) is { } elem && elem.Is(PrimitiveTypeCode.Char);

    private static bool IsCharReadOnlySpan(CilType type)
        => type is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1" } && type.Arguments[0].Is(PrimitiveTypeCode.Char);

    // ---- System.Char ----------------------------------------------------------------------

    private static MethodModel? CharTextModel(CilMethod method)
    {
        if (!method.IsStatic) return null;
        CilType[] types = [.. method.Signature.ParameterTypes];
        if (method.Name == "IsWhiteSpace")
        {
            if (types is [var c] && c.Is(PrimitiveTypeCode.Char))
                return BuildCharIsWhiteSpace(method);
            if (types is [var s, var i] && IsString(s) && i.Is(PrimitiveTypeCode.Int32))
                return BuildStringIndexIsWhiteSpace(method);
        }
        return null;
    }

    private static MethodModel BuildCharIsWhiteSpace(CilMethod method)
    {
        var values = new ModelValues();
        ModelValue c = values.Variable(ModelType.Bits16, "c");
        var root = new StepPlace(null) { Step = new ReturnStep(IsWhiteSpaceExpr(values, c)) };
        ModelValue[] parameters = [c];
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildStringIndexIsWhiteSpace(CilMethod method)
    {
        var values = new ModelValues();
        ModelValue s = values.Variable(ModelType.Characters, "s");
        ModelValue index = values.Variable(ModelType.Bits32, "index");
        ModelValue[] parameters = [s, index];

        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(s), isNull, notNull);
        isNull.Step = new ThrowStep("System.ArgumentNullException");

        ModelValue units = values.Units(s);
        StepPlace inBounds = notNull.Below(), outOfBounds = notNull.Below();
        notNull.Step = new ChoiceStep(values.InRange(index, units), inBounds, outOfBounds);
        outOfBounds.Step = new ThrowStep("System.ArgumentOutOfRangeException");
        inBounds.Step = new ReturnStep(IsWhiteSpaceExpr(values, values.Element(units, index)));

        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    // ---- System.String --------------------------------------------------------------------

    private static MethodModel? StringTextModel(CilMethod method)
    {
        CilType[] types = [.. method.Signature.ParameterTypes];
        if (method.IsStatic)
        {
            if (method.Name == "IsNullOrWhiteSpace" && types is [var s] && IsString(s))
                return BuildStringIsNullOrWhiteSpace(method);
            return null;
        }

        if (TryTrimKind(method.Name) is { } kind)
        {
            if (types.Length == 0)
                return BuildStringTrimWhitespace(method, kind);
            if (types is [var ch] && ch.Is(PrimitiveTypeCode.Char))
                return BuildStringTrimSingle(method, kind);
            if (types is [{ Kind: CilTypeKind.Array } arr] && arr.Element!.Is(PrimitiveTypeCode.Char))
                return BuildStringTrimCharArray(method, kind);
            if (types is [var span] && IsCharReadOnlySpan(span))
                return BuildStringTrimCharSpan(method, kind);
            return null;
        }

        if (method.Name is "IndexOfAny" or "LastIndexOfAny"
            && types.Length is >= 1 and <= 3
            && types[0] is { Kind: CilTypeKind.Array } anyArr && anyArr.Element!.Is(PrimitiveTypeCode.Char)
            && types.Skip(1).All(static t => t.Is(PrimitiveTypeCode.Int32)))
        {
            return BuildStringIndexOfAny(method, fromEnd: method.Name == "LastIndexOfAny", types.Length);
        }

        return null;
    }

    private static MethodModel BuildStringIsNullOrWhiteSpace(CilMethod method)
    {
        var values = new ModelValues();
        ModelValue value = values.Variable(ModelType.Characters, "value");
        ModelValue[] parameters = [value];

        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(value), isNull, notNull);
        isNull.Step = new ReturnStep(values.True);

        notNull.Step = BuildIsWhiteSpaceLoop(values, values.Units(value), root);
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static LoopStep BuildIsWhiteSpaceLoop(ModelValues values, ModelValue units, StepPlace root)
    {
        var loop = new LoopStep(0, root);
        ModelValue kUnits = values.Variable(ModelType.ArrayOf(ModelType.Bits16), "units");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kUnits, units, 0, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 1, []));

        StepPlace inBounds = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, values.Length(kUnits)), inBounds, done);
        done.Step = new ReturnStep(values.True);

        StepPlace ws = inBounds.Below(), notWs = inBounds.Below();
        inBounds.Step = new ChoiceStep(IsWhiteSpaceExpr(values, values.Element(kUnits, idx)), ws, notWs);
        ws.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1))]);
        notWs.Step = new ReturnStep(values.False);

        return loop;
    }

    /// <summary>Builds a single-loop trim step for a per-element predicate (whitespace or single value).</summary>
    private static LoopStep BuildTrimPredicateLoop(
        ModelValues values, ModelType element, ModelValue source, StepPlace root, TrimKind kind,
        ModelValue? keptTarget, Func<ModelValue, ModelValue?, ModelValue> matches, bool wrapAsText)
    {
        ModelType arrayType = ModelType.ArrayOf(element);
        var loop = new LoopStep(0, root);
        ModelValue kSrc = values.Variable(arrayType, "src");
        loop.Kept.Add(new LoopVariable(kSrc, source, 0, []));
        int nextSlot = 1;
        ModelValue? kTarget = null;
        if (keptTarget is not null)
        {
            kTarget = values.Variable(element, "target");
            loop.Kept.Add(new LoopVariable(kTarget, keptTarget, nextSlot++, []));
        }

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        ModelValue Wrap(ModelValue arr) => wrapAsText ? values.TextOf(arr) : arr;
        ModelValue SliceResult(ModelValue start, ModelValue end)
            => Wrap(SliceArray(values, element, kSrc, start, values.Binary(ModelOperation.Subtract, end, start)));

        if (kind == TrimKind.Start)
        {
            ModelValue start = values.Variable(ModelType.Bits32, "start");
            loop.State.Add(new LoopVariable(start, zero, nextSlot, []));

            StepPlace more = loop.Round.Below(), done = loop.Round.Below();
            loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, start, values.Length(kSrc)), more, done);
            done.Step = new ReturnStep(wrapAsText ? values.Characters("") : values.EmptyArray(element));

            StepPlace hit = more.Below(), stop = more.Below();
            more.Step = new ChoiceStep(matches(values.Element(kSrc, start), kTarget), hit, stop);
            hit.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, start, one)]);
            stop.Step = new ReturnStep(SliceResult(start, values.Length(kSrc)));
            return loop;
        }

        if (kind == TrimKind.End)
        {
            ModelValue end = values.Variable(ModelType.Bits32, "end");
            loop.State.Add(new LoopVariable(end, values.Length(source), nextSlot, []));

            StepPlace more = loop.Round.Below(), done = loop.Round.Below();
            loop.Round.Step = new ChoiceStep(values.Not(values.Equal(end, zero)), more, done);
            done.Step = new ReturnStep(wrapAsText ? values.Characters("") : values.EmptyArray(element));

            ModelValue prev = values.Binary(ModelOperation.Subtract, end, one);
            StepPlace hit = more.Below(), stop = more.Below();
            more.Step = new ChoiceStep(matches(values.Element(kSrc, prev), kTarget), hit, stop);
            hit.Step = new NextStep(loop, [prev]);
            stop.Step = new ReturnStep(SliceResult(zero, end));
            return loop;
        }

        // TrimKind.Both: phase == false scans start forward; phase == true scans end backward.
        ModelValue sVar = values.Variable(ModelType.Bits32, "start");
        ModelValue eVar = values.Variable(ModelType.Bits32, "end");
        ModelValue scanningEnd = values.Variable(ModelType.Bool, "endPhase");
        loop.State.Add(new LoopVariable(sVar, zero, nextSlot++, []));
        loop.State.Add(new LoopVariable(eVar, values.Length(source), nextSlot++, []));
        loop.State.Add(new LoopVariable(scanningEnd, values.False, nextSlot, []));

        StepPlace hasMore = loop.Round.Below(), empty = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, sVar, eVar), hasMore, empty);
        empty.Step = new ReturnStep(wrapAsText ? values.Characters("") : values.EmptyArray(element));

        StepPlace inEnd = hasMore.Below(), inStart = hasMore.Below();
        hasMore.Step = new ChoiceStep(scanningEnd, inEnd, inStart);

        StepPlace startHit = inStart.Below(), switchPhase = inStart.Below();
        inStart.Step = new ChoiceStep(matches(values.Element(kSrc, sVar), kTarget), startHit, switchPhase);
        startHit.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, sVar, one), eVar, values.False]);
        switchPhase.Step = new NextStep(loop, [sVar, eVar, values.True]);

        ModelValue prevEnd = values.Binary(ModelOperation.Subtract, eVar, one);
        StepPlace endHit = inEnd.Below(), finished = inEnd.Below();
        inEnd.Step = new ChoiceStep(matches(values.Element(kSrc, prevEnd), kTarget), endHit, finished);
        endHit.Step = new NextStep(loop, [sVar, prevEnd, values.True]);
        finished.Step = new ReturnStep(SliceResult(sVar, eVar));

        return loop;
    }

    /// <summary>Builds a single-loop trim step against a non-empty set of trim elements.</summary>
    private static LoopStep BuildTrimSetLoop(
        ModelValues values, ModelType element, ModelValue source, ModelValue trimSet, StepPlace root, TrimKind kind, bool wrapAsText)
    {
        ModelType arrayType = ModelType.ArrayOf(element);
        var loop = new LoopStep(0, root);
        ModelValue kSrc = values.Variable(arrayType, "src");
        ModelValue kSet = values.Variable(arrayType, "trim");
        loop.Kept.Add(new LoopVariable(kSrc, source, 0, []));
        loop.Kept.Add(new LoopVariable(kSet, trimSet, 1, []));

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        ModelValue sVar = values.Variable(ModelType.Bits32, "start");
        ModelValue eVar = values.Variable(ModelType.Bits32, "end");
        ModelValue scanningEnd = values.Variable(ModelType.Bool, "endPhase");
        ModelValue jVar = values.Variable(ModelType.Bits32, "j");
        loop.State.Add(new LoopVariable(sVar, zero, 2, []));
        loop.State.Add(new LoopVariable(eVar, values.Length(source), 3, []));
        loop.State.Add(new LoopVariable(scanningEnd, kind == TrimKind.End ? values.True : values.False, 4, []));
        loop.State.Add(new LoopVariable(jVar, zero, 5, []));

        ModelValue emptyVal = wrapAsText ? values.Characters("") : values.EmptyArray(element);
        ModelValue sliceVal = SliceArray(values, element, kSrc, sVar, values.Binary(ModelOperation.Subtract, eVar, sVar));
        ModelValue doneVal = wrapAsText ? values.TextOf(sliceVal) : sliceVal;

        StepPlace hasMore = loop.Round.Below(), allTrimmed = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, sVar, eVar), hasMore, allTrimmed);
        allTrimmed.Step = new ReturnStep(emptyVal);

        StepPlace checkJ = hasMore.Below(), noMatch = hasMore.Below();
        hasMore.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, jVar, values.Length(kSet)), checkJ, noMatch);

        ModelValue at = values.Select(scanningEnd, values.Binary(ModelOperation.Subtract, eVar, one), sVar);
        StepPlace eq = checkJ.Below(), neq = checkJ.Below();
        checkJ.Step = new ChoiceStep(values.Equal(values.Element(kSrc, at), values.Element(kSet, jVar)), eq, neq);
        eq.Step = new NextStep(loop, [
            values.Select(scanningEnd, sVar, values.Binary(ModelOperation.Add, sVar, one)),
            values.Select(scanningEnd, values.Binary(ModelOperation.Subtract, eVar, one), eVar),
            scanningEnd,
            zero,
        ]);
        neq.Step = new NextStep(loop, [sVar, eVar, scanningEnd, values.Binary(ModelOperation.Add, jVar, one)]);

        if (kind == TrimKind.Both)
        {
            StepPlace finishBoth = noMatch.Below(), toEnd = noMatch.Below();
            noMatch.Step = new ChoiceStep(scanningEnd, finishBoth, toEnd);
            finishBoth.Step = new ReturnStep(doneVal);
            toEnd.Step = new NextStep(loop, [sVar, eVar, values.True, zero]);
        }
        else
        {
            noMatch.Step = new ReturnStep(doneVal);
        }

        return loop;
    }

    private static MethodModel BuildStringTrimWhitespace(CilMethod method, TrimKind kind)
    {
        var values = new ModelValues();
        ModelValue self = values.Variable(ModelType.Characters, "self");
        ModelValue[] parameters = [self];

        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(self), isNull, notNull);
        isNull.Step = new ThrowStep("System.NullReferenceException");

        notNull.Step = BuildTrimPredicateLoop(values, ModelType.Bits16, values.Units(self), root, kind, null,
            (ch, _) => IsWhiteSpaceExpr(values, ch), wrapAsText: true);
        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildStringTrimSingle(CilMethod method, TrimKind kind)
    {
        var values = new ModelValues();
        ModelValue self = values.Variable(ModelType.Characters, "self");
        ModelValue trimChar = values.Variable(ModelType.Bits16, "trimChar");
        ModelValue[] parameters = [self, trimChar];

        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(self), isNull, notNull);
        isNull.Step = new ThrowStep("System.NullReferenceException");

        notNull.Step = BuildTrimPredicateLoop(values, ModelType.Bits16, values.Units(self), root, kind, trimChar,
            (ch, target) => values.Equal(ch, target!), wrapAsText: true);
        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildStringTrimCharArray(CilMethod method, TrimKind kind)
    {
        var values = new ModelValues();
        ModelValue self = values.Variable(ModelType.Characters, "self");
        bool mayBeNull = method.Parameters[1].MayBeNull;
        ModelValue trimChars = values.Variable(mayBeNull ? OptionalCharArray : ModelType.ArrayOf(ModelType.Bits16), "trimChars");
        ModelValue[] parameters = [self, trimChars];

        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(self), isNull, notNull);
        isNull.Step = new ThrowStep("System.NullReferenceException");

        ModelValue units = values.Units(self);
        ModelValue arr = mayBeNull ? values.Content(trimChars) : trimChars;
        ModelValue useWhitespace = mayBeNull
            ? values.Or(values.IsNone(trimChars), values.Equal(values.Length(arr), values.Literal(32, 0)))
            : values.Equal(values.Length(arr), values.Literal(32, 0));

        StepPlace wsBranch = notNull.Below(), setBranch = notNull.Below();
        notNull.Step = new ChoiceStep(useWhitespace, wsBranch, setBranch);
        wsBranch.Step = BuildTrimPredicateLoop(values, ModelType.Bits16, units, root, kind, null,
            (ch, _) => IsWhiteSpaceExpr(values, ch), wrapAsText: true);
        setBranch.Step = BuildTrimSetLoop(values, ModelType.Bits16, units, arr, root, kind, wrapAsText: true);

        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildStringTrimCharSpan(CilMethod method, TrimKind kind)
    {
        var values = new ModelValues();
        ModelValue self = values.Variable(ModelType.Characters, "self");
        ModelValue trimChars = values.Variable(ModelType.ArrayOf(ModelType.Bits16), "trimChars");
        ModelValue[] parameters = [self, trimChars];

        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(self), isNull, notNull);
        isNull.Step = new ThrowStep("System.NullReferenceException");

        ModelValue units = values.Units(self);
        StepPlace wsBranch = notNull.Below(), setBranch = notNull.Below();
        notNull.Step = new ChoiceStep(values.Equal(values.Length(trimChars), values.Literal(32, 0)), wsBranch, setBranch);
        wsBranch.Step = BuildTrimPredicateLoop(values, ModelType.Bits16, units, root, kind, null,
            (ch, _) => IsWhiteSpaceExpr(values, ch), wrapAsText: true);
        setBranch.Step = BuildTrimSetLoop(values, ModelType.Bits16, units, trimChars, root, kind, wrapAsText: true);

        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildStringIndexOfAny(CilMethod method, bool fromEnd, int paramCount)
    {
        var values = new ModelValues();
        ModelValue self = values.Variable(ModelType.Characters, "self");
        bool mayBeNull = method.Parameters[1].MayBeNull;
        ModelValue anyOfParam = values.Variable(mayBeNull ? OptionalCharArray : ModelType.ArrayOf(ModelType.Bits16), "anyOf");
        ModelValue? startIndex = paramCount >= 2 ? values.Variable(ModelType.Bits32, "startIndex") : null;
        ModelValue? count = paramCount >= 3 ? values.Variable(ModelType.Bits32, "count") : null;

        List<ModelValue> paramList = [self, anyOfParam];
        if (startIndex is not null) paramList.Add(startIndex);
        if (count is not null) paramList.Add(count);
        ModelValue[] parameters = [.. paramList];

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1), notFound = values.Literal(32, NotFound);
        var root = new StepPlace(null);
        StepPlace isNull = root.Below(), notNull = root.Below();
        root.Step = new ChoiceStep(values.IsNull(self), isNull, notNull);
        isNull.Step = new ThrowStep("System.NullReferenceException");

        StepPlace afterAnyOf = notNull;
        ModelValue anyOf = anyOfParam;
        if (mayBeNull)
        {
            StepPlace anyNull = notNull.Below(), anyOk = notNull.Below();
            notNull.Step = new ChoiceStep(values.IsNone(anyOfParam), anyNull, anyOk);
            anyNull.Step = new ThrowStep("System.ArgumentNullException");
            afterAnyOf = anyOk;
            anyOf = values.Content(anyOfParam);
        }

        ModelValue units = values.Units(self);
        ModelValue len = values.Length(units);

        // Compute validated (startPos, scanCount) depending on forward vs backward and arity.
        StepPlace ready = afterAnyOf;
        ModelValue initPos, initLeft;
        if (!fromEnd)
        {
            if (startIndex is not null)
            {
                StepPlace badStart = ready.Below(), okStart = ready.Below();
                ready.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, len, startIndex), badStart, okStart);
                badStart.Step = new ThrowStep("System.ArgumentOutOfRangeException");
                ready = okStart;
            }
            if (count is not null)
            {
                ModelValue rest = values.Binary(ModelOperation.Subtract, len, startIndex!);
                ModelValue badCountCond = values.Or(
                    values.Compare(ModelOperation.SignedLess, count, zero),
                    values.Compare(ModelOperation.UnsignedLess, rest, count));
                StepPlace badCount = ready.Below(), okCount = ready.Below();
                ready.Step = new ChoiceStep(badCountCond, badCount, okCount);
                badCount.Step = new ThrowStep("System.ArgumentOutOfRangeException");
                ready = okCount;
            }
            initPos = startIndex ?? zero;
            initLeft = count ?? (startIndex is not null ? values.Binary(ModelOperation.Subtract, len, startIndex) : len);
        }
        else
        {
            // LastIndexOfAny(anyOf, startIndex[, count]) returns -1 on empty string BEFORE validating startIndex/count.
            StepPlace emptyStr = ready.Below(), nonEmptyStr = ready.Below();
            ready.Step = new ChoiceStep(values.Equal(len, zero), emptyStr, nonEmptyStr);
            emptyStr.Step = new ReturnStep(notFound);
            ready = nonEmptyStr;

            if (startIndex is not null)
            {
                StepPlace inRange = ready.Below(), badStart = ready.Below();
                ready.Step = new ChoiceStep(values.InRange(startIndex, units), inRange, badStart);
                badStart.Step = new ThrowStep("System.ArgumentOutOfRangeException");
                ready = inRange;
            }
            if (count is not null)
            {
                ModelValue badCountCond = values.Or(
                    values.Compare(ModelOperation.SignedLess, count, zero),
                    values.And(
                        values.Not(values.Equal(count, zero)),
                        values.Compare(ModelOperation.UnsignedLess, startIndex!, values.Binary(ModelOperation.Subtract, count, one))));
                StepPlace badCount = ready.Below(), okCount = ready.Below();
                ready.Step = new ChoiceStep(badCountCond, badCount, okCount);
                badCount.Step = new ThrowStep("System.ArgumentOutOfRangeException");
                ready = okCount;
            }
            initPos = startIndex ?? values.Binary(ModelOperation.Subtract, len, one);
            initLeft = count ?? (startIndex is not null ? values.Binary(ModelOperation.Add, startIndex, one) : len);
        }

        StepPlace noWork = ready.Below(), hasWork = ready.Below();
        ready.Step = new ChoiceStep(values.Or(values.Equal(initLeft, zero), values.Equal(values.Length(anyOf), zero)), noWork, hasWork);
        noWork.Step = new ReturnStep(notFound);

        var loop = new LoopStep(0, root);
        ModelValue kUnits = values.Variable(ModelType.ArrayOf(ModelType.Bits16), "units");
        ModelValue kAny = values.Variable(ModelType.ArrayOf(ModelType.Bits16), "anyOf");
        ModelValue pos = values.Variable(ModelType.Bits32, "pos");
        ModelValue left = values.Variable(ModelType.Bits32, "left");
        ModelValue j = values.Variable(ModelType.Bits32, "j");
        loop.Kept.Add(new LoopVariable(kUnits, units, 0, []));
        loop.Kept.Add(new LoopVariable(kAny, anyOf, 1, []));
        loop.State.Add(new LoopVariable(pos, initPos, 2, []));
        loop.State.Add(new LoopVariable(left, initLeft, 3, []));
        loop.State.Add(new LoopVariable(j, zero, 4, []));

        ModelValue eq = values.Equal(values.Element(kUnits, pos), values.Element(kAny, j));
        ModelValue nextJ = values.Binary(ModelOperation.Add, j, one);
        ModelValue moreJ = values.Compare(ModelOperation.UnsignedLess, nextJ, values.Length(kAny));
        ModelValue nextLeft = values.Binary(ModelOperation.Subtract, left, one);
        ModelValue nextPos = fromEnd ? values.Binary(ModelOperation.Subtract, pos, one) : values.Binary(ModelOperation.Add, pos, one);

        StepPlace hit = loop.Round.Below(), miss = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(eq, hit, miss);
        hit.Step = new ReturnStep(pos);

        StepPlace tryJ = miss.Below(), doneJ = miss.Below();
        miss.Step = new ChoiceStep(moreJ, tryJ, doneJ);
        tryJ.Step = new NextStep(loop, [pos, left, nextJ]);

        StepPlace morePos = doneJ.Below(), doneAll = doneJ.Below();
        doneJ.Step = new ChoiceStep(values.Not(values.Equal(nextLeft, zero)), morePos, doneAll);
        morePos.Step = new NextStep(loop, [nextPos, nextLeft, zero]);
        doneAll.Step = new ReturnStep(notFound);

        hasWork.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bits32, root, parameters, [], false, false, [], []);
    }

    // ---- System.MemoryExtensions (IsWhiteSpace & Trim*) -----------------------------------

    private static MethodModel? MemoryTrimOrWhiteSpaceModel(CilMethod method)
    {
        if (!method.IsStatic) return null;
        CilType[] types = [.. method.Signature.ParameterTypes];
        if (method.Name == "IsWhiteSpace" && method.TypeArguments.Count == 0 && types is [var s] && IsCharReadOnlySpan(s))
        {
            var values = new ModelValues();
            ModelValue span = values.Variable(ModelType.ArrayOf(ModelType.Bits16), "span");
            var root = new StepPlace(null);
            root.Step = BuildIsWhiteSpaceLoop(values, span, root);
            ModelValue[] parameters = [span];
            return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
        }

        if (TryTrimKind(method.Name) is not { } kind) return null;

        // Non-generic char Trim/TrimStart/TrimEnd overloads.
        if (method.TypeArguments.Count == 0)
        {
            if (types is [var src] && IsCharSpanOrMemory(src))
                return BuildSpanTrimWhitespace(method, kind);
            if (types is [var src2, var ch] && IsCharReadOnlySpan(src2) && ch.Is(PrimitiveTypeCode.Char))
                return BuildSpanTrimSingle(method, ModelType.Bits16, kind);
            if (types is [var src3, var set] && IsCharReadOnlySpan(src3) && IsCharReadOnlySpan(set))
                return BuildSpanTrimSet(method, ModelType.Bits16, kind, emptyMeansWhitespace: true);
            return null;
        }

        // Generic Trim<T>/TrimStart<T>/TrimEnd<T> overloads (empty trimElements trims nothing).
        if (method.TypeArguments is [var elemArg] && TrySearchElement(elemArg) is { } elemModel && types.Length == 2
            && (CodeTypes.ElementOfSpan(types[0]) ?? CodeTypes.ElementOfMemory(types[0])) is { } s0 && s0.SameAs(elemArg))
        {
            if (types[1].SameAs(elemArg))
                return BuildSpanTrimSingle(method, elemModel, kind);
            if (CodeTypes.ElementOfSpan(types[1]) is { } s1 && s1.SameAs(elemArg))
                return BuildSpanTrimSet(method, elemModel, kind, emptyMeansWhitespace: false);
        }

        return null;
    }

    private static MethodModel BuildSpanTrimWhitespace(CilMethod method, TrimKind kind)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits16);
        ModelValue span = values.Variable(arrayType, "span");
        var root = new StepPlace(null);
        root.Step = BuildTrimPredicateLoop(values, ModelType.Bits16, span, root, kind, null,
            (ch, _) => IsWhiteSpaceExpr(values, ch), wrapAsText: false);
        ModelValue[] parameters = [span];
        return new MethodModel(method, parameters, arrayType, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildSpanTrimSingle(CilMethod method, ModelType elemModel, TrimKind kind)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(elemModel);
        ModelValue span = values.Variable(arrayType, "span");
        ModelValue target = values.Variable(elemModel, "trimElement");
        var root = new StepPlace(null);
        root.Step = BuildTrimPredicateLoop(values, elemModel, span, root, kind, target,
            (ch, t) => values.Equal(ch, t!), wrapAsText: false);
        ModelValue[] parameters = [span, target];
        return new MethodModel(method, parameters, arrayType, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildSpanTrimSet(CilMethod method, ModelType elemModel, TrimKind kind, bool emptyMeansWhitespace)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(elemModel);
        ModelValue span = values.Variable(arrayType, "span");
        ModelValue trimSet = values.Variable(arrayType, "trimElements");
        ModelValue[] parameters = [span, trimSet];

        var root = new StepPlace(null);
        StepPlace emptyBranch = root.Below(), setBranch = root.Below();
        root.Step = new ChoiceStep(values.Equal(values.Length(trimSet), values.Literal(32, 0)), emptyBranch, setBranch);
        if (emptyMeansWhitespace)
        {
            emptyBranch.Step = BuildTrimPredicateLoop(values, ModelType.Bits16, span, root, kind, null,
                (ch, _) => IsWhiteSpaceExpr(values, ch), wrapAsText: false);
        }
        else
        {
            emptyBranch.Step = new ReturnStep(span);
        }
        setBranch.Step = BuildTrimSetLoop(values, elemModel, span, trimSet, root, kind, wrapAsText: false);
        return new MethodModel(method, parameters, arrayType, root, parameters, [], false, false, [], []);
    }

    // ---- System.IO.Path (Unix pure lexical helpers) ---------------------------------------

    /// <summary>
    /// Verifies from the target assembly's <c>System.IO.Path..cctor</c> IL that <c>DirectorySeparatorChar</c>,
    /// <c>AltDirectorySeparatorChar</c>, and <c>VolumeSeparatorChar</c> are all initialized to <c>'/'</c> (Unix).
    /// Windows CoreLib initializes <c>'\\'</c> and <c>':'</c> with drive/UNC/device root rules and stays refused.
    /// </summary>
    private static bool IsUnixPath(CodeAssembly assembly, TypeDefinitionHandle pathType)
    {
        MetadataReader md = assembly.Metadata;
        TypeDefinition td = md.GetTypeDefinition(pathType);
        MethodDefinitionHandle cctor = td.GetMethods().FirstOrDefault(m => md.GetString(md.GetMethodDefinition(m).Name) == ".cctor");
        if (cctor.IsNil) return false;
        int rva = md.GetMethodDefinition(cctor).RelativeVirtualAddress;
        if (rva == 0) return false;
        List<CilInstruction> code = CilCode.Read(assembly.BodyAt(rva).GetILReader(), "System.IO.Path..cctor");
        if (code.Any(static i => i.IsBranch || i.Operation == ILOpCode.Switch)) return false;

        int? dir = null, alt = null, vol = null;
        for (int i = 1; i < code.Count; i++)
        {
            if (code[i].Operation != ILOpCode.Stsfld) continue;
            (CodeAssembly home, FieldDefinitionHandle fh) = CodeTypes.FieldOf(assembly, CilStack.TokenOf(code[i]));
            if (home != assembly) continue;
            FieldDefinition fd = md.GetFieldDefinition(fh);
            if (fd.GetDeclaringType() != pathType) continue;
            string name = md.GetString(fd.Name);
            if (name is not ("DirectorySeparatorChar" or "AltDirectorySeparatorChar" or "VolumeSeparatorChar")) continue;
            int? value = code[i - 1].Operation is ILOpCode.Ldc_i4_s or ILOpCode.Ldc_i4 ? (int)code[i - 1].Operand : null;
            if (value is null) return false;
            if (name == "DirectorySeparatorChar") dir = dir is null ? value : -1;
            else if (name == "AltDirectorySeparatorChar") alt = alt is null ? value : -1;
            else vol = vol is null ? value : -1;
        }
        return dir == '/' && alt == '/' && vol == '/';
    }

    private static MethodModel? PathLexicalModel(CilMethod method)
    {
        if (!method.IsStatic || method.TypeArguments.Count != 0) return null;
        if (!IsUnixPath(method.Assembly, method.DeclaringType)) return null;
        CilType[] types = [.. method.Signature.ParameterTypes];
        if (types.Length != 1) return null;

        bool isString = IsString(types[0]);
        bool isSpan = !isString && IsCharReadOnlySpan(types[0]);
        if (!isString && !isSpan) return null;

        return method.Name switch
        {
            "GetFileName" => BuildPathGetFileName(method, isString),
            "GetExtension" => BuildPathGetExtension(method, isString),
            "GetFileNameWithoutExtension" => BuildPathGetFileNameWithoutExtension(method, isString),
            "TrimEndingDirectorySeparator" when isSpan => BuildPathTrimEndingDirectorySeparatorSpan(method),
            _ => null,
        };
    }

    private static MethodModel BuildPathGetFileName(CilMethod method, bool isString)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits16);
        ModelType ioType = isString ? ModelType.Characters : arrayType;
        ModelValue path = values.Variable(ioType, "path");
        ModelValue[] parameters = [path];

        var root = new StepPlace(null);
        StepPlace body = root;
        ModelValue units = path;
        if (isString)
        {
            StepPlace isNull = root.Below(), notNull = root.Below();
            root.Step = new ChoiceStep(values.IsNull(path), isNull, notNull);
            isNull.Step = new ReturnStep(values.Characters(null));
            body = notNull;
            units = values.Units(path);
        }

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1), slash = values.Literal(16, '/');
        var loop = new LoopStep(0, root);
        ModelValue kUnits = values.Variable(arrayType, "units");
        ModelValue i = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kUnits, units, 0, []));
        loop.State.Add(new LoopVariable(i, values.Length(units), 1, []));

        StepPlace more = loop.Round.Below(), noSlash = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Not(values.Equal(i, zero)), more, noSlash);
        noSlash.Step = new ReturnStep(isString ? values.TextOf(kUnits) : kUnits);

        ModelValue prev = values.Binary(ModelOperation.Subtract, i, one);
        StepPlace foundSlash = more.Below(), keepScanning = more.Below();
        more.Step = new ChoiceStep(values.Equal(values.Element(kUnits, prev), slash), foundSlash, keepScanning);
        ModelValue tail = SliceArray(values, ModelType.Bits16, kUnits, i, values.Binary(ModelOperation.Subtract, values.Length(kUnits), i));
        foundSlash.Step = new ReturnStep(isString ? values.TextOf(tail) : tail);
        keepScanning.Step = new NextStep(loop, [prev]);

        body.Step = loop;
        return new MethodModel(method, parameters, ioType, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildPathGetExtension(CilMethod method, bool isString)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits16);
        ModelType ioType = isString ? ModelType.Characters : arrayType;
        ModelValue path = values.Variable(ioType, "path");
        ModelValue[] parameters = [path];

        var root = new StepPlace(null);
        StepPlace body = root;
        ModelValue units = path;
        if (isString)
        {
            StepPlace isNull = root.Below(), notNull = root.Below();
            root.Step = new ChoiceStep(values.IsNull(path), isNull, notNull);
            isNull.Step = new ReturnStep(values.Characters(null));
            body = notNull;
            units = values.Units(path);
        }

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        ModelValue dot = values.Literal(16, '.'), slash = values.Literal(16, '/');
        ModelValue emptyVal = isString ? values.Characters("") : values.EmptyArray(ModelType.Bits16);

        var loop = new LoopStep(0, root);
        ModelValue kUnits = values.Variable(arrayType, "units");
        ModelValue i = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kUnits, units, 0, []));
        loop.State.Add(new LoopVariable(i, values.Length(units), 1, []));

        StepPlace more = loop.Round.Below(), none = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Not(values.Equal(i, zero)), more, none);
        none.Step = new ReturnStep(emptyVal);

        ModelValue at = values.Binary(ModelOperation.Subtract, i, one);
        ModelValue ch = values.Element(kUnits, at);
        StepPlace isDot = more.Below(), notDot = more.Below();
        more.Step = new ChoiceStep(values.Equal(ch, dot), isDot, notDot);

        StepPlace trailingDot = isDot.Below(), hasExt = isDot.Below();
        isDot.Step = new ChoiceStep(values.Equal(i, values.Length(kUnits)), trailingDot, hasExt);
        trailingDot.Step = new ReturnStep(emptyVal);
        ModelValue extSlice = SliceArray(values, ModelType.Bits16, kUnits, at, values.Binary(ModelOperation.Subtract, values.Length(kUnits), at));
        hasExt.Step = new ReturnStep(isString ? values.TextOf(extSlice) : extSlice);

        StepPlace isSlash = notDot.Below(), keepScanning = notDot.Below();
        notDot.Step = new ChoiceStep(values.Equal(ch, slash), isSlash, keepScanning);
        isSlash.Step = new ReturnStep(emptyVal);
        keepScanning.Step = new NextStep(loop, [at]);

        body.Step = loop;
        return new MethodModel(method, parameters, ioType, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildPathGetFileNameWithoutExtension(CilMethod method, bool isString)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits16);
        ModelType ioType = isString ? ModelType.Characters : arrayType;
        ModelValue path = values.Variable(ioType, "path");
        ModelValue[] parameters = [path];

        var root = new StepPlace(null);
        StepPlace body = root;
        ModelValue units = path;
        if (isString)
        {
            StepPlace isNull = root.Below(), notNull = root.Below();
            root.Step = new ChoiceStep(values.IsNull(path), isNull, notNull);
            isNull.Step = new ReturnStep(values.Characters(null));
            body = notNull;
            units = values.Units(path);
        }

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        ModelValue dot = values.Literal(16, '.'), slash = values.Literal(16, '/');

        var loop = new LoopStep(0, root);
        ModelValue kUnits = values.Variable(arrayType, "units");
        ModelValue i = values.Variable(ModelType.Bits32, "i");
        ModelValue endPos = values.Variable(ModelType.Bits32, "endPos");
        ModelValue seenDot = values.Variable(ModelType.Bool, "seenDot");
        loop.Kept.Add(new LoopVariable(kUnits, units, 0, []));
        loop.State.Add(new LoopVariable(i, values.Length(units), 1, []));
        loop.State.Add(new LoopVariable(endPos, values.Length(units), 2, []));
        loop.State.Add(new LoopVariable(seenDot, values.False, 3, []));

        ModelValue SliceFrom(ModelValue start)
        {
            ModelValue arr = SliceArray(values, ModelType.Bits16, kUnits, start, values.Binary(ModelOperation.Subtract, endPos, start));
            return isString ? values.TextOf(arr) : arr;
        }

        StepPlace more = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Not(values.Equal(i, zero)), more, done);
        done.Step = new ReturnStep(SliceFrom(zero));

        ModelValue at = values.Binary(ModelOperation.Subtract, i, one);
        ModelValue ch = values.Element(kUnits, at);
        StepPlace isSlash = more.Below(), notSlash = more.Below();
        more.Step = new ChoiceStep(values.Equal(ch, slash), isSlash, notSlash);
        isSlash.Step = new ReturnStep(SliceFrom(i));

        StepPlace firstDot = notSlash.Below(), onward = notSlash.Below();
        notSlash.Step = new ChoiceStep(values.And(values.Not(seenDot), values.Equal(ch, dot)), firstDot, onward);
        firstDot.Step = new NextStep(loop, [at, at, values.True]);
        onward.Step = new NextStep(loop, [at, endPos, seenDot]);

        body.Step = loop;
        return new MethodModel(method, parameters, ioType, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildPathTrimEndingDirectorySeparatorSpan(CilMethod method)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits16);
        ModelValue path = values.Variable(arrayType, "path");
        ModelValue len = values.Length(path);
        ModelValue one = values.Literal(32, 1);
        ModelValue prev = values.Binary(ModelOperation.Subtract, len, one);
        ModelValue hasTrailing = values.And(
            values.Compare(ModelOperation.UnsignedLess, one, len),
            values.Equal(values.Element(path, prev), values.Literal(16, '/')));

        var root = new StepPlace(null);
        StepPlace trim = root.Below(), keep = root.Below();
        root.Step = new ChoiceStep(hasTrailing, trim, keep);
        trim.Step = new ReturnStep(SliceArray(values, ModelType.Bits16, path, values.Literal(32, 0), prev));
        keep.Step = new ReturnStep(path);

        ModelValue[] parameters = [path];
        return new MethodModel(method, parameters, arrayType, root, parameters, [], false, false, [], []);
    }

    // ---- caller-side dispatch (CallOfText / CallOfMemoryExtensions / CallOfPath) ----------

    private ModelValue? InvokeDirectModel(CilMethod target, ModelValue[] args, CilInstruction instruction, ref StepPlace? place, CodeState? state = null, ModelValue?[]? places = null)
        => place is null ? null : Search(target, args, instruction, ref place, state, places);

    private void PushSlicedSpanResult(ModelValue source, ModelValue array, CilType returnType, CilInstruction instruction, CodeState state)
    {
        bool sourceImmutable = IsImmutable(source);
        Make(array, returnType, instruction, state);
        int sliceVar = state.Stack[^1].Place!.Variable;
        _slices.Add(sliceVar);
        if (sourceImmutable)
        {
            _immutableArrays.Add(sliceVar);
        }
        else
        {
            _partsOf.Add(array.Type);
            if (source.Place is { } sp) _slicedFrom.Add(sp.Variable);
            NoteCopyOfPart(sliceVar, source.Place, state, instruction);
        }
    }

    /// <summary>Caller-side dispatch for proven-ASCII <c>string.ToLowerInvariant</c>/<c>ToUpperInvariant</c>, <c>string.Trim*</c>, and <c>string.IndexOfAny</c>/<c>LastIndexOfAny</c>.</summary>
    private bool? CallOfStringOp(CilMethod callee, CilType[] types, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (CallOfAsciiStringInvariant(callee, instruction, state, ref place) is { } asciiCased) return asciiCased;
        if (callee.IsStatic || StringTextModel(callee) is null) return null;

        if (TryTrimKind(callee.Name) is not null)
        {
            ModelValue[] callArgs;
            if (types.Length == 0)
            {
                ModelValue self = PopText(state, instruction);
                callArgs = [self];
            }
            else if (types[0].Is(PrimitiveTypeCode.Char))
            {
                ModelValue trimChar = _values.Resize(PopNumber(state, instruction), 16, signed: false);
                ModelValue self = PopText(state, instruction);
                callArgs = [self, trimChar];
            }
            else if (types[0].Kind == CilTypeKind.Array)
            {
                ModelValue rawArr = Pop(state, instruction);
                ModelValue self = PopText(state, instruction);
                bool mayBeNull = callee.Parameters[1].MayBeNull;
                ModelValue arrArg;
                if (rawArr == _null)
                {
                    if (!mayBeNull) throw Refuse($"the method {callee.Display}", instruction);
                    arrArg = _values.None(OptionalCharArray);
                }
                else
                {
                    ModelValue val = Read(state, rawArr, instruction);
                    if (val.Type == OptionalCharArray) arrArg = val;
                    else if (val.Type == ModelType.ArrayOf(ModelType.Bits16)) arrArg = mayBeNull ? _values.Some(val) : val;
                    else throw Refuse($"the method {callee.Display}", instruction);
                }
                callArgs = [self, arrArg];
            }
            else
            {
                ModelValue span = SpanOf(Pop(state, instruction), state, instruction);
                ModelValue self = PopText(state, instruction);
                callArgs = [self, Read(state, span, instruction)];
            }

            if (InvokeDirectModel(callee, callArgs, instruction, ref place) is not { } result) return false;
            Push(state, result);
            return true;
        }

        if (callee.Name is "IndexOfAny" or "LastIndexOfAny")
        {
            ModelValue? count = types.Length >= 3 ? PopNumber(state, instruction) : null;
            ModelValue? startIndex = types.Length >= 2 ? PopNumber(state, instruction) : null;
            ModelValue rawAnyOf = Pop(state, instruction);
            ModelValue self = PopText(state, instruction);

            bool mayBeNull = callee.Parameters[1].MayBeNull;
            if (place is null) return false;
            ModelValue anyOfArg;
            if (rawAnyOf == _null)
            {
                if (!mayBeNull)
                {
                    if (!Fails(_values.IsNull(self), "System.NullReferenceException", ref place)) return false;
                    if (place is null) return true;
                    return Fails(_values.True, "System.ArgumentNullException", ref place);
                }
                anyOfArg = _values.None(OptionalCharArray);
            }
            else
            {
                ModelValue val = Read(state, rawAnyOf, instruction);
                if (val.Type == OptionalCharArray)
                {
                    if (mayBeNull)
                    {
                        anyOfArg = val;
                    }
                    else
                    {
                        if (!Fails(_values.IsNull(self), "System.NullReferenceException", ref place)) return false;
                        if (place is null) return true;
                        if (!Fails(_values.IsNone(val), "System.ArgumentNullException", ref place)) return false;
                        if (place is null) return true;
                        anyOfArg = _values.Content(val);
                    }
                }
                else if (val.Type == ModelType.ArrayOf(ModelType.Bits16))
                {
                    anyOfArg = mayBeNull ? _values.Some(val) : val;
                }
                else
                {
                    throw Refuse($"the method {callee.Display}", instruction);
                }
            }

            List<ModelValue> args = [self, anyOfArg];
            if (startIndex is not null) args.Add(startIndex);
            if (count is not null) args.Add(count);

            if (InvokeDirectModel(callee, [.. args], instruction, ref place) is not { } result) return false;
            Push(state, result);
            return true;
        }

        return null;
    }

    /// <summary>Caller-side dispatch for <c>MemoryExtensions.Trim*</c>, preserving slice-aliasing tracking.</summary>
    private bool? CallOfMemoryTrim(CilMethod callee, CilType[] types, CilType returns, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        // Anybody can write a method with the name Trim, and hand it over as a delegate.
        if (callee.TypeName != "System.MemoryExtensions" || callee.Assembly.Name != "System.Private.CoreLib" || TryTrimKind(callee.Name) is null || MemoryTrimOrWhiteSpaceModel(callee) is null) return null;

        ModelValue[] callArgs;
        ModelValue source;
        if (types.Length == 1)
        {
            source = SpanOf(Pop(state, instruction), state, instruction);
            callArgs = [Read(state, source, instruction)];
        }
        else if (CodeTypes.ElementOfSpan(types[1]) is not null)
        {
            ModelValue trimSpan = SpanOf(Pop(state, instruction), state, instruction);
            source = SpanOf(Pop(state, instruction), state, instruction);
            callArgs = [Read(state, source, instruction), Read(state, trimSpan, instruction)];
        }
        else
        {
            CilType elemType = callee.TypeArguments is [var arg] ? arg : types[1];
            ModelValue trimElem = Narrow(state, Pop(state, instruction), elemType, instruction);
            source = SpanOf(Pop(state, instruction), state, instruction);
            callArgs = [Read(state, source, instruction), trimElem];
        }

        if (InvokeDirectModel(callee, callArgs, instruction, ref place) is not { } result) return false;
        PushSlicedSpanResult(source, result, returns, instruction, state);
        return true;
    }

    /// <summary>Caller-side dispatch for Unix lexical <c>System.IO.Path</c> helpers returning <c>ReadOnlySpan&lt;char&gt;</c> (propagating slice aliasing).</summary>
    private bool? CallOfPath(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!callee.IsStatic || callee.Assembly.Name != "System.Private.CoreLib" || callee.TypeName != "System.IO.Path")
            return null;
        if (callee.Name is not ("GetFileName" or "GetExtension" or "GetFileNameWithoutExtension" or "TrimEndingDirectorySeparator"))
            return null;
        if (callee.Signature.ParameterTypes is not [var arg]) return null;
        if (!IsString(arg) && !IsCharReadOnlySpan(arg)) return null;

        if (!IsUnixPath(callee.Assembly, callee.DeclaringType))
            throw Refuse($"the method {callee.Display} on a non-Unix platform", instruction);

        if (!IsCharReadOnlySpan(arg)) return null; // string overloads dispatch cleanly through Call -> PathLexicalModel.

        ModelValue source = SpanOf(Pop(state, instruction), state, instruction);
        if (InvokeDirectModel(callee, [Read(state, source, instruction)], instruction, ref place) is not { } result) return false;
        PushSlicedSpanResult(source, result, callee.Signature.ReturnType, instruction, state);
        return true;
    }
}
