// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Exact loop models for <c>System.MemoryExtensions</c> search and comparison methods over primitive integral, <c>bool</c>, <c>char</c>, <c>string</c>, and enum spans, and for <c>Array.IndexOf</c> and <c>LastIndexOf</c>.
/// The runtime implementations rely on <c>MemoryMarshal</c>, <c>Unsafe</c>, and SIMD vectorization, so each supported overload gets a direct <c>Dotnet.loop</c> model with identical semantics.
/// Floating-point types (<c>double</c>, <c>float</c>, <c>Half</c>), <c>decimal</c>, other reference types, and custom <c>IEquatable&lt;T&gt;</c> structs stay refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const ulong NotFound = 0xFFFF_FFFFul;
    private const string ArrayType = "System.Array";

    /// <summary>Returns a direct model for a supported <c>System.MemoryExtensions</c> search/comparison method, or null to translate normally (which refuses intrinsics/unsafe IL).</summary>
    private static MethodModel? SpanSearchModel(CilMethod method)
    {
        if (!method.IsStatic || method.Assembly.Name != "System.Private.CoreLib" || method.TypeName is not ("System.MemoryExtensions" or ArrayType))
            return null;
        if (method.TypeArguments is not [var elemArg] || TrySearchElement(elemArg) is not { } elemModel)
            return null;

        CilType[] types = [.. method.Signature.ParameterTypes];
        if (method.TypeName == ArrayType)
        {
            return method.Name is "IndexOf" or "LastIndexOf" && types is [{ Kind: CilTypeKind.Array } searched, var one] && searched.Element!.SameAs(elemArg) && one.SameAs(elemArg)
                ? BuildScanValues(method, ModelType.ArrayOf(elemModel), elemModel, 1, except: false, fromEnd: method.Name == "LastIndexOf", returnBool: false) : null;
        }
        if (types.Length < 2 || CodeTypes.ElementOfSpan(types[0]) is not { } s0 || !s0.SameAs(elemArg))
            return null;

        ModelType spanType = ModelType.ArrayOf(elemModel);
        if (types.Length == 2 && types[1].SameAs(elemArg))
        {
            return method.Name switch
            {
                "IndexOf" => BuildScanValues(method, spanType, elemModel, 1, except: false, fromEnd: false, returnBool: false),
                "LastIndexOf" => BuildScanValues(method, spanType, elemModel, 1, except: false, fromEnd: true, returnBool: false),
                "Contains" => BuildScanValues(method, spanType, elemModel, 1, except: false, fromEnd: false, returnBool: true),
                "IndexOfAnyExcept" => BuildScanValues(method, spanType, elemModel, 1, except: true, fromEnd: false, returnBool: false),
                "LastIndexOfAnyExcept" => BuildScanValues(method, spanType, elemModel, 1, except: true, fromEnd: true, returnBool: false),
                "ContainsAnyExcept" => BuildScanValues(method, spanType, elemModel, 1, except: true, fromEnd: false, returnBool: true),
                "StartsWith" => BuildEdgeSingle(method, spanType, elemModel, atEnd: false),
                "EndsWith" => BuildEdgeSingle(method, spanType, elemModel, atEnd: true),
                _ => null,
            };
        }

        if (types.Length is 3 or 4 && types.Skip(1).All(t => t.SameAs(elemArg)))
        {
            int arity = types.Length - 1;
            return method.Name switch
            {
                "IndexOfAny" => BuildScanValues(method, spanType, elemModel, arity, except: false, fromEnd: false, returnBool: false),
                "LastIndexOfAny" => BuildScanValues(method, spanType, elemModel, arity, except: false, fromEnd: true, returnBool: false),
                "ContainsAny" => BuildScanValues(method, spanType, elemModel, arity, except: false, fromEnd: false, returnBool: true),
                "IndexOfAnyExcept" => BuildScanValues(method, spanType, elemModel, arity, except: true, fromEnd: false, returnBool: false),
                "LastIndexOfAnyExcept" => BuildScanValues(method, spanType, elemModel, arity, except: true, fromEnd: true, returnBool: false),
                "ContainsAnyExcept" => BuildScanValues(method, spanType, elemModel, arity, except: true, fromEnd: false, returnBool: true),
                _ => null,
            };
        }

        if (types.Length == 2 && CodeTypes.ElementOfSpan(types[1]) is { } s1 && s1.SameAs(elemArg))
        {
            return method.Name switch
            {
                "SequenceEqual" => BuildSequenceEqual(method, spanType),
                "StartsWith" => BuildSpanEdge(method, spanType, atEnd: false),
                "EndsWith" => BuildSpanEdge(method, spanType, atEnd: true),
                "IndexOf" => BuildSubsequence(method, spanType, fromEnd: false),
                "LastIndexOf" => BuildSubsequence(method, spanType, fromEnd: true),
                "IndexOfAny" => BuildScanSpan(method, spanType, except: false, fromEnd: false, returnBool: false),
                "LastIndexOfAny" => BuildScanSpan(method, spanType, except: false, fromEnd: true, returnBool: false),
                "ContainsAny" => BuildScanSpan(method, spanType, except: false, fromEnd: false, returnBool: true),
                "IndexOfAnyExcept" => BuildScanSpan(method, spanType, except: true, fromEnd: false, returnBool: false),
                "LastIndexOfAnyExcept" => BuildScanSpan(method, spanType, except: true, fromEnd: true, returnBool: false),
                "ContainsAnyExcept" => BuildScanSpan(method, spanType, except: true, fromEnd: false, returnBool: true),
                _ => null,
            };
        }

        return null;
    }

    /// <summary>A step that calls a method of .NET with such a model, and what it returns.</summary>
    /// <param name="search">The method.</param>
    /// <param name="arguments">What is in its arguments.</param>
    /// <param name="instruction">The call.</param>
    /// <param name="place">Where the step goes.</param>
    /// <param name="state">What the variables and the stack hold. It is needed when the model is right under conditions only, as the next one.</param>
    /// <param name="places">The arguments themselves, for those that the code of this method has somewhere, and null for what only this call has: what is in a text, or a new array.</param>
    private ModelValue Search(CilMethod search, ModelValue[] arguments, CilInstruction instruction, ref StepPlace place, CodeState? state = null, ModelValue?[]? places = null)
    {
        MethodModel model = ModelOfOneThatKeepsNothing(search, instruction);
        if (state is not null && places is not null)
        {
            TakeConditionsOf(search, model, places, state, instruction);
            NoteWritesOf(search, model, places, state, instruction);
        }
        else if (model.WrittenPlaces.Count > 0 || model.Apart.Count > 0 || model.SteadyInterfaces.Count > 0 || model.NeedsUsualKeys) throw Refuse(OnePlace, instruction);
        if (_handled.Count > 0) RequireNothingCaught(ThrownBy(model), instruction);
        if (_handled.Count > 0) RequireRoom(model, instruction);
        _callIsHarmless = !HasEffect(model);
        ModelValue result = _values.Variable(model.Result, null);
        StepPlace rest = place.Below();
        place.Step = new CallStep(search, arguments, result, rest);
        place = rest;
        return result;
    }

    /// <summary>
    /// The number of the first or last element with a value, or -1. <c>Array.IndexOf</c> and the methods of <c>List</c> ask the default comparer of .NET, and for the types here that is equality.
    /// </summary>
    /// <param name="name"><c>IndexOf</c> or <c>LastIndexOf</c>.</param>
    /// <param name="callee">The method that the code calls.</param>
    /// <param name="element">The type of the elements.</param>
    /// <param name="content">The elements.</param>
    /// <param name="wanted">The value.</param>
    /// <param name="instruction">The call.</param>
    /// <param name="place">Where the step goes.</param>
    private ModelValue NumberOf(string name, CilMethod callee, CilType element, ModelValue content, ModelValue wanted, CilInstruction instruction, ref StepPlace place)
    {
        CodeAssembly core = callee.Assembly;
        if (content.Type.Element != wanted.Type || TrySearchElement(element) != wanted.Type || !core.TryFindType(ArrayType, out TypeDefinitionHandle type)) throw Refuse($"the method {callee.Display}", instruction);
        var context = new CilContext([], [element]);
        CilMethod search = core.Metadata.GetTypeDefinition(type).GetMethods()
            .Where(m => core.Metadata.StringComparer.Equals(core.Metadata.GetMethodDefinition(m).Name, name) && core.Metadata.GetMethodDefinition(m).GetGenericParameters().Count == 1)
            .Select(m => new CilMethod(core, m, context)).Single(static m => m.Signature.ParameterTypes.Length == 2);
        return Search(search, [content, wanted], instruction, ref place);
    }

    private static ModelType? TrySearchElement(CilType type)
    {
        CilType under = CodeTypes.Underlying(type);
        if (under.Kind == CilTypeKind.Primitive && under.Primitive is PrimitiveTypeCode.Boolean
            or PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte
            or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.Char
            or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32
            or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64)
            return CodeTypes.Of(under);
        return IsWideType(under) ? ModelType.Bits128 : IsString(under) ? ModelType.Characters : null;
    }

    private static MethodModel BuildEdgeSingle(CilMethod method, ModelType spanType, ModelType elemType, bool atEnd)
    {
        var values = new ModelValues();
        ModelValue span = values.Variable(spanType, "span");
        ModelValue target = values.Variable(elemType, "value");
        ModelValue len = values.Length(span);
        ModelValue index = atEnd ? values.Binary(ModelOperation.Subtract, len, values.Literal(32, 1)) : values.Literal(32, 0);
        ModelValue answer = values.And(values.Not(values.Equal(len, values.Literal(32, 0))), values.Equal(values.Element(span, index), target));
        var root = new StepPlace(null) { Step = new ReturnStep(answer) };
        ModelValue[] parameters = [span, target];
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildScanValues(CilMethod method, ModelType spanType, ModelType elemType, int arity, bool except, bool fromEnd, bool returnBool)
    {
        var values = new ModelValues();
        ModelValue span = values.Variable(spanType, "span");
        ModelValue[] targets = [.. Enumerable.Range(0, arity).Select(i => values.Variable(elemType, arity == 1 ? "value" : $"value{i}"))];
        ModelValue[] parameters = [span, .. targets];
        ModelType resultType = returnBool ? ModelType.Bool : ModelType.Bits32;

        var root = new StepPlace(null);
        var loop = new LoopStep(0, root);
        ModelValue kSpan = values.Variable(spanType, "span");
        loop.Kept.Add(new LoopVariable(kSpan, span, 0, []));
        ModelValue[] kTargets = new ModelValue[arity];
        for (int i = 0; i < arity; i++)
        {
            kTargets[i] = values.Variable(elemType, targets[i].Name);
            loop.Kept.Add(new LoopVariable(kTargets[i], targets[i], i + 1, []));
        }
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        ModelValue initial = fromEnd ? values.Length(span) : values.Literal(32, 0);
        loop.State.Add(new LoopVariable(idx, initial, arity + 1, []));

        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        ModelValue condMore = fromEnd
            ? values.Not(values.Equal(idx, zero))
            : values.Compare(ModelOperation.UnsignedLess, idx, values.Length(kSpan));
        ModelValue at = fromEnd ? values.Binary(ModelOperation.Subtract, idx, one) : idx;
        ModelValue nextIdx = fromEnd ? at : values.Binary(ModelOperation.Add, idx, one);
        ModelValue elem = values.Element(kSpan, at);
        ModelValue matched = values.Equal(elem, kTargets[0]);
        for (int i = 1; i < arity; i++) matched = values.Or(matched, values.Equal(elem, kTargets[i]));
        if (except) matched = values.Not(matched);

        StepPlace inBounds = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(condMore, inBounds, done);
        done.Step = new ReturnStep(returnBool ? values.False : values.Literal(32, NotFound));

        StepPlace found = inBounds.Below(), onward = inBounds.Below();
        inBounds.Step = new ChoiceStep(matched, found, onward);
        found.Step = new ReturnStep(returnBool ? values.True : at);
        onward.Step = new NextStep(loop, [nextIdx]);

        root.Step = loop;
        return new MethodModel(method, parameters, resultType, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildSequenceEqual(CilMethod method, ModelType spanType)
    {
        var values = new ModelValues();
        ModelValue first = values.Variable(spanType, "first");
        ModelValue second = values.Variable(spanType, "second");
        ModelValue[] parameters = [first, second];

        var root = new StepPlace(null);
        StepPlace sameLen = root.Below(), diffLen = root.Below();
        root.Step = new ChoiceStep(values.Equal(values.Length(first), values.Length(second)), sameLen, diffLen);
        diffLen.Step = new ReturnStep(values.False);

        var loop = new LoopStep(0, root);
        ModelValue kFirst = values.Variable(spanType, "first");
        ModelValue kSecond = values.Variable(spanType, "second");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kFirst, first, 0, []));
        loop.Kept.Add(new LoopVariable(kSecond, second, 1, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 2, []));

        StepPlace inBounds = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, values.Length(kFirst)), inBounds, done);
        done.Step = new ReturnStep(values.True);

        StepPlace eq = inBounds.Below(), neq = inBounds.Below();
        inBounds.Step = new ChoiceStep(values.Equal(values.Element(kFirst, idx), values.Element(kSecond, idx)), eq, neq);
        eq.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1))]);
        neq.Step = new ReturnStep(values.False);

        sameLen.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildSpanEdge(CilMethod method, ModelType spanType, bool atEnd)
    {
        var values = new ModelValues();
        ModelValue span = values.Variable(spanType, "span");
        ModelValue value = values.Variable(spanType, "value");
        ModelValue[] parameters = [span, value];

        var root = new StepPlace(null);
        StepPlace tooShort = root.Below(), longEnough = root.Below();
        root.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, values.Length(span), values.Length(value)), tooShort, longEnough);
        tooShort.Step = new ReturnStep(values.False);

        var loop = new LoopStep(0, root);
        ModelValue kSpan = values.Variable(spanType, "span");
        ModelValue kValue = values.Variable(spanType, "value");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kSpan, span, 0, []));
        loop.Kept.Add(new LoopVariable(kValue, value, 1, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 2, []));

        ModelValue spanAt = atEnd
            ? values.Binary(ModelOperation.Add, values.Binary(ModelOperation.Subtract, values.Length(kSpan), values.Length(kValue)), idx)
            : idx;

        StepPlace inBounds = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, values.Length(kValue)), inBounds, done);
        done.Step = new ReturnStep(values.True);

        StepPlace eq = inBounds.Below(), neq = inBounds.Below();
        inBounds.Step = new ChoiceStep(values.Equal(values.Element(kSpan, spanAt), values.Element(kValue, idx)), eq, neq);
        eq.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1))]);
        neq.Step = new ReturnStep(values.False);

        longEnough.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildSubsequence(CilMethod method, ModelType spanType, bool fromEnd)
    {
        var values = new ModelValues();
        ModelValue span = values.Variable(spanType, "span");
        ModelValue value = values.Variable(spanType, "value");
        ModelValue[] parameters = [span, value];
        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);

        var root = new StepPlace(null);
        StepPlace tooShort = root.Below(), longEnough = root.Below();
        root.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, values.Length(span), values.Length(value)), tooShort, longEnough);
        tooShort.Step = new ReturnStep(values.Literal(32, NotFound));

        ModelValue limit = values.Binary(ModelOperation.Subtract, values.Length(span), values.Length(value));
        var loop = new LoopStep(0, root);
        ModelValue kSpan = values.Variable(spanType, "span");
        ModelValue kValue = values.Variable(spanType, "value");
        ModelValue kLimit = values.Variable(ModelType.Bits32, "limit");
        ModelValue pos = values.Variable(ModelType.Bits32, "pos");
        ModelValue j = values.Variable(ModelType.Bits32, "j");
        loop.Kept.Add(new LoopVariable(kSpan, span, 0, []));
        loop.Kept.Add(new LoopVariable(kValue, value, 1, []));
        loop.Kept.Add(new LoopVariable(kLimit, limit, 2, []));
        loop.State.Add(new LoopVariable(pos, fromEnd ? limit : zero, 3, []));
        loop.State.Add(new LoopVariable(j, zero, 4, []));

        // When j == value.Length, pos is a complete match (including value.Length == 0: 0 for IndexOf, span.Length for LastIndexOf).
        StepPlace found = loop.Round.Below(), checking = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Equal(j, values.Length(kValue)), found, checking);
        found.Step = new ReturnStep(pos);

        StepPlace matchElem = checking.Below(), mismatch = checking.Below();
        checking.Step = new ChoiceStep(values.Equal(values.Element(kSpan, values.Binary(ModelOperation.Add, pos, j)), values.Element(kValue, j)), matchElem, mismatch);
        matchElem.Step = new NextStep(loop, [pos, values.Binary(ModelOperation.Add, j, one)]);

        StepPlace nextPosPlace = mismatch.Below(), notFoundPlace = mismatch.Below();
        ModelValue hasMore = fromEnd ? values.Not(values.Equal(pos, zero)) : values.Compare(ModelOperation.UnsignedLess, pos, kLimit);
        ModelValue nextPos = fromEnd ? values.Binary(ModelOperation.Subtract, pos, one) : values.Binary(ModelOperation.Add, pos, one);
        mismatch.Step = new ChoiceStep(hasMore, nextPosPlace, notFoundPlace);
        nextPosPlace.Step = new NextStep(loop, [nextPos, zero]);
        notFoundPlace.Step = new ReturnStep(values.Literal(32, NotFound));

        longEnough.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bits32, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildScanSpan(CilMethod method, ModelType spanType, bool except, bool fromEnd, bool returnBool)
    {
        var values = new ModelValues();
        ModelValue span = values.Variable(spanType, "span");
        ModelValue candidates = values.Variable(spanType, "values");
        ModelValue[] parameters = [span, candidates];
        ModelType resultType = returnBool ? ModelType.Bool : ModelType.Bits32;
        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        ModelValue miss = returnBool ? values.False : values.Literal(32, NotFound);

        var root = new StepPlace(null);
        StepPlace emptySpan = root.Below(), nonEmptySpan = root.Below();
        root.Step = new ChoiceStep(values.Equal(values.Length(span), zero), emptySpan, nonEmptySpan);
        emptySpan.Step = new ReturnStep(miss);

        StepPlace emptyCand = nonEmptySpan.Below(), bothNonEmpty = nonEmptySpan.Below();
        nonEmptySpan.Step = new ChoiceStep(values.Equal(values.Length(candidates), zero), emptyCand, bothNonEmpty);
        emptyCand.Step = new ReturnStep(!except ? miss : returnBool ? values.True : fromEnd ? values.Binary(ModelOperation.Subtract, values.Length(span), one) : zero);

        var loop = new LoopStep(0, root);
        ModelValue kSpan = values.Variable(spanType, "span");
        ModelValue kCand = values.Variable(spanType, "values");
        ModelValue pos = values.Variable(ModelType.Bits32, "pos");
        ModelValue j = values.Variable(ModelType.Bits32, "j");
        loop.Kept.Add(new LoopVariable(kSpan, span, 0, []));
        loop.Kept.Add(new LoopVariable(kCand, candidates, 1, []));
        loop.State.Add(new LoopVariable(pos, fromEnd ? values.Binary(ModelOperation.Subtract, values.Length(span), one) : zero, 2, []));
        loop.State.Add(new LoopVariable(j, zero, 3, []));

        ModelValue eq = values.Equal(values.Element(kSpan, pos), values.Element(kCand, j));
        ModelValue nextJ = values.Binary(ModelOperation.Add, j, one);
        ModelValue moreJ = values.Compare(ModelOperation.UnsignedLess, nextJ, values.Length(kCand));
        ModelValue nextPos = fromEnd ? values.Binary(ModelOperation.Subtract, pos, one) : values.Binary(ModelOperation.Add, pos, one);
        ModelValue morePos = fromEnd ? values.Not(values.Equal(pos, zero)) : values.Compare(ModelOperation.UnsignedLess, nextPos, values.Length(kSpan));

        if (!except)
        {
            StepPlace hit = loop.Round.Below(), notEq = loop.Round.Below();
            loop.Round.Step = new ChoiceStep(eq, hit, notEq);
            hit.Step = new ReturnStep(returnBool ? values.True : pos);

            StepPlace tryNextJ = notEq.Below(), endCand = notEq.Below();
            notEq.Step = new ChoiceStep(moreJ, tryNextJ, endCand);
            tryNextJ.Step = new NextStep(loop, [pos, nextJ]);

            StepPlace tryNextPos = endCand.Below(), endSpan = endCand.Below();
            endCand.Step = new ChoiceStep(morePos, tryNextPos, endSpan);
            tryNextPos.Step = new NextStep(loop, [nextPos, zero]);
            endSpan.Step = new ReturnStep(miss);
        }
        else
        {
            StepPlace excluded = loop.Round.Below(), notEq = loop.Round.Below();
            loop.Round.Step = new ChoiceStep(eq, excluded, notEq);

            StepPlace tryNextPos = excluded.Below(), endSpan = excluded.Below();
            excluded.Step = new ChoiceStep(morePos, tryNextPos, endSpan);
            tryNextPos.Step = new NextStep(loop, [nextPos, zero]);
            endSpan.Step = new ReturnStep(miss);

            StepPlace tryNextJ = notEq.Below(), foundExcept = notEq.Below();
            notEq.Step = new ChoiceStep(moreJ, tryNextJ, foundExcept);
            tryNextJ.Step = new NextStep(loop, [pos, nextJ]);
            foundExcept.Step = new ReturnStep(returnBool ? values.True : pos);
        }

        bothNonEmpty.Step = loop;
        return new MethodModel(method, parameters, resultType, root, parameters, [], false, false, [], []);
    }
}
