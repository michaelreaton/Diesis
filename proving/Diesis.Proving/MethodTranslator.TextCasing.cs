// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Direct, 100% ICU- and OS-independent models for <c>System.Text.Ascii</c> (<c>IsValid</c>, <c>Equals</c>,
/// <c>EqualsIgnoreCase</c>, <c>ToLower</c>, <c>ToUpper</c>, <c>ToLowerInPlace</c>, <c>ToUpperInPlace</c>,
/// <c>FromUtf16</c>, <c>ToUtf16</c>), plus call-site modeling of <c>char</c>/<c>string</c>/<c>MemoryExtensions</c>
/// <c>ToLowerInvariant</c> and <c>ToUpperInvariant</c> strictly when the input is proved ASCII (<c>&lt;= 0x7F</c>).
/// Unconstrained or non-ASCII <c>ToLowerInvariant</c>/<c>ToUpperInvariant</c> calls stay refused because non-ASCII
/// results depend on host ICU/NLS vs <c>DOTNET_SYSTEM_GLOBALIZATION_INVARIANT</c>.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const ulong OperationStatusDone = 0;
    private const ulong OperationStatusDestinationTooSmall = 1;
    private const ulong OperationStatusInvalidData = 3;

    private enum AsciiCaseMode
    {
        Preserve,
        ToLower,
        ToUpper,
    }

    // ---- shared ASCII element mapping -----------------------------------------------------

    private static ModelValue BuildAsciiCaseExpr(ModelValues values, ModelValue elem, int width, bool toUpper)
    {
        ModelValue inLetters = values.Compare(
            ModelOperation.UnsignedLess,
            values.Binary(ModelOperation.Subtract, elem, values.Literal(width, toUpper ? 'a' : 'A')),
            values.Literal(width, 26));
        ulong delta = width == 8 ? unchecked((byte)(toUpper ? -32 : 32)) : unchecked((ushort)(toUpper ? -32 : 32));
        return values.Select(inLetters, values.Binary(ModelOperation.Add, elem, values.Literal(width, delta)), elem);
    }

    private static ModelValue ConvertAsciiElement(ModelValues values, ModelValue elem, int srcWidth, int dstWidth, AsciiCaseMode mode)
    {
        ModelValue mapped = mode switch
        {
            AsciiCaseMode.ToLower => BuildAsciiCaseExpr(values, elem, srcWidth, toUpper: false),
            AsciiCaseMode.ToUpper => BuildAsciiCaseExpr(values, elem, srcWidth, toUpper: true),
            _ => elem,
        };
        return srcWidth == dstWidth ? mapped : values.Resize(mapped, dstWidth, signed: false);
    }

    private static bool TryAsciiSpanWidth(CilType type, bool requireWritable, out int width)
    {
        width = 0;
        if (type.Kind != CilTypeKind.Generic) return false;
        string? container = type.Element?.Text;
        if (requireWritable ? container != "System.Span`1" : container is not ("System.ReadOnlySpan`1" or "System.Span`1"))
            return false;
        if (type.Arguments is not [var elem]) return false;
        if (elem.Is(PrimitiveTypeCode.Byte)) { width = 8; return true; }
        if (elem.Is(PrimitiveTypeCode.Char)) { width = 16; return true; }
        return false;
    }

    // ---- System.Text.Ascii direct models --------------------------------------------------

    private static MethodModel? AsciiTextModel(CilMethod method)
    {
        if (!method.IsStatic || method.TypeArguments.Count != 0) return null;
        CilType[] types = [.. method.Signature.ParameterTypes];

        if (method.Name == "IsValid" && types is [var only] && TryAsciiSpanWidth(only, requireWritable: false, out int validWidth)
            && only.Element!.Text == "System.ReadOnlySpan`1")
        {
            return BuildAsciiIsValidSpan(method, validWidth);
        }

        if (method.Name is "Equals" or "EqualsIgnoreCase" && types is [var leftType, var rightType]
            && leftType.Element?.Text == "System.ReadOnlySpan`1" && rightType.Element?.Text == "System.ReadOnlySpan`1"
            && TryAsciiSpanWidth(leftType, requireWritable: false, out int leftWidth)
            && TryAsciiSpanWidth(rightType, requireWritable: false, out int rightWidth))
        {
            return BuildAsciiEquals(method, leftWidth, rightWidth, ignoreCase: method.Name == "EqualsIgnoreCase");
        }

        if (method.Name is "ToLowerInPlace" or "ToUpperInPlace" && types is [var inPlaceType, { IsPlace: true } outCount]
            && TryAsciiSpanWidth(inPlaceType, requireWritable: true, out int inPlaceWidth)
            && outCount.Element!.Is(PrimitiveTypeCode.Int32))
        {
            return BuildAsciiInPlace(method, inPlaceWidth, toUpper: method.Name == "ToUpperInPlace");
        }

        if (types is [var srcType, var dstType, { IsPlace: true } writtenType]
            && srcType.Element?.Text == "System.ReadOnlySpan`1"
            && TryAsciiSpanWidth(srcType, requireWritable: false, out int srcWidth)
            && TryAsciiSpanWidth(dstType, requireWritable: true, out int dstWidth)
            && writtenType.Element!.Is(PrimitiveTypeCode.Int32))
        {
            if (method.Name is "ToLower" or "ToUpper")
                return BuildAsciiCopy(method, srcWidth, dstWidth, method.Name == "ToUpper" ? AsciiCaseMode.ToUpper : AsciiCaseMode.ToLower);
            if (method.Name == "FromUtf16" && srcWidth == 16 && dstWidth == 8)
                return BuildAsciiCopy(method, 16, 8, AsciiCaseMode.Preserve);
            if (method.Name == "ToUtf16" && srcWidth == 8 && dstWidth == 16)
                return BuildAsciiCopy(method, 8, 16, AsciiCaseMode.Preserve);
        }

        return null;
    }

    private static MethodModel BuildAsciiIsValidSpan(CilMethod method, int width)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits(width));
        ModelValue span = values.Variable(arrayType, "value");
        ModelValue[] parameters = [span];

        var root = new StepPlace(null);
        var loop = new LoopStep(0, root);
        ModelValue kSpan = values.Variable(arrayType, "src");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kSpan, span, 0, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 1, []));

        StepPlace more = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, values.Length(kSpan)), more, done);
        done.Step = new ReturnStep(values.True);

        StepPlace ok = more.Below(), bad = more.Below();
        more.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, values.Element(kSpan, idx), values.Literal(width, 0x80)), ok, bad);
        ok.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1))]);
        bad.Step = new ReturnStep(values.False);

        root.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildAsciiEquals(CilMethod method, int leftWidth, int rightWidth, bool ignoreCase)
    {
        var values = new ModelValues();
        ModelType leftArrayType = ModelType.ArrayOf(ModelType.Bits(leftWidth));
        ModelType rightArrayType = ModelType.ArrayOf(ModelType.Bits(rightWidth));
        ModelValue left = values.Variable(leftArrayType, "left");
        ModelValue right = values.Variable(rightArrayType, "right");
        ModelValue[] parameters = [left, right];

        var root = new StepPlace(null);
        StepPlace sameLen = root.Below(), diffLen = root.Below();
        root.Step = new ChoiceStep(values.Equal(values.Length(left), values.Length(right)), sameLen, diffLen);
        diffLen.Step = new ReturnStep(values.False);

        var loop = new LoopStep(0, root);
        ModelValue kLeft = values.Variable(leftArrayType, "a");
        ModelValue kRight = values.Variable(rightArrayType, "b");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        loop.Kept.Add(new LoopVariable(kLeft, left, 0, []));
        loop.Kept.Add(new LoopVariable(kRight, right, 1, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 2, []));

        StepPlace more = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, values.Length(kLeft)), more, done);
        done.Step = new ReturnStep(values.True);

        ModelValue a = values.Element(kLeft, idx);
        ModelValue b = values.Element(kRight, idx);
        ModelValue bothAscii = values.And(
            values.Compare(ModelOperation.UnsignedLess, a, values.Literal(leftWidth, 0x80)),
            values.Compare(ModelOperation.UnsignedLess, b, values.Literal(rightWidth, 0x80)));

        int cmpWidth = Math.Max(leftWidth, rightWidth);
        ModelValue aCmp = leftWidth == cmpWidth ? a : values.Resize(a, cmpWidth, signed: false);
        ModelValue bCmp = rightWidth == cmpWidth ? b : values.Resize(b, cmpWidth, signed: false);
        if (ignoreCase)
        {
            aCmp = BuildAsciiCaseExpr(values, aCmp, cmpWidth, toUpper: false);
            bCmp = BuildAsciiCaseExpr(values, bCmp, cmpWidth, toUpper: false);
        }

        StepPlace match = more.Below(), mismatch = more.Below();
        more.Step = new ChoiceStep(values.And(bothAscii, values.Equal(aCmp, bCmp)), match, mismatch);
        match.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1))]);
        mismatch.Step = new ReturnStep(values.False);

        sameLen.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bool, root, parameters, [], false, false, [], []);
    }

    private static MethodModel BuildAsciiCopy(CilMethod method, int srcWidth, int dstWidth, AsciiCaseMode mode)
    {
        var values = new ModelValues();
        ModelType srcArrayType = ModelType.ArrayOf(ModelType.Bits(srcWidth));
        ModelType dstArrayType = ModelType.ArrayOf(ModelType.Bits(dstWidth));
        ModelValue source = values.Variable(srcArrayType, "source");
        ModelValue destination = values.Variable(dstArrayType, "destination");
        ModelValue[] parameters = [source, destination];
        ModelValue?[] inputs = [source, destination, null];
        ModelType resultType = ModelType.TupleOf([ModelType.Bits32, dstArrayType, ModelType.Bits32]);

        ModelValue srcLen = values.Length(source);
        ModelValue dstLen = values.Length(destination);
        ModelValue lim = values.Select(values.Compare(ModelOperation.UnsignedLess, srcLen, dstLen), srcLen, dstLen);
        ModelValue endStatus = values.Select(
            values.Compare(ModelOperation.UnsignedLess, dstLen, srcLen),
            values.Literal(32, OperationStatusDestinationTooSmall),
            values.Literal(32, OperationStatusDone));

        var root = new StepPlace(null);
        var loop = new LoopStep(0, root);
        ModelValue kSrc = values.Variable(srcArrayType, "src");
        ModelValue kLim = values.Variable(ModelType.Bits32, "lim");
        ModelValue kEndStatus = values.Variable(ModelType.Bits32, "endStatus");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        ModelValue dst = values.Variable(dstArrayType, "dst");
        loop.Kept.Add(new LoopVariable(kSrc, source, 0, []));
        loop.Kept.Add(new LoopVariable(kLim, lim, 1, []));
        loop.Kept.Add(new LoopVariable(kEndStatus, endStatus, 2, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 3, []));
        loop.State.Add(new LoopVariable(dst, destination, 4, []));

        StepPlace more = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, kLim), more, done);
        done.Step = new ReturnStep(values.Tuple([kEndStatus, dst, idx]));

        ModelValue ch = values.Element(kSrc, idx);
        StepPlace valid = more.Below(), invalid = more.Below();
        more.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, ch, values.Literal(srcWidth, 0x80)), valid, invalid);
        invalid.Step = new ReturnStep(values.Tuple([values.Literal(32, OperationStatusInvalidData), dst, idx]));

        ModelValue mapped = ConvertAsciiElement(values, ch, srcWidth, dstWidth, mode);
        valid.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1)), values.SetElement(dst, idx, mapped)]);

        root.Step = loop;
        // Bytes can be shown as characters, and the count can lie among them.
        return new MethodModel(method, parameters, resultType, root, inputs, [1, 2], false, false, [new(0, [], 1, []), new(0, [], 2, []), new(1, [], 2, [])], [])
        {
            WrittenPlaces = [new WrittenPlace(1, []), new WrittenPlace(2, [])],
        };
    }

    private static MethodModel BuildAsciiInPlace(CilMethod method, int width, bool toUpper)
    {
        var values = new ModelValues();
        ModelType arrayType = ModelType.ArrayOf(ModelType.Bits(width));
        ModelValue value = values.Variable(arrayType, "value");
        ModelValue[] parameters = [value];
        ModelValue?[] inputs = [value, null];
        ModelType resultType = ModelType.TupleOf([ModelType.Bits32, arrayType, ModelType.Bits32]);

        var root = new StepPlace(null);
        var loop = new LoopStep(0, root);
        ModelValue kLen = values.Variable(ModelType.Bits32, "len");
        ModelValue idx = values.Variable(ModelType.Bits32, "i");
        ModelValue buf = values.Variable(arrayType, "buf");
        loop.Kept.Add(new LoopVariable(kLen, values.Length(value), 0, []));
        loop.State.Add(new LoopVariable(idx, values.Literal(32, 0), 1, []));
        loop.State.Add(new LoopVariable(buf, value, 2, []));

        StepPlace more = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, idx, kLen), more, done);
        done.Step = new ReturnStep(values.Tuple([values.Literal(32, OperationStatusDone), buf, idx]));

        ModelValue ch = values.Element(buf, idx);
        StepPlace valid = more.Below(), invalid = more.Below();
        more.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, ch, values.Literal(width, 0x80)), valid, invalid);
        invalid.Step = new ReturnStep(values.Tuple([values.Literal(32, OperationStatusInvalidData), buf, idx]));

        ModelValue mapped = BuildAsciiCaseExpr(values, ch, width, toUpper);
        valid.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, idx, values.Literal(32, 1)), values.SetElement(buf, idx, mapped)]);

        root.Step = loop;
        return new MethodModel(method, parameters, resultType, root, inputs, [0, 1], false, false, [new(0, [], 1, [])], [])
        {
            WrittenPlaces = [new WrittenPlace(0, []), new WrittenPlace(1, [])],
        };
    }

    // ---- proven-ASCII call-site casing for ToLowerInvariant / ToUpperInvariant ------------

    /// <summary>
    /// Handles <c>char.ToLowerInvariant(char)</c> and <c>char.ToUpperInvariant(char)</c> strictly when the argument is
    /// proved <c>&lt;= 0x7F</c> (where the CoreLib ASCII fast path runs before any globalization-mode check).
    /// Returns null otherwise so unconstrained or non-ASCII calls fall through to their original refusal.
    /// </summary>
    private bool? CallOfAsciiInvariant(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!callee.IsStatic || callee.Assembly.Name != "System.Private.CoreLib" || callee.TypeName != "System.Char")
            return null;
        if (callee.Name is not ("ToLowerInvariant" or "ToUpperInvariant")) return null;
        if (callee.Signature.ParameterTypes is not [var chType] || !chType.Is(PrimitiveTypeCode.Char)) return null;
        if (state.Stack.Count == 0) return null;

        ModelValue peek = state.Stack[^1];
        if (!peek.Type.IsBits) return null;
        if (!IsKnownAsciiChar(peek, place))
            return place is null ? false : null;

        ModelValue raw = PopNumber(state, instruction);
        ModelValue c16 = _values.Resize(raw, 16, signed: false);
        ModelValue mapped = BuildAsciiCaseExpr(_values, c16, 16, toUpper: callee.Name == "ToUpperInvariant");
        Push(state, _values.Resize(mapped, 32, signed: false));
        return true;
    }

    /// <summary>
    /// Handles <c>string.ToLowerInvariant()</c> and <c>string.ToUpperInvariant()</c> strictly when the string is
    /// a constant ASCII literal or proved all-ASCII on the current path (e.g. guarded by <c>System.Text.Ascii.IsValid</c>).
    /// Returns null otherwise so unconstrained or non-ASCII calls stay refused.
    /// </summary>
    private bool? CallOfAsciiStringInvariant(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.IsStatic || callee.Name is not ("ToLowerInvariant" or "ToUpperInvariant") || callee.Signature.ParameterTypes.Length != 0)
            return null;
        if (state.Stack.Count == 0) return null;

        ModelValue peek = OrNull(state.Stack[^1]);
        if (!IsCharacters(peek)) return null;
        bool toUpper = callee.Name == "ToUpperInvariant";

        // Constant string literal: fold only if null (throws NRE) or 100% ASCII; refuse non-ASCII constants.
        if (peek.Operation == ModelOperation.Text)
        {
            if (peek.Name is null)
            {
                Pop(state, instruction);
                return Fails(_values.True, "System.NullReferenceException", ref place);
            }
            if (!peek.Name.All(char.IsAscii)) return null;
            Pop(state, instruction);
            Push(state, _values.Characters(ConvertAsciiLiteral(peek.Name, toUpper)));
            return true;
        }

        if (place is null) return false;
        if (!IsKnownAsciiText(peek, place)) return null;

        ModelValue self = PopText(state, instruction);
        if (UnitsOf(self, ref place) is not { } units) return false;
        if (place is null) return true;

        CilMethod asciiConvert = FindAsciiCharConvert(callee.Assembly, toUpper ? "ToUpper" : "ToLower")
            ?? throw Refuse($"the method {callee.Display}", instruction);
        ModelValue fresh = _values.NewArray(ModelType.Bits16, _values.Length(units));
        if (InvokeDirectModel(asciiConvert, [units, fresh], instruction, ref place, state, [null, null, null]) is not { } callRes) return false;
        // It is as long as the text was.
        Push(state, _values.TextOf(_values.Part(callRes, 1)));
        return true;
    }

    /// <summary>
    /// Handles <c>MemoryExtensions.ToLowerInvariant(ReadOnlySpan&lt;char&gt;, Span&lt;char&gt;)</c> and
    /// <c>ToUpperInvariant</c> strictly when the source span is proved all-ASCII on the current path.
    /// </summary>
    private bool? CallOfAsciiMemoryInvariant(CilMethod callee, CilType[] types, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!callee.IsStatic || callee.TypeArguments.Count != 0 || callee.Name is not ("ToLowerInvariant" or "ToUpperInvariant"))
            return null;
        if (types is not [var srcType, var dstType] || !IsCharReadOnlySpan(srcType)
            || dstType is not { Kind: CilTypeKind.Generic, Element.Text: "System.Span`1" } || !dstType.Arguments[0].Is(PrimitiveTypeCode.Char))
            return null;
        if (state.Stack.Count < 2) return null;

        ModelValue? srcContent = TryPeekSpanContent(state.Stack[^2], state);
        if (srcContent is null || srcContent.Type != ModelType.ArrayOf(ModelType.Bits16)) return null;
        if (!IsKnownAsciiArray(srcContent, place))
            return place is null ? false : null;
        if (place is null) return false;

        ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
        ModelValue source = SpanOf(Pop(state, instruction), state, instruction);
        RequireApart(null, new PlacesApart(0, [], 1, []), [source, destination], state, instruction);

        ModelValue srcVal = Read(state, source, instruction);
        ModelValue dstVal = Read(state, destination, instruction);
        ModelValue tooShort = Known(_values.Compare(ModelOperation.UnsignedLess, _values.Length(dstVal), _values.Length(srcVal)), place);
        if (tooShort == _values.True)
        {
            // .NET asks first whether the two overlap, and throws then. Of two parts of one array only the rules for a write know that they may.
            Write(state, destination, dstVal, instruction);
            Push(state, _values.Literal(32, NotFound));
            return true;
        }

        bool toUpper = callee.Name == "ToUpperInvariant";
        CilMethod asciiConvert = FindAsciiCharConvert(callee.Assembly, toUpper ? "ToUpper" : "ToLower")
            ?? throw Refuse($"the method {callee.Display}", instruction);
        if (InvokeDirectModel(asciiConvert, [srcVal, dstVal], instruction, ref place, state, [source, destination, null]) is not { } callRes) return false;

        ModelValue converted = _values.Part(callRes, 1);
        ModelValue finalDst = tooShort == _values.False ? converted : _values.Select(tooShort, dstVal, converted);
        Write(state, destination, finalDst, instruction);
        ModelValue written = tooShort == _values.False ? _values.Length(srcVal) : _values.Select(tooShort, _values.Literal(32, NotFound), _values.Length(srcVal));
        Push(state, written);
        return true;
    }

    private ModelValue? TryPeekSpanContent(ModelValue raw, CodeState state)
    {
        if (raw.Place is { Path.IsEmpty: true } local && local.Variable < _parameters.Count + _localTypes.Length)
        {
            if (state.Variable(local.Variable) is not { } inner) return null;
            raw = inner;
        }
        if (raw.Place is { } at)
            return state.Variable(at.Variable) is { } whole ? _values.At(whole, at.Path.AsSpan()) : null;
        return raw;
    }

    private static string ConvertAsciiLiteral(string text, bool toUpper)
    {
        char[] chars = text.ToCharArray();
        for (int i = 0; i < chars.Length; i++)
        {
            char c = chars[i];
            if (toUpper && c is >= 'a' and <= 'z') chars[i] = (char)(c - 32);
            else if (!toUpper && c is >= 'A' and <= 'Z') chars[i] = (char)(c + 32);
        }
        return new string(chars);
    }

    private static CilMethod? FindAsciiCharConvert(CodeAssembly core, string name)
    {
        if (!core.TryFindType("System.Text.Ascii", out TypeDefinitionHandle asciiType)) return null;
        foreach (MethodDefinitionHandle handle in core.Metadata.GetTypeDefinition(asciiType).GetMethods())
        {
            MethodDefinition def = core.Metadata.GetMethodDefinition(handle);
            if ((def.Attributes & MethodAttributes.Static) == 0 || core.Metadata.GetString(def.Name) != name || def.GetGenericParameters().Count != 0)
                continue;
            var candidate = new CilMethod(core, handle, CilContext.None);
            if (candidate.Signature.ParameterTypes is [var src, var dst, { IsPlace: true } written]
                && src.Element?.Text == "System.ReadOnlySpan`1" && src.Arguments is [var sElem] && sElem.Is(PrimitiveTypeCode.Char)
                && dst.Element?.Text == "System.Span`1" && dst.Arguments is [var dElem] && dElem.Is(PrimitiveTypeCode.Char)
                && written.Element!.Is(PrimitiveTypeCode.Int32))
            {
                return candidate;
            }
        }
        return null;
    }

    // ---- sound ASCII proof checker (values & path conditions) -----------------------------

    private static ModelValue UnwrapUnsignedChar(ModelValue v)
    {
        while (true)
        {
            if (v.Operation == ModelOperation.ZeroExtend && v.Arguments[0].Type.Width <= 16)
                v = v.Arguments[0];
            else if (v.Operation == ModelOperation.Truncate && v.Type.Width == 16
                && v.Arguments[0].Operation == ModelOperation.ZeroExtend && v.Arguments[0].Arguments[0].Type.Width <= 16)
                v = v.Arguments[0].Arguments[0];
            else
                return v;
        }
    }

    private static bool SameCharValue(ModelValue a, ModelValue b) => UnwrapUnsignedChar(a) == UnwrapUnsignedChar(b);

    private static bool IsNonNegativeAsSigned32(ModelValue v)
        => v.Type == ModelType.Bits32 && v.Operation == ModelOperation.ZeroExtend && v.Arguments[0].Type.Width <= 16;

    private static StepPlace? FindLoopPlace(LoopStep loop)
    {
        var open = new Stack<StepPlace>([loop.Outside]);
        while (open.TryPop(out StepPlace? cur))
        {
            if (!cur.IsWritten) continue;
            if (cur.Step == loop) return cur;
            foreach (StepPlace next in cur.Step.Places) open.Push(next);
        }
        return null;
    }

    private static CallStep? FindCallProducing(ModelValue variable, StepPlace start)
    {
        for (StepPlace? cur = start; cur is not null; cur = cur.Above)
            if (cur.IsWritten && cur.Step is CallStep call && call.Result == variable) return call;
        return null;
    }

    private bool IsKnownAsciiChar(ModelValue value, StepPlace? place, int depth = 12)
    {
        if (depth <= 0 || !value.Type.IsBits) return false;
        if (value.IsLiteral) return value.Literal <= 0x7F;
        if (value.Operation == ModelOperation.ZeroExtend && value.Arguments[0].Type.Width <= 16)
            return IsKnownAsciiChar(value.Arguments[0], place, depth - 1);
        if (value.Operation == ModelOperation.Truncate && value.Type.Width >= 8)
            return IsKnownAsciiChar(value.Arguments[0], place, depth - 1);
        if (value.Operation == ModelOperation.And
            && ((value.Arguments[0].IsLiteral && value.Arguments[0].Literal <= 0x7F)
                || (value.Arguments[1].IsLiteral && value.Arguments[1].Literal <= 0x7F)))
            return true;
        if (value.Operation == ModelOperation.UnsignedShiftRight && value.Arguments[1].IsLiteral
            && value.Arguments[1].Literal < (UInt128)value.Arguments[0].Type.Width
            && value.Arguments[0].Type.Width - (int)value.Arguments[1].Literal <= 7)
            return true;
        if (value.Operation == ModelOperation.Select)
            return IsKnownAsciiChar(value.Arguments[1], place, depth - 1) && IsKnownAsciiChar(value.Arguments[2], place, depth - 1);
        if (value.Operation == ModelOperation.Element)
            return IsKnownAsciiArray(value.Arguments[0], place, depth - 1);

        if (place is null) return false;

        ModelValue unwrapped = UnwrapUnsignedChar(value);
        for (StepPlace below = place; below.Above is { } above; below = above)
        {
            if (above.Step is ChoiceStep choice && ConditionImpliesAsciiChar(choice.Condition, choice.First == below, unwrapped, above))
                return true;
        }

        if (place.Root.Loop is { } loop)
        {
            foreach (LoopVariable kept in loop.Kept)
            {
                if (kept.Variable == unwrapped && FindLoopPlace(loop) is { } loopPlace)
                    return IsKnownAsciiChar(kept.Value, loopPlace, depth - 1);
            }
        }

        return false;
    }

    private static bool ConditionImpliesAsciiChar(ModelValue asked, bool holds, ModelValue target, StepPlace atChoice)
    {
        switch (asked.Operation)
        {
            case ModelOperation.BoolNot:
                return ConditionImpliesAsciiChar(asked.Arguments[0], !holds, target, atChoice);
            case ModelOperation.BoolAnd:
                return holds
                    ? ConditionImpliesAsciiChar(asked.Arguments[0], true, target, atChoice) || ConditionImpliesAsciiChar(asked.Arguments[1], true, target, atChoice)
                    : ConditionImpliesAsciiChar(asked.Arguments[0], false, target, atChoice) && ConditionImpliesAsciiChar(asked.Arguments[1], false, target, atChoice);
            case ModelOperation.BoolOr:
                return holds
                    ? ConditionImpliesAsciiChar(asked.Arguments[0], true, target, atChoice) && ConditionImpliesAsciiChar(asked.Arguments[1], true, target, atChoice)
                    : ConditionImpliesAsciiChar(asked.Arguments[0], false, target, atChoice) || ConditionImpliesAsciiChar(asked.Arguments[1], false, target, atChoice);

            case ModelOperation.Equal when holds:
            {
                ModelValue a = asked.Arguments[0], b = asked.Arguments[1];
                if (SameCharValue(a, target) && b.IsLiteral && b.Literal <= 0x7F) return true;
                if (SameCharValue(b, target) && a.IsLiteral && a.Literal <= 0x7F) return true;
                // (c & mask) == 0 where mask covers all non-ASCII bits
                if (b.IsLiteral && b.Literal == 0 && MaskCoversNonAscii(a, target)) return true;
                if (a.IsLiteral && a.Literal == 0 && MaskCoversNonAscii(b, target)) return true;
                // (c >> shift) == 0 with shift <= 7
                if (b.IsLiteral && b.Literal == 0 && ShiftCoversNonAscii(a, target)) return true;
                if (a.IsLiteral && a.Literal == 0 && ShiftCoversNonAscii(b, target)) return true;
                return false;
            }

            case ModelOperation.UnsignedLess:
            {
                ModelValue a = asked.Arguments[0], b = asked.Arguments[1];
                if (holds)
                {
                    // c <u K with K <= 0x80
                    if (SameCharValue(a, target) && b.IsLiteral && b.Literal <= 0x80) return true;
                    // (c - lo) <u K  or  ((c | m) - lo) <u K  with lo + K <= 0x80
                    if (b.IsLiteral && b.Literal > 0 && TryAsciiRangeSubject(a, target, out ulong lo) && b.Literal <= 0x80 - lo) return true;
                }
                else
                {
                    // !(K <u c)  <=>  c <=u K  with K <= 0x7F
                    if (a.IsLiteral && a.Literal <= 0x7F && SameCharValue(b, target)) return true;
                    // !(K <u (c - lo))  <=>  (c - lo) <=u K  with lo + K <= 0x7F
                    if (a.IsLiteral && TryAsciiRangeSubject(b, target, out ulong lo) && a.Literal <= 0x7F - lo) return true;
                }
                return false;
            }

            case ModelOperation.SignedLess:
            {
                ModelValue a = asked.Arguments[0], b = asked.Arguments[1];
                if (holds)
                {
                    // Zero-extended char/byte in Bits32 is always >= 0, so c32 <s K (0 <= K <= 0x80) => c <= 0x7F.
                    if (IsNonNegativeAsSigned32(a) && SameCharValue(a, target) && b.IsLiteral && b.Literal <= 0x80) return true;
                }
                else
                {
                    // !(K <s c32) <=> c32 <=s K; since c32 >= 0, 0 <= K <= 0x7F => c <= 0x7F.
                    if (a.IsLiteral && a.Literal <= 0x7F && IsNonNegativeAsSigned32(b) && SameCharValue(b, target)) return true;
                }
                return false;
            }

            case ModelOperation.Variable when holds:
            {
                if (FindCallProducing(asked, atChoice) is not { Method: { Assembly.Name: "System.Private.CoreLib" } call }) return false;
                bool isAsciiCharPredicate =
                    (call.TypeName == "System.Char" && call.Name is "IsAscii" or "IsAsciiLetter" or "IsAsciiLetterLower"
                        or "IsAsciiLetterUpper" or "IsAsciiDigit" or "IsAsciiHexDigit" or "IsAsciiHexDigitLower"
                        or "IsAsciiHexDigitUpper" or "IsAsciiLetterOrDigit")
                    || (call.TypeName == "System.Text.Ascii" && call.Name == "IsValid" && call.Signature.ParameterTypes.Length == 1
                        && (call.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.Char) || call.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.Byte)));
                return isAsciiCharPredicate && call.Parameters.Count == 1 && FindCallProducing(asked, atChoice)!.Arguments is [var arg0] && SameCharValue(arg0, target);
            }

            default:
                return false;
        }

        static bool MaskCoversNonAscii(ModelValue expr, ModelValue target)
        {
            if (expr.Operation != ModelOperation.And) return false;
            ModelValue lhs = expr.Arguments[0], rhs = expr.Arguments[1];
            ModelValue? mask = SameCharValue(lhs, target) && rhs.IsLiteral ? rhs : SameCharValue(rhs, target) && lhs.IsLiteral ? lhs : null;
            if (mask is null) return false;
            ModelValue val = mask == rhs ? lhs : rhs;
            if (val.Type == ModelType.Bits8) return (mask.Literal & 0x80) == 0x80;
            if (IsNonNegativeAsSigned32(val) && val.Arguments[0].Type == ModelType.Bits8) return (mask.Literal & 0x80) == 0x80;
            if (val.Type == ModelType.Bits16 || IsNonNegativeAsSigned32(val)) return (mask.Literal & 0xFF80) == 0xFF80;
            return false;
        }

        static bool ShiftCoversNonAscii(ModelValue expr, ModelValue target)
            => (expr.Operation == ModelOperation.UnsignedShiftRight || (expr.Operation == ModelOperation.SignedShiftRight && IsNonNegativeAsSigned32(expr.Arguments[0])))
                && SameCharValue(expr.Arguments[0], target)
                && expr.Arguments[1].IsLiteral && expr.Arguments[1].Literal <= 7;

        static bool TryAsciiRangeSubject(ModelValue expr, ModelValue target, out ulong lo)
        {
            lo = 0;
            if (expr.Operation != ModelOperation.Subtract || !expr.Arguments[1].IsLiteral || expr.Arguments[1].Literal > 0x7F)
                return false;
            lo = (ulong)expr.Arguments[1].Literal;
            ModelValue lhs = expr.Arguments[0];
            if (SameCharValue(lhs, target)) return true;
            // char.IsAsciiLetter: ((c | 0x20) - 'a') <= 25
            if (lhs.Operation == ModelOperation.Or)
            {
                ModelValue a = lhs.Arguments[0], b = lhs.Arguments[1];
                if (SameCharValue(a, target) && b.IsLiteral && b.Literal <= 0x7F) return true;
                if (SameCharValue(b, target) && a.IsLiteral && a.Literal <= 0x7F) return true;
            }
            return false;
        }
    }

    private bool IsKnownAsciiText(ModelValue text, StepPlace? place, int depth = 12)
    {
        if (depth <= 0 || !IsCharacters(text)) return false;
        if (text.Operation == ModelOperation.Text) return text.Name is null || text.Name.All(char.IsAscii);
        if (text.Operation == ModelOperation.TextOf) return IsKnownAsciiArray(text.Arguments[0], place, depth - 1);
        if (text.Operation == ModelOperation.Select)
            return IsKnownAsciiText(text.Arguments[1], place, depth - 1) && IsKnownAsciiText(text.Arguments[2], place, depth - 1);
        if (IsKnownAsciiArray(_values.Units(text), place, depth - 1)) return true;
        if (place is null) return false;

        if (IsPartOfAsciiText(text, place, depth)) return true;

        for (StepPlace below = place; below.Above is { } above; below = above)
        {
            if (above.Step is ChoiceStep choice && ConditionImpliesAsciiText(choice.Condition, choice.First == below, text))
                return true;
        }

        if (place.Root.Loop is { } loop)
        {
            foreach (LoopVariable kept in loop.Kept)
            {
                if (kept.Variable == text && FindLoopPlace(loop) is { } loopPlace)
                    return IsKnownAsciiText(kept.Value, loopPlace, depth - 1);
            }
        }

        return false;
    }

    /// <summary>Whether a text was made by leaving something out of another one with ASCII letters only, as with <c>s.Trim()</c> or <c>Path.GetExtension(s)</c>, or by putting ASCII letters into one, as with <c>s.Replace(' ', '-')</c>.</summary>
    private bool IsPartOfAsciiText(ModelValue text, StepPlace? place, int depth)
    {
        if (place is null || text.Operation != ModelOperation.Variable || FindCallProducing(text, place) is not { Method: { } call } step || step.Arguments.Count == 0) return false;
        return (IsSubsetPreservingTextCall(call) || (call is { Assembly.Name: "System.Private.CoreLib", TypeName: "System.String", Name: "Replace" } && step.Arguments.Count == 3 && IsAscii(step.Arguments[2]))) && IsAscii(step.Arguments[0]);

        // The models of some of them are given the characters of the text.
        bool IsAscii(ModelValue given) => given.Type.IsBits ? IsKnownAsciiChar(given, place, depth - 1) : given.Type.Kind == ModelTypeKind.Array ? IsKnownAsciiArray(given, place, depth - 1) : IsKnownAsciiText(given, place, depth - 1);
    }

    private bool IsKnownAsciiArray(ModelValue array, StepPlace? place, int depth = 12)
    {
        if (depth <= 0 || array.Type.Kind != ModelTypeKind.Array || array.Type.Element is not { IsBits: true, Width: 8 or 16 })
            return false;

        switch (array.Operation)
        {
            case ModelOperation.EmptyArray:
                return true;
            case ModelOperation.NewArray:
                return array.Arguments.Count < 2 || IsKnownAsciiChar(array.Arguments[1], place, depth - 1);
            case ModelOperation.Fill:
                return IsKnownAsciiChar(array.Arguments[1], place, depth - 1);
            case ModelOperation.Elements:
                return array.Arguments.All(e => IsKnownAsciiChar(e, place, depth - 1));
            case ModelOperation.Constant:
                return array.Content is { } content && IsKnownAsciiArray(content, place, depth - 1);
            case ModelOperation.Units:
                if (array.Arguments[0].Operation == ModelOperation.Text)
                    return array.Arguments[0].Name is not { } literal || literal.All(char.IsAscii);
                if (array.Arguments[0].Operation == ModelOperation.TextOf)
                    return IsKnownAsciiArray(array.Arguments[0].Arguments[0], place, depth - 1);
                if (IsPartOfAsciiText(array.Arguments[0], place, depth)) return true;
                break;
            // What `Ascii.ToLower` and `Ascii.ToUpper` leave: every letter that they have written is one of ASCII, the others were there.
            case ModelOperation.Part when array.Literal == 1 && place is not null && FindCallProducing(array.Arguments[0], place) is { Method: { TypeName: "System.Text.Ascii", Name: "ToLower" or "ToUpper", Assembly.Name: "System.Private.CoreLib" } } cased && cased.Arguments.Count == 2:
                return IsKnownAsciiArray(cased.Arguments[1], place, depth - 1);
            case ModelOperation.Copy:
                return IsKnownAsciiArray(array.Arguments[0], place, depth - 1) && IsKnownAsciiArray(array.Arguments[2], place, depth - 1);
            case ModelOperation.Append:
                return IsKnownAsciiArray(array.Arguments[0], place, depth - 1) && IsKnownAsciiArray(array.Arguments[1], place, depth - 1);
            case ModelOperation.Push:
                return IsKnownAsciiArray(array.Arguments[0], place, depth - 1) && IsKnownAsciiChar(array.Arguments[1], place, depth - 1);
            case ModelOperation.SetElement:
                return IsKnownAsciiArray(array.Arguments[0], place, depth - 1) && IsKnownAsciiChar(array.Arguments[2], place, depth - 1);
            case ModelOperation.Select:
                return IsKnownAsciiArray(array.Arguments[1], place, depth - 1) && IsKnownAsciiArray(array.Arguments[2], place, depth - 1);
        }

        if (place is null) return false;

        // Subset-preserving span CallSteps (e.g. MemoryExtensions.Trim*, Path.GetFileName(ROS<char>), Path.GetExtension(ROS<char>)).
        if (array.Operation == ModelOperation.Variable && FindCallProducing(array, place) is { Method: { } spanCall } spanStep
            && IsSubsetPreservingSpanCall(spanCall) && spanStep.Arguments.Count >= 1)
        {
            if (IsKnownAsciiArray(spanStep.Arguments[0], place, depth - 1)) return true;
        }

        for (StepPlace below = place; below.Above is { } above; below = above)
        {
            if (above.Step is ChoiceStep choice && ConditionImpliesAsciiArray(choice.Condition, choice.First == below, array, above))
                return true;
        }

        if (place.Root.Loop is { } loop)
        {
            foreach (LoopVariable kept in loop.Kept)
            {
                if (kept.Variable == array && FindLoopPlace(loop) is { } loopPlace)
                    return IsKnownAsciiArray(kept.Value, loopPlace, depth - 1);
                if (array.Operation == ModelOperation.Units && kept.Variable == array.Arguments[0] && FindLoopPlace(loop) is { } textLoopPlace)
                    return IsKnownAsciiText(kept.Value, textLoopPlace, depth - 1);
            }
        }

        return false;
    }

    private static bool IsSubsetPreservingTextCall(CilMethod call)
        => call.Assembly.Name == "System.Private.CoreLib"
            && ((call.TypeName == "System.String" && call.Name is "Trim" or "TrimStart" or "TrimEnd")
                || (call.TypeName == "System.IO.Path" && call.Name is "GetFileName" or "GetExtension" or "GetFileNameWithoutExtension"));

    private static bool IsSubsetPreservingSpanCall(CilMethod call)
        => call.Assembly.Name == "System.Private.CoreLib"
            && ((call.TypeName == "System.MemoryExtensions" && call.Name is "Trim" or "TrimStart" or "TrimEnd")
                || (call.TypeName == "System.IO.Path" && call.Name is "GetFileName" or "GetExtension" or "GetFileNameWithoutExtension" or "TrimEndingDirectorySeparator"));

    private static bool ConditionImpliesAsciiText(ModelValue asked, bool holds, ModelValue text)
    {
        switch (asked.Operation)
        {
            case ModelOperation.BoolNot:
                return ConditionImpliesAsciiText(asked.Arguments[0], !holds, text);
            case ModelOperation.BoolAnd:
                return holds
                    ? ConditionImpliesAsciiText(asked.Arguments[0], true, text) || ConditionImpliesAsciiText(asked.Arguments[1], true, text)
                    : ConditionImpliesAsciiText(asked.Arguments[0], false, text) && ConditionImpliesAsciiText(asked.Arguments[1], false, text);
            case ModelOperation.BoolOr:
                return holds
                    ? ConditionImpliesAsciiText(asked.Arguments[0], true, text) && ConditionImpliesAsciiText(asked.Arguments[1], true, text)
                    : ConditionImpliesAsciiText(asked.Arguments[0], false, text) || ConditionImpliesAsciiText(asked.Arguments[1], false, text);
            case ModelOperation.Equal when holds:
            {
                ModelValue a = asked.Arguments[0], b = asked.Arguments[1];
                if (a == text && b.Operation == ModelOperation.Text && (b.Name is null || b.Name.All(char.IsAscii))) return true;
                if (b == text && a.Operation == ModelOperation.Text && (a.Name is null || a.Name.All(char.IsAscii))) return true;
                return false;
            }
            default:
                return false;
        }
    }

    private static bool ConditionImpliesAsciiArray(ModelValue asked, bool holds, ModelValue array, StepPlace atChoice)
    {
        switch (asked.Operation)
        {
            case ModelOperation.BoolNot:
                return ConditionImpliesAsciiArray(asked.Arguments[0], !holds, array, atChoice);
            case ModelOperation.BoolAnd:
                return holds
                    ? ConditionImpliesAsciiArray(asked.Arguments[0], true, array, atChoice) || ConditionImpliesAsciiArray(asked.Arguments[1], true, array, atChoice)
                    : ConditionImpliesAsciiArray(asked.Arguments[0], false, array, atChoice) && ConditionImpliesAsciiArray(asked.Arguments[1], false, array, atChoice);
            case ModelOperation.BoolOr:
                return holds
                    ? ConditionImpliesAsciiArray(asked.Arguments[0], true, array, atChoice) && ConditionImpliesAsciiArray(asked.Arguments[1], true, array, atChoice)
                    : ConditionImpliesAsciiArray(asked.Arguments[0], false, array, atChoice) || ConditionImpliesAsciiArray(asked.Arguments[1], false, array, atChoice);

            case ModelOperation.Equal when holds:
            {
                ModelValue a = asked.Arguments[0], b = asked.Arguments[1];
                // Length(array) == 0 => vacuously ASCII.
                if (a.Operation == ModelOperation.Length && a.Arguments[0] == array && b.IsLiteral && b.Literal == 0) return true;
                if (b.Operation == ModelOperation.Length && b.Arguments[0] == array && a.IsLiteral && a.Literal == 0) return true;
                // Equal to a known ASCII text when array == Units(text).
                if (array.Operation == ModelOperation.Units)
                {
                    ModelValue text = array.Arguments[0];
                    if (a == text && b.Operation == ModelOperation.Text && (b.Name is null || b.Name.All(char.IsAscii))) return true;
                    if (b == text && a.Operation == ModelOperation.Text && (a.Name is null || a.Name.All(char.IsAscii))) return true;
                }
                return false;
            }

            case ModelOperation.Variable when holds:
            {
                if (FindCallProducing(asked, atChoice) is not { Method: { Assembly.Name: "System.Private.CoreLib", TypeName: "System.Text.Ascii" } call } step)
                    return false;
                if (call.Name == "IsValid" && step.Arguments is [var arg0] && arg0 == array)
                    return true;
                // Ascii.Equals / Ascii.EqualsIgnoreCase only return true when BOTH inputs are 100% ASCII.
                if (call.Name is "Equals" or "EqualsIgnoreCase" && step.Arguments is [var l, var r] && (l == array || r == array))
                    return true;
                return false;
            }

            default:
                return false;
        }
    }
}
