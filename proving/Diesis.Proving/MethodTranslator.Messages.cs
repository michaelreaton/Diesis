// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>
/// Calls inside .NET that every check of an argument makes and that calculate nothing: the texts of its error messages, harmless message building on ways that only throw, and what kind of
/// type a generic method is used for.
/// </summary>
internal sealed partial class MethodTranslator
{
    private const int MostFormatArrayLength = 16;
    private const int MostFormatAlignment = 1024;
    private const int MostHandlerInitialCount = 65_536;

    private bool[] _mustThrowBlock = [];
    private int[] _mustThrowBefore = [];
    private bool _inThrowOnly;
    private bool _usedThrowOnlyMessages;
    /// <summary>Each with its format and its array. It has the array itself, so what stands there is asked when the text is written.</summary>
    private readonly Dictionary<ModelValue, (string Format, ModelValue Arguments)> _formattableStrings = [];
    private readonly Dictionary<ModelValue, bool> _handlerCarriers = [];

    /// <summary>
    /// The error texts of .NET itself, which it reads from its resource files. Each of its assemblies has a class of its own for them. Which text it is does not matter: the result can
    /// only become part of an exception's message, and every other use of it is refused. A class of the same name in another assembly is followed like any other code.
    /// </summary>
    private bool CallOfMessage(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee is not { TypeName: "System.SR", IsStatic: true, Assembly.IsPartOfDotnet: true } && !IsNameOfArgument(callee)) return false;
        if (!callee.Signature.ReturnType.Is(PrimitiveTypeCode.String)) return false;
        ModelValue[] parts = [.. callee.Signature.ParameterTypes.Select(_ => Pop(state, instruction))];
        Push(state, NewUnknownText(MostOfNumber + (MostPlacesInMessage * parts.Sum(part => (long)MostOfPart(part))), instruction));
        return true;
    }

    /// <summary>
    /// Whether a method is the one with which .NET finds the name of an argument for an exception. It is a long list, and each version of .NET has another one. Its code is looked at: when it only chooses between texts,
    /// and never goes back, it ends for every argument, throws nothing and changes nothing.
    /// </summary>
    private static bool IsNameOfArgument(CilMethod callee)
        => callee is { TypeName: "System.ThrowHelper", Name: "GetArgumentName", IsStatic: true, Assembly.IsPartOfDotnet: true, Address: not 0 }
            && CilCode.Read(callee.Assembly.BodyAt(callee.Address).GetILReader(), callee.Display).TrueForAll(static i => i.Targets.All(to => to > i.Offset) && (!i.IsBranch || i.Operand > i.Offset)
                && i.Operation is ILOpCode.Nop or ILOpCode.Ldarg_0 or ILOpCode.Sub or ILOpCode.Switch or ILOpCode.Ldstr or ILOpCode.Ret or ILOpCode.Br or ILOpCode.Br_s or ILOpCode.Stloc_0 or ILOpCode.Ldloc_0
                    or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4) or (>= ILOpCode.Brfalse_s and <= ILOpCode.Blt_un_s) or (>= ILOpCode.Brfalse and <= ILOpCode.Blt_un));

    /// <summary>Whether a type is a reference or has one in it. The runtime answers that for each type when it compiles the method. For a struct the question stays refused.</summary>
    private bool CallOfReferenceQuestion(CilMethod callee, CodeState state)
    {
        if (callee is not { TypeName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "IsReferenceOrContainsReferences", TypeArguments: [var asked], Assembly.Name: "System.Private.CoreLib" }) return false;
        CilType type = CodeTypes.Underlying(asked);
        if (type.Kind == CilTypeKind.Array || type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.Object)) Push(state, _values.Literal(32, 1));
        else if (type.Kind == CilTypeKind.Primitive && type.Primitive is >= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.Double or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr) Push(state, _values.Literal(32, 0));
        else return false;
        return true;
    }

    /// <summary>A text of which nothing is known on one way and a known one on the other are together a text of which nothing is known. Null for two values of one type, which are not this case.</summary>
    private ModelValue? OneOfTwoTexts(ModelValue a, ModelValue b)
    {
        if (a.Type == b.Type && (a == b || !IsAnyText(a) || !IsAnyText(b))) return null;
        if (!(IsAnyText(a) || IsCharacters(a)) || !(IsAnyText(b) || IsCharacters(b))) throw Refuse("a text that is not known");
        return _unknown.Of(Math.Max(MostOfPart(a), MostOfPart(b)));
    }

    /// <summary>
    /// Whether a method does nothing but give back a text of which nothing is known. Such a method ends for every argument, throws nothing and changes nothing, so a call of it is only this
    /// text, and no step.
    /// </summary>
    private static bool GivesOnlyUnknownText(MethodModel model) => model is { Written.Count: 0, Root.Step: ReturnStep { Result.Type.Kind: ModelTypeKind.Opaque } };

    // ---- throw-only path analysis ---------------------------------------------------------

    private static bool IsInterpolatedStringHandler(CilType type)
        => type.Kind == CilTypeKind.Named && type.Text == "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler" && IsCoreNamed(type);

    /// <summary>
    /// Computes which blocks must reach a <c>throw</c> (or a direct acyclic helper that always throws) along every normal execution path, using a least fixed point so that no loop or
    /// path reaching <c>ret</c> can ever qualify. Exception-returning factories also treat <c>ret</c> as a base case and mark <see cref="MethodModel.UsesThrowOnlyMessages"/> so callers
    /// must invoke them on throw-only paths.
    /// </summary>
    private void ComputeMustThrow()
    {
        int count = _blocks.Count;
        _mustThrowBlock = new bool[count];
        _mustThrowBefore = new int[count];
        Array.Fill(_mustThrowBefore, -1);
        bool isFactory = IsExceptionType(_method.Signature.ReturnType);
        var alwaysThrowsCache = new Dictionary<CilMethod, bool>();

        for (int b = 0; b < count; b++)
        {
            CilInstruction[] instructions = [.. _blocks.Instructions(b)];
            if (instructions[^1].Operation == ILOpCode.Throw || (isFactory && instructions[^1].Operation == ILOpCode.Ret))
                _mustThrowBlock[b] = true;
            for (int k = instructions.Length - 1; k >= 0; k--)
            {
                CilInstruction ins = instructions[k];
                if (ins.Operation is not (ILOpCode.Call or ILOpCode.Callvirt)) continue;
                CilMethod? called = TryResolveForThrowAnalysis(_assembly, ins, _method.Context, CilStack.TypeBefore(instructions, k));
                if (called is null || (ins.Operation == ILOpCode.Callvirt && called.IsOverridable)) continue;
                if (AlwaysThrowsCached(called, alwaysThrowsCache))
                {
                    _mustThrowBefore[b] = k;
                    _mustThrowBlock[b] = true;
                    break;
                }
            }
        }

        bool changed = true;
        while (changed)
        {
            changed = false;
            for (int b = 0; b < count; b++)
            {
                if (_mustThrowBlock[b]) continue;
                int[] next = _blocks.NormalNext(b);
                if (next.Length > 0 && next.All(n => _mustThrowBlock[n]))
                {
                    _mustThrowBlock[b] = true;
                    changed = true;
                }
            }
        }
    }

    private bool IsThrowOnly(int block, int index)
        => _mustThrowBefore[block] >= 0 ? index <= _mustThrowBefore[block] : _mustThrowBlock[block];

    private static CilMethod? TryResolveForThrowAnalysis(CodeAssembly assembly, CilInstruction instruction, CilContext context, CilInstruction? named = null)
    {
        try
        {
            // A method of an interface that is called for a type parameter is the one of the type that stands for it.
            return named is { } type
                ? CilMethod.ResolveIn(CilMethod.TypeAt(assembly, CilStack.TokenOf(type), context), assembly, CilStack.TokenOf(instruction), context) : CilMethod.Resolve(assembly, CilStack.TokenOf(instruction), context);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    private static bool AlwaysThrowsCached(CilMethod callee, Dictionary<CilMethod, bool> cache)
    {
        if (cache.TryGetValue(callee, out bool known)) return known;
        bool result = AlwaysThrows(callee, [], 0);
        cache.Add(callee, result);
        return result;
    }

    private static bool AlwaysThrows(CilMethod callee, HashSet<CilMethod> visited, int depth)
    {
        if (depth > 4 || !visited.Add(callee) || callee.IsOpen || callee.Address == 0 || callee.IsIntrinsic) return false;
        if ((callee.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged | MethodImplAttributes.Synchronized)) != 0)
            return false;
        MethodBodyBlock body;
        List<CilInstruction> code;
        try
        {
            body = callee.BodyToFollow();
            code = CilCode.Read(body.GetILReader(), callee.Display);
        }
        catch (NotModeledException)
        {
            return false;
        }
        if (code.Count == 0 || body.ExceptionRegions.Length > 0) return false;

        var indexAt = new Dictionary<int, int>(code.Count);
        for (int i = 0; i < code.Count; i++) indexAt[code[i].Offset] = i;
        var must = new bool[code.Count];
        for (int i = 0; i < code.Count; i++)
        {
            CilInstruction ins = code[i];
            if (ins.Operation == ILOpCode.Throw)
            {
                must[i] = true;
            }
            else if (ins.Operation is ILOpCode.Call or ILOpCode.Callvirt)
            {
                CilMethod? sub = TryResolveForThrowAnalysis(callee.Assembly, ins, callee.Context, CilStack.TypeBefore(code, i));
                if (sub is not null && (ins.Operation == ILOpCode.Call || !sub.IsOverridable) && AlwaysThrows(sub, visited, depth + 1))
                    must[i] = true;
            }
        }

        bool changed = true;
        while (changed)
        {
            changed = false;
            for (int i = code.Count - 1; i >= 0; i--)
            {
                if (must[i]) continue;
                CilInstruction ins = code[i];
                if (ins.Operation is ILOpCode.Ret or ILOpCode.Rethrow or ILOpCode.Endfinally or ILOpCode.Endfilter) continue;
                bool allThrow = true;
                int edges = 0;
                if (ins.IsBranch)
                {
                    edges++;
                    if (!indexAt.TryGetValue((int)ins.Operand, out int target) || !must[target]) allThrow = false;
                }
                foreach (int targetOffset in ins.Targets)
                {
                    edges++;
                    if (!indexAt.TryGetValue(targetOffset, out int target) || !must[target]) allThrow = false;
                }
                if (ins.FallsThrough)
                {
                    edges++;
                    if (i + 1 >= code.Count || !must[i + 1]) allThrow = false;
                }
                if (edges > 0 && allThrow)
                {
                    must[i] = true;
                    changed = true;
                }
            }
        }
        return must[0];
    }

    // ---- message carriers across branches and locals --------------------------------------

    private static Dictionary<ModelValue, ModelValue?[]>? MeetFormatArrays(CodeState[] states)
    {
        if (states[0].FormatArrays is not { Count: > 0 } first) return null;
        Dictionary<ModelValue, ModelValue?[]>? joined = null;
        foreach ((ModelValue carrier, ModelValue?[] items) in first)
        {
            if (states.Skip(1).Any(s => s.FormatArrays is null || !s.FormatArrays.TryGetValue(carrier, out ModelValue?[]? other) || other.Length != items.Length))
                continue;
            var merged = new ModelValue?[items.Length];
            bool ok = true;
            for (int i = 0; i < items.Length; i++)
            {
                ModelValue? sample = items[i];
                if (states.Skip(1).All(s => s.FormatArrays![carrier][i] == sample)) merged[i] = sample;
                else { ok = false; break; }
            }
            if (ok) (joined ??= []).Add(carrier, merged);
        }
        return joined;
    }

    private static Dictionary<int, bool>? MeetMessageHandlers(CodeState[] states)
    {
        if (states[0].MessageHandlers is not { Count: > 0 } first) return null;
        Dictionary<int, bool>? joined = null;
        foreach ((int local, bool isInvariant) in first)
            if (states.Skip(1).All(s => s.MessageHandlers is not null && s.MessageHandlers.TryGetValue(local, out bool other) && other == isInvariant))
                (joined ??= []).Add(local, isInvariant);
        return joined;
    }

    private bool IsMessageCarrier(CodeState state, ModelValue value, CilType type)
    {
        if (state.FormatArrays is not null && state.FormatArrays.ContainsKey(value))
            return type.Kind == CilTypeKind.Array && type.Element!.Is(PrimitiveTypeCode.Object);
        if (_formattableStrings.ContainsKey(value))
            return type.Kind == CilTypeKind.Named && type.Text == "System.FormattableString" && IsCoreNamed(type);
        return false;
    }

    private bool TryNewFormatArray(CilType element, CilInstruction instruction, CodeState state)
    {
        if (!element.Is(PrimitiveTypeCode.Object) || state.Stack.Count == 0) return false;
        ModelValue top = state.Stack[^1];
        if (!top.IsLiteral || top.Type != ModelType.Bits32 || top.Literal > MostFormatArrayLength) return false;
        Pop(state, instruction);
        ModelValue carrier = _values.Variable(ModelType.Opaque, null);
        (state.FormatArrays ??= []).Add(carrier, new ModelValue?[(int)top.Literal]);
        Push(state, carrier);
        _usedThrowOnlyMessages = true;
        return true;
    }

    private bool TryStoreFormatArray(CilInstruction instruction, CodeState state)
    {
        if (state.FormatArrays is null || state.Stack.Count < 3 || !state.FormatArrays.TryGetValue(state.Stack[^3], out ModelValue?[]? items))
            return false;
        ModelValue value = Pop(state, instruction);
        ModelValue index = PopNumber(state, instruction);
        Pop(state, instruction);
        if (!index.IsLiteral || index.Type != ModelType.Bits32 || index.Literal >= (ulong)items.Length)
            throw Refuse("an element of a message array", instruction);
        items[(int)index.Literal] = value;
        _usedThrowOnlyMessages = true;
        return true;
    }

    // ---- throw-only harmless message builders ---------------------------------------------

    private bool CallOfThrowMessage(CilMethod callee, CilInstruction instruction, CodeState state, StepPlace? place)
    {
        if (!_inThrowOnly) return false;

        if (callee.Assembly.Name == "System.Private.CoreLib")
        {
            if (callee is { TypeName: "System.Runtime.CompilerServices.FormattableStringFactory", Name: "Create", IsStatic: true })
                return CallOfFormattableCreate(callee, instruction, state);
            if (callee is { TypeName: "System.FormattableString", Name: "Invariant" or "CurrentCulture", IsStatic: true })
                return CallOfFormattableFormat(callee, instruction, state);
            if (callee is { TypeName: "System.String", Name: "Format", IsStatic: true })
                return CallOfStringFormat(callee, instruction, state);
            if (callee is { TypeName: "System.String", Name: "Create", IsStatic: true } && callee.Signature.ParameterTypes.Length == 2
                && callee.Signature.ParameterTypes[0].Text == "System.IFormatProvider"
                && callee.Signature.ParameterTypes[1] is { IsPlace: true, Element: { } hElem } && IsInterpolatedStringHandler(hElem) && IsKnownHandler(state, 0))
                return CallOfStringCreateInterpolated(instruction, state);
            if (callee.TypeName == Interpolation && (callee.IsConstructor || IsKnownHandler(state, callee.Signature.ParameterTypes.Length)))
                return CallOfInterpolatedHandler(callee, instruction, state, place);
        }

        if (TryGetVerifiedResourceKey(callee))
        {
            // Somebody had it as a text when it was written into the file. There can be another one for each language, in files that are not read here.
            Push(state, _unknown.OfAnyLength());
            _usedThrowOnlyMessages = true;
            return true;
        }
        return false;
    }

    /// <summary>Whether an interpolated text was begun on a way that only throws. All others are followed step by step, see <see cref="CallOfInterpolation"/>.</summary>
    private static bool IsKnownHandler(CodeState state, int above)
        => state.Stack.Count > above && state.Stack[^(above + 1)].Place is { } place && state.MessageHandlers is not null && state.MessageHandlers.ContainsKey(place.Variable);

    private bool CallOfFormattableCreate(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee.Signature.ParameterTypes.Length != 2) throw Refuse($"the method {callee.Display}", instruction);
        ModelValue argsValue = Pop(state, instruction);
        ModelValue formatValue = Pop(state, instruction);
        if (formatValue is not { Operation: ModelOperation.Text, Name: { } format }
            || state.FormatArrays is null || !state.FormatArrays.ContainsKey(argsValue))
            throw Refuse($"the method {callee.Display}", instruction);
        ModelValue carrier = _values.Variable(ModelType.Opaque, null);
        _formattableStrings.Add(carrier, (format, argsValue));
        Push(state, carrier);
        _usedThrowOnlyMessages = true;
        return true;
    }

    private bool CallOfFormattableFormat(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee.Signature.ParameterTypes.Length != 1) throw Refuse($"the method {callee.Display}", instruction);
        ModelValue formattable = Pop(state, instruction);
        if (!_formattableStrings.TryGetValue(formattable, out (string Format, ModelValue Arguments) data) || state.FormatArrays is null || !state.FormatArrays.TryGetValue(data.Arguments, out ModelValue?[]? items))
            throw Refuse($"the method {callee.Display}", instruction);
        bool isInvariant = callee.Name == "Invariant";
        Push(state, FormattedText(callee, data.Format, items, isInvariant, instruction));
        _usedThrowOnlyMessages = true;
        return true;
    }

    private bool CallOfStringFormat(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (types.Length < 2) throw Refuse($"the method {callee.Display}", instruction);
        bool hasProvider = types[0].Kind == CilTypeKind.Named && types[0].Text == "System.IFormatProvider" && IsCoreNamed(types[0]);
        int formatIndex = hasProvider ? 1 : 0;
        if (formatIndex >= types.Length || !IsString(types[formatIndex]))
            throw Refuse($"the method {callee.Display}", instruction);

        var popped = new ModelValue[types.Length];
        for (int i = types.Length - 1; i >= 0; i--) popped[i] = Pop(state, instruction);

        bool isInvariant = false;
        if (hasProvider)
        {
            ModelValue provider = popped[0];
            if (provider == _null || provider == _culture) isInvariant = false;
            else if (provider == _invariantCulture) isInvariant = true;
            else throw Refuse($"the method {callee.Display} with another provider than InvariantCulture", instruction);
        }

        if (popped[formatIndex] is not { Operation: ModelOperation.Text, Name: { } format })
            throw Refuse($"the method {callee.Display} with a format that is not a constant text", instruction);

        ModelValue?[] args;
        int restCount = types.Length - formatIndex - 1;
        if (restCount == 1 && types[^1].Kind == CilTypeKind.Array && types[^1].Element!.Is(PrimitiveTypeCode.Object))
        {
            if (state.FormatArrays is null || !state.FormatArrays.TryGetValue(popped[^1], out ModelValue?[]? items))
                throw Refuse($"the method {callee.Display} with an argument array that is not known", instruction);
            args = items;
        }
        else if (restCount is >= 1 and <= 3 && types.Skip(formatIndex + 1).All(static t => t.Is(PrimitiveTypeCode.Object)))
        {
            args = [.. popped.Skip(formatIndex + 1)];
        }
        else
        {
            throw Refuse($"the method {callee.Display}", instruction);
        }

        Push(state, FormattedText(callee, format, args, isInvariant, instruction));
        _usedThrowOnlyMessages = true;
        return true;
    }

    private ModelValue FormattedText(CilMethod callee, string format, ModelValue?[] args, bool isInvariant, CilInstruction instruction)
    {
        if (!IsSafeCompositeFormat(format, args.Length))
            throw Refuse($"the method {callee.Display} with a format that may fail", instruction);
        foreach (ModelValue? arg in args)
            if (!IsHarmlessFormatArg(arg, isInvariant, instruction))
                throw Refuse($"the method {callee.Display} with an argument whose text may fail or change state", instruction);
        // Each can have several places, and each place a width.
        return NewUnknownText(format.Length + (format.Count(static c => c == '{') * (MostFormatAlignment + (long)args.Select(a => a is null ? 0 : MostOfPart(a)).DefaultIfEmpty().Max())), instruction);
    }

    /// <summary>
    /// Validates a .NET composite format string: balanced braces (<c>{{</c>/<c>}}</c> allowed), every placeholder index in <c>0..argCount-1</c>,
    /// optional small alignment (<c>|alignment| &lt;= 1024</c>), and empty format specifier (no <c>:...</c> that could throw <c>FormatException</c>).
    /// </summary>
    private static bool IsSafeCompositeFormat(string format, int argCount)
    {
        int i = 0, len = format.Length;
        while (i < len)
        {
            char ch = format[i++];
            if (ch == '}')
            {
                if (i < len && format[i] == '}') { i++; continue; }
                return false;
            }
            if (ch != '{') continue;
            if (i < len && format[i] == '{') { i++; continue; }

            if (i >= len || format[i] is < '0' or > '9') return false;
            int index = 0;
            while (i < len && format[i] is >= '0' and <= '9')
            {
                index = index * 10 + (format[i++] - '0');
                if (index >= 1_000_000) return false;
            }
            if (index >= argCount) return false;

            while (i < len && format[i] == ' ') i++;
            if (i < len && format[i] == ',')
            {
                i++;
                while (i < len && format[i] == ' ') i++;
                if (i < len && format[i] == '-') i++;
                if (i >= len || format[i] is < '0' or > '9') return false;
                int align = 0;
                while (i < len && format[i] is >= '0' and <= '9')
                {
                    align = align * 10 + (format[i++] - '0');
                    if (align > MostFormatAlignment) return false;
                }
                while (i < len && format[i] == ' ') i++;
            }
            if (i < len && format[i] == ':')
            {
                i++;
                // Only an empty format specifier (e.g. "{0:}") is accepted.
                if (i >= len || format[i] != '}') return false;
            }
            if (i >= len || format[i] != '}') return false;
            i++;
        }
        return true;
    }

    private bool IsHarmlessFormatArg(ModelValue? arg, bool isInvariant, CilInstruction instruction)
    {
        if (arg is null || arg == _null) return true;
        if (IsCharacters(arg)) return IsShortText(arg) || HasRoomForLong(instruction);
        if (_boxed.TryGetValue(arg, out (ModelValue Value, KnownType Type) boxed)) return IsHarmlessFormatType(boxed.Type, isInvariant, instruction);
        return _boxedNullables.TryGetValue(arg, out KnownType? nullable) && IsHarmlessFormatType(nullable, isInvariant, instruction);
    }

    /// <summary>Whether a text that may be of any length can go into another one here. That is so where nobody catches the end of the memory, and a caller that does has to know of it.</summary>
    private bool HasRoomForLong(CilInstruction instruction)
    {
        if (CatchesEndOfMemory(instruction)) return false;
        RequireRoom(false, AnyText, instruction);
        return true;
    }

    private bool IsHarmlessFormatType(KnownType type, bool isInvariant, CilInstruction instruction)
        => IsHarmlessFormatType(type, isInvariant, allowString: false) || (IsHarmlessFormatType(type, isInvariant, allowString: true) && HasRoomForLong(instruction));

    /// <summary>Whether a text stands in the code and is short. A text that the method is given has a name too: that of the parameter.</summary>
    private static bool IsShortText(ModelValue text) => text is { Operation: ModelOperation.Text, Name.Length: <= MostFormatAlignment };

    private static bool IsHarmlessFormatType(KnownType type, bool isInvariant, bool allowString)
    {
        if (type.IsEnum) return true;
        if (type.IsNullable) return type.Arguments is [var inner] && IsHarmlessFormatType(inner, isInvariant, allowString);
        if (type.Element is not null || type.Assembly?.Name != "System.Private.CoreLib") return false;
        return type.Assembly.NameOf(type.Handle) switch
        {
            "System.String" => allowString,
            "System.DateTime" or "System.DateOnly" or "System.TimeOnly" or "System.DateTimeOffset" => isInvariant,
            var name => WrittenShort.Contains(name),
        };
    }

    /// <summary>The types of .NET of which a value is written with few characters.</summary>
    private static readonly HashSet<string> WrittenShort = ["System.Boolean", "System.Char", "System.Byte", "System.SByte", "System.Int16", "System.UInt16", "System.Int32", "System.UInt32", "System.Int64", "System.UInt64",
        "System.IntPtr", "System.UIntPtr", "System.Int128", "System.UInt128", "System.Half", "System.Single", "System.Double", "System.Decimal", "System.TimeSpan", "System.DateTime", "System.DateOnly", "System.TimeOnly",
        "System.DateTimeOffset"];

    // ---- DefaultInterpolatedStringHandler -------------------------------------------------

    private bool NewThrowMessageHandler(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        if (!_inThrowOnly || constructor.Assembly.Name != "System.Private.CoreLib"
            || constructor.TypeName != "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler")
            return false;
        bool isInvariant = ReadHandlerCtorArgs(constructor, instruction, state);
        ModelValue carrier = _values.Variable(ModelType.Opaque, null);
        _handlerCarriers.Add(carrier, isInvariant);
        Push(state, carrier);
        // The two numbers are small.
        NeedsNoRoom();
        _usedThrowOnlyMessages = true;
        return true;
    }

    private bool TryStoreMessageHandler(int localIndex, ModelValue value, CodeState state)
    {
        if (!IsInterpolatedStringHandler(_localTypes[localIndex]) || !_handlerCarriers.TryGetValue(value, out bool isInvariant)) return false;
        (state.MessageHandlers ??= [])[_parameters.Count + localIndex] = isInvariant;
        state.Locals[localIndex] = value;
        return true;
    }

    private bool ReadHandlerCtorArgs(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (types.Length is not (2 or 3))
            throw Refuse($"the method {callee.Display}", instruction);
        ModelValue? provider = types.Length == 3 ? Pop(state, instruction) : null;
        ModelValue formattedCount = PopNumber(state, instruction);
        ModelValue literalLength = PopNumber(state, instruction);
        if (!literalLength.IsLiteral || literalLength.Type != ModelType.Bits32 || literalLength.Literal > MostHandlerInitialCount
            || !formattedCount.IsLiteral || formattedCount.Type != ModelType.Bits32 || formattedCount.Literal > MostHandlerInitialCount)
            throw Refuse($"the method {callee.Display}", instruction);
        if (provider is null || provider == _null || provider == _culture) return false;
        if (provider == _invariantCulture) return true;
        throw Refuse($"the method {callee.Display} with another provider than InvariantCulture", instruction);
    }

    private bool CallOfStringCreateInterpolated(CilInstruction instruction, CodeState state)
    {
        ModelValue handlerAddr = Pop(state, instruction);
        ModelValue provider = Pop(state, instruction);
        if (!IsCulture(provider))
            throw Refuse("System.String.Create with another provider than InvariantCulture", instruction);
        if (handlerAddr.Place is not { Path.IsEmpty: true } place || state.MessageHandlers is null || !state.MessageHandlers.ContainsKey(place.Variable))
            throw Refuse("System.String.Create with an interpolated string handler that is not known", instruction);
        state.MessageHandlers.Remove(place.Variable);
        ModelValue text = Finish(state, place.Variable, instruction);
        state.Locals[place.Variable - _parameters.Count] = null;
        Push(state, text);
        _usedThrowOnlyMessages = true;
        return true;
    }

    private bool CallOfInterpolatedHandler(CilMethod callee, CilInstruction instruction, CodeState state, StepPlace? place)
    {
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (callee.IsConstructor)
        {
            bool isInvariant = ReadHandlerCtorArgs(callee, instruction, state);
            ModelValue handlerAddr = Pop(state, instruction);
            if (handlerAddr.Place is not { Path.IsEmpty: true } local
                || local.Variable < _parameters.Count || local.Variable >= _parameters.Count + _localTypes.Length
                || !IsInterpolatedStringHandler(_localTypes[local.Variable - _parameters.Count]))
                throw Refuse($"the method {callee.Display}", instruction);
            (state.MessageHandlers ??= [])[local.Variable] = isInvariant;
            state.Written = state.Written.SetItem(local.Variable, 0);
            _usedThrowOnlyMessages = true;
            return true;
        }

        if (callee.Name == "AppendLiteral" && types is [var litType] && IsString(litType))
        {
            ModelValue text = Pop(state, instruction);
            ModelValue handlerAddr = Pop(state, instruction);
            if (handlerAddr.Place is not { Path.IsEmpty: true } local || state.MessageHandlers is null || !state.MessageHandlers.ContainsKey(local.Variable))
                throw Refuse($"the method {callee.Display}", instruction);
            // AppendLiteral calls value.TryCopyTo(...) and throws NullReferenceException on null.
            if (!IsCharacters(text) || (place is not null ? Known(_values.IsNull(text), place) : _values.IsNull(text)) != _values.False)
                throw Refuse($"the method {callee.Display} with a text that may be null", instruction);
            if (!IsShortText(text) && !HasRoomForLong(instruction))
                throw Refuse($"the method {callee.Display}", instruction);
            AddTo(state, local.Variable, MostOfPart(text), instruction);
            _usedThrowOnlyMessages = true;
            return true;
        }

        if (callee.Name is "ToStringAndClear" or "ToString" && types.Length == 0)
        {
            ModelValue handlerAddr = Pop(state, instruction);
            if (handlerAddr.Place is not { Path.IsEmpty: true } local || state.MessageHandlers is null || !state.MessageHandlers.ContainsKey(local.Variable))
                throw Refuse($"the method {callee.Display}", instruction);
            ModelValue text = Finish(state, local.Variable, instruction);
            if (callee.Name == "ToStringAndClear")
            {
                state.MessageHandlers.Remove(local.Variable);
                state.Locals[local.Variable - _parameters.Count] = null;
            }
            Push(state, text);
            _usedThrowOnlyMessages = true;
            return true;
        }

        if (callee.Name == "AppendFormatted" && types.Length is >= 1 and <= 3)
        {
            var args = new ModelValue[types.Length];
            for (int i = types.Length - 1; i >= 0; i--) args[i] = Pop(state, instruction);
            ModelValue handlerAddr = Pop(state, instruction);
            if (handlerAddr.Place is not { Path.IsEmpty: true } local || state.MessageHandlers is null || !state.MessageHandlers.TryGetValue(local.Variable, out bool isInvariant))
                throw Refuse($"the method {callee.Display}", instruction);

            // Check optional alignment and format parameters.
            for (int i = 1; i < types.Length; i++)
            {
                if (types[i].Is(PrimitiveTypeCode.Int32))
                {
                    RequireWidth(args[i], instruction);
                }
                else if (IsString(types[i]))
                {
                    RequireKnownFormat(callee.TypeArguments is [var written] ? written : types[0], args[i], instruction);
                }
                else
                {
                    throw Refuse($"the method {callee.Display}", instruction);
                }
            }

            // Check the formatted value's type.
            ModelValue formatted = args[0];
            CilType valueType = callee.TypeArguments.Count == 1 ? callee.TypeArguments[0] : types[0];
            bool ok;
            if (valueType.Is(PrimitiveTypeCode.String))
                ok = (formatted == _null || IsCharacters(formatted) || IsAnyText(formatted)) && (IsShortText(formatted) || HasRoomForLong(instruction));
            else if (CodeTypes.ElementOfSpan(valueType) is { } spanElem && spanElem.Is(PrimitiveTypeCode.Char))
                ok = HasRoomForLong(instruction);
            else if (valueType.Is(PrimitiveTypeCode.Object))
                ok = IsHarmlessFormatArg(formatted, isInvariant, instruction);
            else
                ok = KnownType.TryFrom(_assembly, valueType) is { } known && IsHarmlessFormatType(known, isInvariant, instruction);

            if (!ok)
                throw Refuse($"the text of a value of the type {valueType.Text}", instruction);
            AddTo(state, local.Variable, CodeTypes.ElementOfSpan(valueType) is null ? MostOfPart(formatted, valueType) + MostFormatAlignment : Long, instruction);
            _usedThrowOnlyMessages = true;
            return true;
        }

        throw Refuse($"the method {callee.Display}", instruction);
    }

    // ---- verified ResX ResourceManager string getters -------------------------------------

    private enum ResGetKind { Other, Manager, Literal, Culture, Result }

    private readonly record struct ResGetSlot(ResGetKind Kind, string? First = null, string? Second = null);

    private enum ResManKind { Other, Cache, Null, Bool, IsCacheNull, Literal, TypeToken, TypeObj, Assembly, Made }

    private readonly record struct ResManSlot(ResManKind Kind, string? Text = null);

    /// <summary>
    /// Recognizes a strongly-typed ResX string getter (<c>ResourceManager.GetString("Key", resourceCulture)</c>) whose assembly embeds
    /// <c>&lt;BaseName&gt;.resources</c> with main-assembly fallback and whose key is not stored as a non-string object.
    /// </summary>
    private bool TryGetVerifiedResourceKey(CilMethod getter)
    {
        if (!getter.IsStatic || getter.IsConstructor || getter.IsOpen || getter.Address == 0
            || getter.Signature.ParameterTypes.Length != 0 || !IsString(getter.Signature.ReturnType))
            return false;
        if ((getter.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged | MethodImplAttributes.Synchronized)) != 0)
            return false;

        CodeAssembly asm = getter.Assembly;
        TypeDefinition decl = asm.Metadata.GetTypeDefinition(getter.DeclaringType);
        if (decl.GetGenericParameters().Count > 0) return false;
        if (HasStaticConstructor(asm, decl))
        {
            try { _assembly.Library.StaticFields.RequireNoEffect(asm, getter.DeclaringType, _models); }
            catch (NotModeledException) { return false; }
        }

        MethodBodyBlock body;
        List<CilInstruction> code;
        try
        {
            body = getter.BodyToFollow();
            code = CilCode.Read(body.GetILReader(), getter.Display);
        }
        catch (NotModeledException)
        {
            return false;
        }
        if (code.Count == 0 || body.ExceptionRegions.Length > 0) return false;

        int localCount = body.LocalSignature.IsNil ? 0 : asm.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(asm.Types, CilContext.None).Length;
        HashSet<int> validOffsets = [.. code.Select(static i => i.Offset)];
        var states = new Dictionary<int, (ResGetSlot[] Stack, ResGetSlot[] Locals)>
        {
            [code[0].Offset] = ([], new ResGetSlot[localCount]),
        };
        string? foundBase = null, foundKey = null;

        for (int idx = 0; idx < code.Count; idx++)
        {
            CilInstruction ins = code[idx];
            if (!states.TryGetValue(ins.Offset, out (ResGetSlot[] Stack, ResGetSlot[] Locals) start)) continue;
            var stack = new List<ResGetSlot>(start.Stack);
            var locals = (ResGetSlot[])start.Locals.Clone();
            bool fallsThrough = true;

            switch (ins.Operation)
            {
                case ILOpCode.Nop:
                    break;
                case ILOpCode.Ldnull:
                    stack.Add(new ResGetSlot(ResGetKind.Culture));
                    break;
                case ILOpCode.Ldstr:
                    stack.Add(new ResGetSlot(ResGetKind.Literal, asm.Metadata.GetUserString(MetadataTokens.UserStringHandle((int)ins.Operand & 0xffffff))));
                    break;
                case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                {
                    int n = ins.Operation is >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 ? ins.Operation - ILOpCode.Ldloc_0 : (int)ins.Operand;
                    if (n < 0 || n >= locals.Length) return false;
                    stack.Add(locals[n]);
                    break;
                }
                case >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 or ILOpCode.Stloc or ILOpCode.Stloc_s:
                {
                    int n = ins.Operation is >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 ? ins.Operation - ILOpCode.Stloc_0 : (int)ins.Operand;
                    if (stack.Count < 1 || n < 0 || n >= locals.Length) return false;
                    locals[n] = stack[^1];
                    stack.RemoveAt(stack.Count - 1);
                    break;
                }
                case ILOpCode.Ldsfld:
                {
                    (CodeAssembly? home, FieldDefinitionHandle fh) = TryFieldOf(asm, CilStack.TokenOf(ins));
                    if (home != asm) return false;
                    FieldDefinition fdef = asm.Metadata.GetFieldDefinition(fh);
                    if (fdef.GetDeclaringType() != getter.DeclaringType) return false;
                    CilType ftype = fdef.DecodeSignature(asm.Types, CilContext.None);
                    if (ftype.Kind != CilTypeKind.Named || ftype.Text != "System.Globalization.CultureInfo" || !IsCoreNamed(ftype)) return false;
                    stack.Add(new ResGetSlot(ResGetKind.Culture));
                    break;
                }
                case ILOpCode.Call or ILOpCode.Callvirt:
                {
                    CilMethod? called = TryResolveForThrowAnalysis(asm, ins, CilContext.None);
                    if (called is null) return false;
                    if (called.IsStatic && called.Assembly == asm && called.DeclaringType == getter.DeclaringType
                        && called.Signature.ParameterTypes.Length == 0
                        && TryGetResourceManagerBaseName(called) is { } baseName)
                    {
                        stack.Add(new ResGetSlot(ResGetKind.Manager, baseName));
                        break;
                    }
                    if (!called.IsStatic && called.Name == "GetString" && called.TypeName == "System.Resources.ResourceManager" && called.Assembly.IsPartOfDotnet)
                    {
                        int pc = called.Signature.ParameterTypes.Length;
                        if (pc == 2 && IsString(called.Signature.ParameterTypes[0])
                            && called.Signature.ParameterTypes[1] is { Kind: CilTypeKind.Named, Text: "System.Globalization.CultureInfo" } ct && IsCoreNamed(ct)
                            && stack.Count >= 3 && stack[^3] is { Kind: ResGetKind.Manager, First: { } b2 }
                            && stack[^2] is { Kind: ResGetKind.Literal, First: { } k2 }
                            && stack[^1].Kind == ResGetKind.Culture)
                        {
                            stack.RemoveRange(stack.Count - 3, 3);
                            stack.Add(new ResGetSlot(ResGetKind.Result, b2, k2));
                            break;
                        }
                        if (pc == 1 && IsString(called.Signature.ParameterTypes[0])
                            && stack.Count >= 2 && stack[^2] is { Kind: ResGetKind.Manager, First: { } b1 }
                            && stack[^1] is { Kind: ResGetKind.Literal, First: { } k1 })
                        {
                            stack.RemoveRange(stack.Count - 2, 2);
                            stack.Add(new ResGetSlot(ResGetKind.Result, b1, k1));
                            break;
                        }
                    }
                    return false;
                }
                case ILOpCode.Br or ILOpCode.Br_s:
                {
                    int target = (int)ins.Operand;
                    if (target <= ins.Offset || !validOffsets.Contains(target) || !MergeGet(target, stack, locals)) return false;
                    fallsThrough = false;
                    break;
                }
                case ILOpCode.Ret:
                {
                    if (stack.Count != 1 || stack[0] is not { Kind: ResGetKind.Result, First: { } bName, Second: { } key }) return false;
                    if (foundBase is not null && (foundBase != bName || foundKey != key)) return false;
                    foundBase = bName;
                    foundKey = key;
                    fallsThrough = false;
                    break;
                }
                default:
                    return false;
            }

            if (fallsThrough)
            {
                if (idx + 1 >= code.Count || !MergeGet(code[idx + 1].Offset, stack, locals)) return false;
            }
        }

        if (foundBase is null || foundKey is null) return false;
        if (asm.HasSatelliteResourceFallback) return false;
        if (asm.EmbeddedResourceNonStringKeys(foundBase) is not { } nonStrings) return false;
        return !nonStrings.Contains(foundKey);

        bool MergeGet(int target, List<ResGetSlot> stack, ResGetSlot[] locals)
        {
            if (!states.TryGetValue(target, out (ResGetSlot[] Stack, ResGetSlot[] Locals) existing))
            {
                states.Add(target, ([.. stack], [.. locals]));
                return true;
            }
            if (existing.Stack.Length != stack.Count) return false;
            for (int i = 0; i < existing.Stack.Length; i++)
                if (existing.Stack[i] != stack[i]) existing.Stack[i] = default;
            for (int i = 0; i < existing.Locals.Length; i++)
                if (existing.Locals[i] != locals[i]) existing.Locals[i] = default;
            return true;
        }
    }

    private static string? TryGetResourceManagerBaseName(CilMethod getMan)
    {
        if (!getMan.IsStatic || getMan.IsConstructor || getMan.IsOpen || getMan.Address == 0 || getMan.Signature.ParameterTypes.Length != 0)
            return null;
        if ((getMan.Implementation & (MethodImplAttributes.CodeTypeMask | MethodImplAttributes.InternalCall | MethodImplAttributes.Unmanaged | MethodImplAttributes.Synchronized)) != 0)
            return null;
        CilType retType = getMan.Signature.ReturnType;
        if (retType.Kind != CilTypeKind.Named || retType.Text != "System.Resources.ResourceManager" || retType.Assembly is null)
            return null;
        try { if (!retType.Assembly.Resolve(retType.Handle).Assembly.IsPartOfDotnet) return null; }
        catch (NotModeledException) { return null; }

        CodeAssembly asm = getMan.Assembly;
        MethodBodyBlock body;
        List<CilInstruction> code;
        try
        {
            body = getMan.BodyToFollow();
            code = CilCode.Read(body.GetILReader(), getMan.Display);
        }
        catch (NotModeledException)
        {
            return null;
        }
        if (code.Count == 0 || body.ExceptionRegions.Length > 0) return null;

        int localCount = body.LocalSignature.IsNil ? 0 : asm.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(asm.Types, CilContext.None).Length;
        HashSet<int> validOffsets = [.. code.Select(static i => i.Offset)];
        var states = new Dictionary<int, (ResManSlot[] Stack, ResManSlot[] Locals, bool CacheNonNull)>
        {
            [code[0].Offset] = ([], new ResManSlot[localCount], false),
        };

        FieldDefinitionHandle? cacheField = null;
        string? baseName = null;
        bool sawReturn = false;

        for (int idx = 0; idx < code.Count; idx++)
        {
            CilInstruction ins = code[idx];
            if (!states.TryGetValue(ins.Offset, out (ResManSlot[] Stack, ResManSlot[] Locals, bool CacheNonNull) start)) continue;
            var stack = new List<ResManSlot>(start.Stack);
            var locals = (ResManSlot[])start.Locals.Clone();
            bool cacheNonNull = start.CacheNonNull;
            bool fallsThrough = true;

            switch (ins.Operation)
            {
                case ILOpCode.Nop:
                    break;
                case ILOpCode.Dup:
                    if (stack.Count < 1) return null;
                    stack.Add(stack[^1]);
                    break;
                case ILOpCode.Pop:
                    if (stack.Count < 1) return null;
                    stack.RemoveAt(stack.Count - 1);
                    break;
                case ILOpCode.Ldnull:
                    stack.Add(new ResManSlot(ResManKind.Null));
                    break;
                case ILOpCode.Ldstr:
                    stack.Add(new ResManSlot(ResManKind.Literal, asm.Metadata.GetUserString(MetadataTokens.UserStringHandle((int)ins.Operand & 0xffffff))));
                    break;
                case ILOpCode.Ldtoken:
                {
                    EntityHandle tok = CilStack.TokenOf(ins);
                    if (tok.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference)) return null;
                    (CodeAssembly? resolvedAsm, TypeDefinitionHandle resolvedType) = TryResolveType(asm, tok);
                    if (resolvedAsm != asm || resolvedType != getMan.DeclaringType) return null;
                    stack.Add(new ResManSlot(ResManKind.TypeToken));
                    break;
                }
                case ILOpCode.Ldc_i4_0:
                    stack.Add(new ResManSlot(ResManKind.Bool));
                    break;
                case >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 or ILOpCode.Ldloc or ILOpCode.Ldloc_s:
                {
                    int n = ins.Operation is >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 ? ins.Operation - ILOpCode.Ldloc_0 : (int)ins.Operand;
                    if (n < 0 || n >= locals.Length) return null;
                    stack.Add(locals[n]);
                    break;
                }
                case >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 or ILOpCode.Stloc or ILOpCode.Stloc_s:
                {
                    int n = ins.Operation is >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 ? ins.Operation - ILOpCode.Stloc_0 : (int)ins.Operand;
                    if (stack.Count < 1 || n < 0 || n >= locals.Length) return null;
                    locals[n] = stack[^1];
                    stack.RemoveAt(stack.Count - 1);
                    break;
                }
                case ILOpCode.Ceq:
                {
                    if (stack.Count < 2) return null;
                    ResManSlot a = stack[^2], b = stack[^1];
                    stack.RemoveRange(stack.Count - 2, 2);
                    bool isCacheNull = (a.Kind == ResManKind.Cache && b.Kind == ResManKind.Null)
                        || (a.Kind == ResManKind.Null && b.Kind == ResManKind.Cache);
                    stack.Add(new ResManSlot(isCacheNull ? ResManKind.IsCacheNull : ResManKind.Bool));
                    break;
                }
                case ILOpCode.Ldsfld:
                {
                    if (!CheckCacheField(CilStack.TokenOf(ins))) return null;
                    stack.Add(new ResManSlot(ResManKind.Cache));
                    break;
                }
                case ILOpCode.Stsfld:
                {
                    if (stack.Count < 1 || stack[^1] is not { Kind: ResManKind.Made, Text: { } name } || !CheckCacheField(CilStack.TokenOf(ins)))
                        return null;
                    if (baseName is not null && baseName != name) return null;
                    baseName = name;
                    cacheNonNull = true;
                    stack.RemoveAt(stack.Count - 1);
                    break;
                }
                case ILOpCode.Newobj:
                {
                    CilMethod? ctor = TryResolveForThrowAnalysis(asm, ins, CilContext.None);
                    if (ctor is not { IsConstructor: true, TypeName: "System.Resources.ResourceManager", Assembly.IsPartOfDotnet: true }
                        || ctor.Signature.ParameterTypes.Length != 2
                        || !IsString(ctor.Signature.ParameterTypes[0])
                        || ctor.Signature.ParameterTypes[1].Text != "System.Reflection.Assembly")
                        return null;
                    if (stack.Count < 2 || stack[^2] is not { Kind: ResManKind.Literal, Text: { } name } || stack[^1].Kind != ResManKind.Assembly)
                        return null;
                    stack.RemoveRange(stack.Count - 2, 2);
                    stack.Add(new ResManSlot(ResManKind.Made, name));
                    break;
                }
                case ILOpCode.Call or ILOpCode.Callvirt:
                {
                    CilMethod? called = TryResolveForThrowAnalysis(asm, ins, CilContext.None);
                    if (called is null || !called.Assembly.IsPartOfDotnet) return null;
                    if (called is { TypeName: "System.Type", Name: "GetTypeFromHandle", IsStatic: true, Signature.ParameterTypes.Length: 1 }
                        && stack.Count >= 1 && stack[^1].Kind == ResManKind.TypeToken)
                    {
                        stack[^1] = new ResManSlot(ResManKind.TypeObj);
                        break;
                    }
                    if (called is { TypeName: "System.Reflection.IntrospectionExtensions", Name: "GetTypeInfo", IsStatic: true, Signature.ParameterTypes.Length: 1 }
                        && stack.Count >= 1 && stack[^1].Kind == ResManKind.TypeObj)
                    {
                        break;
                    }
                    if (called is { TypeName: "System.Type" or "System.Reflection.TypeInfo", Name: "get_Assembly", IsStatic: false, Signature.ParameterTypes.Length: 0 }
                        && stack.Count >= 1 && stack[^1].Kind == ResManKind.TypeObj)
                    {
                        stack[^1] = new ResManSlot(ResManKind.Assembly);
                        break;
                    }
                    if (called is { TypeName: "System.Object", Name: "ReferenceEquals", IsStatic: true, Signature.ParameterTypes.Length: 2, Assembly.Name: "System.Private.CoreLib" }
                        && stack.Count >= 2)
                    {
                        ResManSlot a = stack[^2], b = stack[^1];
                        stack.RemoveRange(stack.Count - 2, 2);
                        bool isCacheNull = (a.Kind == ResManKind.Cache && b.Kind == ResManKind.Null)
                            || (a.Kind == ResManKind.Null && b.Kind == ResManKind.Cache);
                        stack.Add(new ResManSlot(isCacheNull ? ResManKind.IsCacheNull : ResManKind.Bool));
                        break;
                    }
                    return null;
                }
                case ILOpCode.Br or ILOpCode.Br_s:
                {
                    int target = (int)ins.Operand;
                    if (target <= ins.Offset || !validOffsets.Contains(target) || !MergeMan(target, stack, locals, cacheNonNull)) return null;
                    fallsThrough = false;
                    break;
                }
                case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                {
                    int target = (int)ins.Operand;
                    if (stack.Count < 1 || target <= ins.Offset || !validOffsets.Contains(target)) return null;
                    ResManSlot cond = stack[^1];
                    stack.RemoveAt(stack.Count - 1);
                    bool isTrue = ins.Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s;
                    bool targetNonNull = cacheNonNull || (isTrue ? cond.Kind == ResManKind.Cache : cond.Kind == ResManKind.IsCacheNull);
                    bool fallNonNull = cacheNonNull || (isTrue ? cond.Kind == ResManKind.IsCacheNull : cond.Kind == ResManKind.Cache);
                    if (!MergeMan(target, stack, locals, targetNonNull)) return null;
                    cacheNonNull = fallNonNull;
                    break;
                }
                case ILOpCode.Ret:
                {
                    if (stack.Count != 1) return null;
                    if (stack[0] is { Kind: ResManKind.Made, Text: { } name })
                    {
                        if (baseName is not null && baseName != name) return null;
                        baseName = name;
                    }
                    else if (stack[0].Kind != ResManKind.Cache || !cacheNonNull)
                    {
                        return null;
                    }
                    sawReturn = true;
                    fallsThrough = false;
                    break;
                }
                default:
                    return null;
            }

            if (fallsThrough)
            {
                if (idx + 1 >= code.Count || !MergeMan(code[idx + 1].Offset, stack, locals, cacheNonNull)) return null;
            }
        }

        return sawReturn && cacheField is not null ? baseName : null;

        bool CheckCacheField(EntityHandle token)
        {
            (CodeAssembly? home, FieldDefinitionHandle fh) = TryFieldOf(asm, token);
            if (home != asm) return false;
            if (cacheField is { } prev) return prev == fh;
            FieldDefinition fdef = asm.Metadata.GetFieldDefinition(fh);
            if (fdef.GetDeclaringType() != getMan.DeclaringType || (fdef.Attributes & FieldAttributes.Static) == 0) return false;
            if (!asm.FieldsWrittenOnce.Contains(fh)) return false;
            CilType ftype = fdef.DecodeSignature(asm.Types, CilContext.None);
            if (ftype.Kind != CilTypeKind.Named || ftype.Text != "System.Resources.ResourceManager") return false;
            cacheField = fh;
            return true;
        }

        bool MergeMan(int target, List<ResManSlot> stack, ResManSlot[] locals, bool nonNull)
        {
            if (!states.TryGetValue(target, out (ResManSlot[] Stack, ResManSlot[] Locals, bool CacheNonNull) existing))
            {
                states.Add(target, ([.. stack], [.. locals], nonNull));
                return true;
            }
            if (existing.Stack.Length != stack.Count) return false;
            for (int i = 0; i < existing.Stack.Length; i++)
            {
                if (existing.Stack[i] == stack[i]) continue;
                bool bothResMan = existing.Stack[i].Kind is ResManKind.Cache or ResManKind.Made
                    && stack[i].Kind is ResManKind.Cache or ResManKind.Made;
                existing.Stack[i] = bothResMan ? new ResManSlot(ResManKind.Cache) : default;
            }
            for (int i = 0; i < existing.Locals.Length; i++)
                if (existing.Locals[i] != locals[i]) existing.Locals[i] = default;
            states[target] = (existing.Stack, existing.Locals, existing.CacheNonNull && nonNull);
            return true;
        }
    }

    private static (CodeAssembly? Assembly, FieldDefinitionHandle Field) TryFieldOf(CodeAssembly from, EntityHandle token)
    {
        try { return CodeTypes.FieldOf(from, token); }
        catch (NotModeledException) { return (null, default); }
    }

    private static (CodeAssembly? Assembly, TypeDefinitionHandle Type) TryResolveType(CodeAssembly from, EntityHandle token)
    {
        try { return from.Resolve(token); }
        catch (NotModeledException) { return (null, default); }
    }
}
