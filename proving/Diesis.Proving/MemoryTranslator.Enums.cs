// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Enums. .NET reads the names of one from the file of its assembly when it is asked for the first time, and keeps them. They are not in the memory of a model: where the code says which enum it is, the model has the names itself.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private const string ClassOfEnums = "System.Enum";

    /// <summary>The names of an enum, its values, and whether a number without a name is taken apart.</summary>
    private sealed record NamesOfEnum(CilType Type, ModelValue Names, ModelValue Values, ModelValue AsFlags);

    private readonly Dictionary<(CilType Type, bool AsFlags), NamesOfEnum> _enums = [];

    private readonly Dictionary<CilType, EnumTable?> _tablesOfEnums = [];

    private EnumTable? TableOf(CilType type)
    {
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return null;
        if (!_tablesOfEnums.TryGetValue(type, out EnumTable? table)) _tablesOfEnums.Add(type, table = EnumTable.Of(type));
        return table;
    }

    /// <summary>The names with which a number of an enum is written. Null for a type that is none, and for one whose names no model has.</summary>
    private NamesOfEnum? NamesOf(CilType type, bool? asFlags = null)
    {
        if (TableOf(type) is not { } table) return null;
        bool takesApart = asFlags ?? table.AreFlags;
        if (_enums.TryGetValue((type, takesApart), out NamesOfEnum? known)) return known;
        IReadOnlyList<(ulong Value, string Name)> said = table.Said(takesApart);
        return _enums[(type, takesApart)] = new NamesOfEnum(type, UnitsOf(string.Join(',', said.Select(static s => s.Name))), ValuesOf(said), _values.Bool(takesApart));
    }

    private ModelValue ValuesOf(IEnumerable<(ulong Value, string Name)> rows) => _values.Elements(ModelType.Bits64, [.. rows.Select(r => Number(r.Value))]);

    // ---- an enum as a text ----------------------------------------------------------------

    /// <summary>How <c>ToString</c> of an enum writes a number.</summary>
    /// <returns><c>G</c>, <c>D</c>, <c>X</c> or <c>F</c>. Null for a format that no enum takes.</returns>
    private static char? EnumFormat(string? format) => string.IsNullOrEmpty(format) ? 'G' : format.Length == 1 && char.ToUpperInvariant(format[0]) is 'G' or 'D' or 'X' or 'F' && format[0] < 128 ? char.ToUpperInvariant(format[0]) : null;

    /// <summary>The characters for a number of an enum. The provider has no say in it: without a name, the culture of the thread has the sign.</summary>
    private ModelValue? UnitsForEnum(ModelValue leaf, CilType type, string? format, MemoryState state)
    {
        CilType number = CodeTypes.Underlying(type);
        if (EnumFormat(format) is not { } kind) return null;
        if (kind == 'X') return _values.Calculate(RealFunction.Named("Dotnet.hexadecimal"), _values.Resize(leaf, 64, signed: false), _values.True, _values.Literal(32, (uint)leaf.Type.Width / 4));
        ModelValue digits = UnitsFor(leaf, number, null, Number(0), state);
        if (kind == 'D' || NamesOf(type, kind == 'F' ? true : null) is not { } names) return digits;
        return _values.Calculate(RealFunction.Named("Dotnet.enumUnits"), names.Names, names.Values, names.AsFlags, _values.Resize(leaf, 64, signed: false), digits);
    }

    private static Meaning? MeaningOfEnum(CilMethod called, int count) => (called.Name, count) switch
    {
        ("ToString", _) when !called.IsStatic => WriteEnum,
        ("InternalGetCorElementType", _) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue given = c.Given[0].Single;
            if ((c.Method.IsStatic ? t.NamedType(given) : t.ExactOf(given, s)) is { } type && t.TableOf(type) is { } table) Push(s, StackKind.Int32, t._values.Literal(32, (uint)KindOf(table.Number)));
            else t.CallAsItIs(c, s, ref at);
        },
        ("HasFlag", 1) => HasFlags,
        ("GetName", 1) when called.TypeArguments.Count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.NamesOf(c.TypeArgument, asFlags: false) is not { } names)
            {
                t.CallAsItIs(c, s, ref at);
                return;
            }
            ModelValue leaf = t.Written(t.Narrow(c.Given[0], t.LayoutOf(c.TypeArgument, c.Instruction), c.Instruction), s, c.Instruction)[0], n = t._values.Resize(leaf, 64, signed: false);
            ModelValue units = t._values.Calculate(RealFunction.Named("Dotnet.enumUnits"), names.Names, names.Values, names.AsFlags, n, t.NoCharacters);
            ModelValue isThere = t.IsAmong(names.Values, n), text = t.Of("keptName", s.Memory, t.NameIn(names.Type, c.Instruction), units);
            s.Memory = t._values.Select(isThere, t.Of("withText", t.Of("ask", s.Memory), text, units), s.Memory);
            Push(s, t.OnObject(t.TypeOfText, t._values.Select(isThere, text, t.Number(0))));
        },
        ("IsDefined", 1) when called.TypeArguments.Count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.NamesOf(c.TypeArgument) is not { } names) t.CallAsItIs(c, s, ref at);
            else t.PushBool(s, t.IsAmong(names.Values, t._values.Resize(t.Written(t.Narrow(c.Given[0], t.LayoutOf(c.TypeArgument, c.Instruction), c.Instruction), s, c.Instruction)[0], 64, signed: false)));
        },
        ("IsDefined", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue value = c.Given[1].Single;
            if (t.NamedType(c.Given[0].Single) is not { } type || t.NamesOf(type) is not { } names || t.ExactOf(value, s) != type) t.CallAsItIs(c, s, ref at);
            else t.PushBool(s, t.IsAmong(names.Values, t._values.Resize(t.NumberInBox(value, type, c.Instruction, s), 64, signed: false)));
        },
        ("CompareTo" or "Equals", 1) or ("GetHashCode", 0) => AskNumberOfEnum,
        ("Parse" or "TryParse", _) => MeaningOfReading(called),
        // The one for an object asks what number is in it.
        ("ToObject", 2) when called.Signature.ParameterTypes[1].Kind == CilTypeKind.Primitive && IsWholeNumber(called.Signature.ParameterTypes[1]) => NumberAsEnum,
        _ => null,
    };

    /// <summary>The number that .NET has for the type below an enum.</summary>
    private static int KindOf(CilType number) => number.Primitive switch
    {
        PrimitiveTypeCode.SByte => 4,
        PrimitiveTypeCode.Byte => 5,
        PrimitiveTypeCode.Int16 => 6,
        PrimitiveTypeCode.UInt16 => 7,
        PrimitiveTypeCode.Int32 => 8,
        PrimitiveTypeCode.UInt32 => 9,
        PrimitiveTypeCode.Int64 => 10,
        _ => 11,
    };

    private ModelValue IsAmong(ModelValue values, ModelValue n) => _values.Calculate(RealFunction.Named("Dotnet.isAmong"), values, n);

    /// <summary>The number in a box. Nobody writes to one while it is read.</summary>
    private ModelValue NumberInBox(ModelValue box, CilType type, CilInstruction instruction, MemoryState state) => ReadAt(state.Memory, PlaceAt(box, Number(0), Number(0), null), LayoutOf(type, instruction))[0]!;

    /// <summary><c>Enum.ToObject</c>: a box with the bits of a number.</summary>
    private static void NumberAsEnum(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (t.NamedType(call.Given[0].Single) is not { } type || t.TableOf(type) is null)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        MemoryLayout layout = t.LayoutOf(type, call.Instruction), from = t.LayoutOf(call.Method.Signature.ParameterTypes[1], call.Instruction);
        ModelValue number = t.Written(t.Narrow(call.Given[1], from, call.Instruction), state, call.Instruction)[0];
        bool isSigned = call.Method.Signature.ParameterTypes[1].Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64;
        Push(state, t.OnObject(call.Method.Signature.ReturnType, t.BoxOf(type, t.OnStack(layout, [t._values.Resize(number, layout.Leaves[0].Width, isSigned)], call.Instruction), call.Instruction, state, ref at)));
    }

    private static void WriteEnum(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue box = call.Given[0].Single;
        (string? format, bool isKnown) = (null, true);
        CilType[] parameters = [.. call.Method.Signature.ParameterTypes];
        for (int i = 0; i < parameters.Length; i++)
        {
            // A provider has no say here.
            if (parameters[i].Is(PrimitiveTypeCode.String) && call.Given[i + 1].Single is var given && !(given.IsLiteral && given.Literal == 0)) isKnown = (format = KnownTextOf(given)) is not null;
        }
        if (!isKnown || t.ExactOf(box, state) is not { } type || t.TableOf(type) is null)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.AskForObject(box, state, ref at)) return;
        ModelValue leaf = t.NumberInBox(box, type, call.Instruction, state);
        if (t.UnitsForEnum(leaf, type, format, state) is not { } units)
        {
            t.Fails(t._values.True, "System.FormatException", state, ref at);
            return;
        }
        char kind = EnumFormat(format)!.Value;
        if (kind == 'X')
        {
            t.PushNewText(units, state);
            return;
        }
        bool isSigned = CodeTypes.Underlying(type).Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64;
        ModelValue before = state.Memory, wide = t._values.Resize(leaf, 64, isSigned);
        if (kind == 'D')
        {
            t.PushText(t.Of("numberText", before, wide), units, t.Of("makeWrittenNumber", before, wide, units), state);
            return;
        }
        NamesOfEnum names = t.NamesOf(type, kind == 'F' ? true : null)!;
        ModelValue[] asked = [t.NameIn(type, call.Instruction), names.Names, names.Values, names.AsFlags, t._values.Resize(leaf, 64, signed: false), wide];
        t.PushText(t.Of("enumText", [before, .. asked]), units, t.Of("makeEnumText", [before, .. asked, units]), state);
    }

    /// <summary><c>HasFlag</c>: whether all bits of one number are in another one of the same enum.</summary>
    private static void HasFlags(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue box = call.Given[0].Single, other = call.Given[1].Single;
        // Two enums that are made from one type library can be taken for each other.
        if (t.ExactOf(box, state) is not { } type || t.TableOf(type) is null || IsFromTypeLibrary(type))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.AskForObject(box, state, ref at) || !t.Fails(t.IsNull(other), "System.ArgumentNullException", state, ref at) || !t.Fails(t._values.Not(t.IsExactly(state, other, type, call.Instruction)), "System.ArgumentException", state, ref at)) return;
        ModelValue flags = t.NumberInBox(other, type, call.Instruction, state);
        t.PushBool(state, t._values.Equal(t._values.Binary(ModelOperation.And, t.NumberInBox(box, type, call.Instruction, state), flags), flags));
    }

    private static bool IsFromTypeLibrary(CilType type)
    {
        CilType declared = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
        CustomAttributeHandleCollection attributes = assembly.Metadata.GetTypeDefinition(handle).GetCustomAttributes();
        return assembly.HasAttribute(attributes, "System.Runtime.InteropServices.TypeIdentifierAttribute") || assembly.HasAttribute(attributes, "System.Runtime.InteropServices.GuidAttribute");
    }

    /// <summary><c>CompareTo</c>, <c>Equals</c> and <c>GetHashCode</c> of an enum: those of its numbers.</summary>
    private static void AskNumberOfEnum(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue box = call.Given[0].Single;
        if (t.ExactOf(box, state) is not { } type || t.TableOf(type) is not { } table)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.AskForObject(box, state, ref at)) return;
        if (call.Method.Name == "GetHashCode")
        {
            t.CallNumber("GetHashCode", box, type, table.Number, null, call, state, ref at);
            return;
        }
        ModelValue other = call.Given[1].Single, isNull = t.IsNull(other), isOne = t.IsExactly(state, other, type, call.Instruction);
        if (call.Method.Name == "Equals")
        {
            // What is in the other one is only read where there is one.
            if (t.Either(isOne, state, ref at, (MemoryState s, ref StepPlace? _) => t._values.Equal(t.NumberInBox(box, type, call.Instruction, s), t.NumberInBox(other, type, call.Instruction, s)), (MemoryState _, ref StepPlace? _) => t._values.False) is { } same) t.PushBool(state, same);
            return;
        }
        if (!t.Fails(t._values.Not(t._values.Or(isNull, isOne)), "System.ArgumentException", state, ref at)) return;
        if (t.Either(isNull, state, ref at, (MemoryState _, ref StepPlace? _) => t._values.Literal(32, 1), (MemoryState s, ref StepPlace? there) =>
        {
            t.CallNumber("CompareTo", box, type, table.Number, t.NumberInBox(other, type, call.Instruction, s), call, s, ref there);
            return there is null ? null : t.Pop(s, call.Instruction).Single;
        }) is { } order) Push(state, StackKind.Int32, order);
    }

    /// <summary>Calls a method of the type below an enum for the number in a box.</summary>
    private void CallNumber(string name, ModelValue box, CilType type, CilType number, ModelValue? other, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CodeAssembly core = _method.Assembly.Library.Load(RunMemory.CoreLibrary);
        if (!core.TryFindType("System." + number.Primitive, out TypeDefinitionHandle its)) throw Refuse(name, call.Instruction);
        CilMethod method = CilMethod.OfType(core, its).Single(m => m.Name == name && (other is null ? m.Signature.ParameterTypes.Length == 0 : m.Signature.ParameterTypes is [{ Kind: CilTypeKind.Primitive } only] && only.Primitive == number.Primitive));
        MemorySlot self = PlaceAt(box, Number(0), Number(0), LayoutOf(type, call.Instruction)) with { IsInObject = true };
        CallKnown(method, other is null ? [self] : [self, OnStack(LayoutOf(number, call.Instruction), [other], call.Instruction)], call.Instruction, state, ref at);
    }

    // ---- an enum out of a text ------------------------------------------------------------

    /// <summary><c>Parse</c> and <c>TryParse</c>: the type is a type argument or the first parameter.</summary>
    private static Meaning? MeaningOfReading(CilMethod called)
    {
        CilType[] parameters = [.. called.Signature.ParameterTypes];
        int first = called.TypeArguments.Count == 1 ? 0 : 1;
        if (!called.IsStatic || (first == 1 && parameters[0].Text != "System.Type") || parameters.Length <= first || !(parameters[first].Is(PrimitiveTypeCode.String) || parameters[first] is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1" })) return null;
        // The ones that .NET has for itself say with one more parameter whether they throw.
        return parameters[(first + 1)..].Count(static p => p.Is(PrimitiveTypeCode.Boolean)) < 2 ? ReadEnum : null;
    }

    private static void ReadEnum(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType[] parameters = [.. call.Method.Signature.ParameterTypes];
        int first = call.Method.TypeArguments.Count == 1 ? 0 : 1;
        bool throws = call.Method.Name == "Parse", isText = parameters[first].Is(PrimitiveTypeCode.String);
        if ((first == 0 ? call.TypeArgument : t.NamedType(call.Given[0].Single)) is not { } type || t.TableOf(type) is not { } table)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        MemorySlot text = call.Given[first];
        if (isText && throws && !t.Fails(t.IsNull(text.Single), "System.ArgumentNullException", state, ref at)) return;
        MemoryLayout number = t.LayoutOf(table.Number, call.Instruction);
        int bits = number.Leaves[0].Width;
        bool isSigned = table.Number.Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64;
        // Without a text there is nothing to read, as in one without a character.
        if ((isText ? t.UnitsOf(text.Single, state) : t.UnitsOfSpan(text, call, state, ref at)) is not { } units) return;
        ModelValue isAnyCase = parameters.Length > first + 1 && parameters[first + 1].Is(PrimitiveTypeCode.Boolean) ? t._values.Not(t._values.Equal(call.Given[first + 1].Single, t._values.Literal(32, 0))) : t._values.False;
        ModelValue read = t._values.Calculate(RealFunction.Named("Dotnet.readEnum"), t.UnitsOf(string.Join(',', table.All.Select(static a => a.Name))), t.ValuesOf(table.All), isAnyCase, t._values.Literal(32, (uint)bits), t._values.Bool(isSigned), units);
        ModelValue status = t._values.Part(read, 0), found = t._values.Resize(t._values.Part(read, 1), bits, signed: false), isRead = t._values.Equal(status, t._values.Literal(32, 0));
        if (throws)
        {
            if (!t.Fails(t._values.Equal(status, t._values.Literal(32, 1)), "System.ArgumentException", state, ref at) || !t.Fails(t._values.Not(isRead), "System.OverflowException", state, ref at)) return;
            if (first == 0) Push(state, t.OnStack(t.LayoutOf(type, call.Instruction), [found], call.Instruction));
            else Push(state, t.OnObject(call.Method.Signature.ReturnType, t.BoxOf(type, t.OnStack(t.LayoutOf(type, call.Instruction), [found], call.Instruction), call.Instruction, state, ref at)));
            return;
        }
        int last = call.Given.Length - 1;
        if (first == 0)
        {
            if (t.Write(state, t.PlaceIn(call, last), t.LayoutOf(type, call.Instruction), [found], ValueSource.Own, call.Instruction, ref at)) t.PushBool(state, isRead);
            return;
        }
        ModelValue? made = t.Either(isRead, state, ref at, (MemoryState s, ref StepPlace? there) => t.BoxOf(type, t.OnStack(t.LayoutOf(type, call.Instruction), [found], call.Instruction), call.Instruction, s, ref there), (MemoryState _, ref StepPlace? _) => t.Number(0));
        if (made is null || at is null) return;
        CilType any = t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        if (t.Write(state, t.PlaceIn(call, last), t.LayoutOf(any, call.Instruction), [made], ValueSource.Own, call.Instruction, ref at)) t.PushBool(state, isRead);
    }
}
