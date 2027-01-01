// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

internal enum CilTypeKind
{
    /// <summary>One of the types that have a code of their own: numbers, <c>bool</c>, <c>char</c>, <c>string</c>, <c>object</c>, <c>void</c>.</summary>
    Primitive,

    /// <summary>A class, struct, interface, delegate or enum, by name.</summary>
    Named,

    /// <summary>An array with one dimension that begins at 0.</summary>
    Array,

    /// <summary>A generic type with its arguments.</summary>
    Generic,

    /// <summary>Anything else: a reference, a pointer, a type parameter, an array with several dimensions, a function pointer.</summary>
    Other,

    /// <summary>What stands for a type parameter in a model for all classes at once: a class, an interface, an array or a delegate, and nobody says which. See <see cref="AnyClass"/>.</summary>
    AnyClass,
}

/// <summary>A type as a signature names it.</summary>
/// <param name="Kind">What it is.</param>
/// <param name="Text">How it is written, for messages. Two types can be written in one way: two libraries can each have an <c>enum Level</c>, and <c>A&lt;int&gt;.B</c> is not <c>A.B&lt;int&gt;</c>.</param>
internal sealed record CilType(CilTypeKind Kind, string Text)
{
    public PrimitiveTypeCode Primitive { get; init; }

    /// <summary>For a named type, where it is defined or referred to.</summary>
    public EntityHandle Handle { get; init; }

    /// <summary>For a named type, the assembly whose metadata <see cref="Handle"/> belongs to.</summary>
    public CodeAssembly? Assembly { get; init; }

    /// <summary>Whether a signature says that it is a struct or an enum.</summary>
    public bool IsValueType { get; init; }

    /// <summary>For an array the type of its elements, for a reference that of the place, and for a generic type its declaration.</summary>
    public CilType? Element { get; init; }

    /// <summary>Whether a variable of the type has a reference to an array or an object, or is a span, which stands for its array. Only the type in a signature says so, and not one that an instruction names.</summary>
    public bool IsReference => Kind switch
    {
        CilTypeKind.Array or CilTypeKind.AnyClass => true,
        CilTypeKind.Named => !IsValueType,
        CilTypeKind.Generic => !Element!.IsValueType || CodeTypes.ElementOfSpan(this) is not null || CodeTypes.ElementOfMemory(this) is not null,
        _ => false,
    };

    /// <summary>Whether it is a reference to a place where a value of the type <see cref="Element"/> is, as <c>ref</c>, <c>out</c> and <c>in</c> give.</summary>
    public bool IsPlace { get; init; }

    /// <summary>For an array that is not of the kind <see cref="CilTypeKind.Array"/>, how many dimensions it has. One is another type than <c>T[]</c>: its numbers may begin anywhere, and C# has no word for it.</summary>
    public int Dimensions { get; init; }

    /// <summary>Whether it is an array, with one dimension or with more.</summary>
    public bool IsAnyArray => Kind == CilTypeKind.Array || Dimensions > 0;

    public ImmutableArray<CilType> Arguments { get; init; } = [];

    /// <summary>For a function pointer, what the code behind it takes, and then what it gives. For .NET two of them are one type when these are the same, whatever marks as <c>in</c> say.</summary>
    public ImmutableArray<CilType> Called { get; init; } = [];

    /// <summary>For a function pointer, whether it leads to code outside of .NET. In which way that is called makes no other type.</summary>
    public bool IsUnmanaged { get; init; }

    /// <summary>The type that a signature marks this one with, as for <c>in</c>, and whether a caller has to know the mark.</summary>
    public (CilType Type, bool IsRequired)? Modifier { get; init; }

    public bool Is(PrimitiveTypeCode code) => Kind == CilTypeKind.Primitive && Primitive == code;

    /// <summary>Whether this is the same type, and not only one that is written in the same way.</summary>
    /// <exception cref="NotModeledException">It cannot be told, since the library of a type is not there.</exception>
    public bool SameAs(CilType other) => ReferenceEquals(this, other) || (Text == other.Text && Key == other.Key);

    /// <summary>A text that stands for this type and for no other.</summary>
    /// <exception cref="NotModeledException">It cannot be told, since the library of a type is not there.</exception>
    public string Key
    {
        get
        {
            var text = new StringBuilder();
            WriteKey(text);
            return text.ToString();
        }
    }

    /// <summary>
    /// Writes what this type is made of, each part in brackets and with what it is in front. So a number has its place, too: in <c>(int, @int)</c> and <c>(@int, int)</c> the same names stand in the same order, and one of
    /// them is a type of the program.
    /// </summary>
    private void WriteKey(StringBuilder text)
    {
        (string kind, string own) = Kind switch
        {
            CilTypeKind.Primitive => ("number", Primitive.ToString()),
            CilTypeKind.Named => Assembly is null ? ("name", Text) : ("type", Assembly.IdentityOf(Handle)),
            CilTypeKind.Array => ("array", ""),
            CilTypeKind.Generic => ("generic", ""),
            // What it takes and gives is not in the text, so nobody can tell two of them apart.
            _ when Text == CilTypeReader.FunctionPointer => throw new NotModeledException("a type that is told from others by a function pointer"),
            _ when Dimensions > 0 => ("dimensions", Dimensions.ToString(CultureInfo.InvariantCulture)),
            _ when IsPlace => ("place", ""),
            _ => ("other", Text),
        };
        // A name can have every letter, also a bracket.
        text.Append(CultureInfo.InvariantCulture, $"({kind} {own.Length}:{own}");
        Element?.WriteKey(text);
        foreach (CilType argument in Arguments) argument.WriteKey(text);
        if (Modifier is { } mark)
        {
            text.Append(mark.IsRequired ? " has to know " : " may know ");
            mark.Type.WriteKey(text);
        }
        text.Append(')');
    }
}

/// <summary>What stands for the type parameters of a generic type and of a generic method in it.</summary>
internal sealed record CilContext(IReadOnlyList<CilType> OfType, IReadOnlyList<CilType> OfMethod)
{
    /// <summary>For code outside of anything generic. The type parameters stay as they are.</summary>
    public static readonly CilContext None = new([], []);

    /// <summary>How they are written, for messages.</summary>
    public static string TextOf(IReadOnlyList<CilType> types) => string.Join(", ", types.Select(static t => t.Text));

    /// <summary>A text that stands for these types and for no others.</summary>
    public static string KeyOf(IReadOnlyList<CilType> types) => string.Join(", ", types.Select(static t => t.Key));

    /// <summary>Whether these are the same types.</summary>
    public static bool AreSame(IReadOnlyList<CilType> a, IReadOnlyList<CilType> b) => ReferenceEquals(a, b) || (a.Count == b.Count && a.Zip(b).All(static p => p.First.SameAs(p.Second)));
}

/// <summary>Reads the types in signatures.</summary>
internal sealed class CilTypeReader(CodeAssembly assembly) : ISignatureTypeProvider<CilType, CilContext>
{
    public CilType GetPrimitiveType(PrimitiveTypeCode typeCode)
        => new(CilTypeKind.Primitive, typeCode switch
        {
            PrimitiveTypeCode.Void => "void",
            PrimitiveTypeCode.Boolean => "bool",
            PrimitiveTypeCode.Char => "char",
            PrimitiveTypeCode.SByte => "sbyte",
            PrimitiveTypeCode.Byte => "byte",
            PrimitiveTypeCode.Int16 => "short",
            PrimitiveTypeCode.UInt16 => "ushort",
            PrimitiveTypeCode.Int32 => "int",
            PrimitiveTypeCode.UInt32 => "uint",
            PrimitiveTypeCode.Int64 => "long",
            PrimitiveTypeCode.UInt64 => "ulong",
            PrimitiveTypeCode.IntPtr => "nint",
            PrimitiveTypeCode.UIntPtr => "nuint",
            PrimitiveTypeCode.Single => "float",
            PrimitiveTypeCode.Double => "double",
            PrimitiveTypeCode.String => "string",
            PrimitiveTypeCode.Object => "object",
            _ => typeCode.ToString(),
        })
        { Primitive = typeCode };

    public CilType GetTypeFromDefinition(MetadataReader reader, TypeDefinitionHandle handle, byte rawTypeKind)
        => Named(handle, assembly.NameOf(handle), rawTypeKind);

    public CilType GetTypeFromReference(MetadataReader reader, TypeReferenceHandle handle, byte rawTypeKind)
        => Named(handle, assembly.NameOf(handle), rawTypeKind);

    /// <summary>A name in a file can begin with the mark of an open type parameter, though no compiler writes one. Then nobody could tell the two apart by their texts.</summary>
    private CilType Named(EntityHandle handle, string name, byte rawTypeKind)
    {
        if (name.StartsWith(AnyClass.Mark)) throw new NotModeledException("a type whose name begins with an exclamation mark");
        // .NET takes both for one type. A signature has to use the short form, and every compiler does.
        if (rawTypeKind != 0 && CodeTypes.HasShortForm(assembly, handle, name)) throw new NotModeledException($"a signature with {name} in place of its short form");
        return new(CilTypeKind.Named, name) { Handle = handle, Assembly = assembly, IsValueType = rawTypeKind == (byte)SignatureTypeKind.ValueType };
    }

    /// <summary>
    /// A type that a signature names by the place of another signature in the file, as a mark with type arguments would do. C# has no word for such a mark, and a damaged file can have a circle of them.
    /// </summary>
    public CilType GetTypeFromSpecification(MetadataReader reader, CilContext genericContext, TypeSpecificationHandle handle, byte rawTypeKind)
        => throw new NotModeledException("a type that names the place of another one in the file");

    public CilType GetSZArrayType(CilType elementType) => new(CilTypeKind.Array, Short(Unmarked(elementType)).Text + "[]") { Element = elementType };

    /// <summary>
    /// The type, when others can be made of it. .NET forgets the marks inside a type when it compares two objects, and not when it looks for a method. No C# has such a type.
    /// </summary>
    private static CilType Unmarked(CilType type) => type.Modifier is null ? type : throw new NotModeledException("a type with a marked one in it");

    /// <summary>No program needs a type with a longer name. The name has those of its arguments in it, so a few declarations can ask for one of more letters than there is room for.</summary>
    private const int MostLetters = 100_000;

    /// <summary>The type, when others can be made of it.</summary>
    private static CilType Short(CilType type) => type.Text.Length <= MostLetters ? type : throw TooLong();

    private static NotModeledException TooLong() => new("a type with a name of more than a hundred thousand letters");

    public CilType GetGenericInstantiation(CilType genericType, ImmutableArray<CilType> typeArguments)
    {
        long letters = 0;
        foreach (CilType argument in typeArguments) letters += Unmarked(argument).Text.Length;
        if (letters > MostLetters) throw TooLong();
        return new(CilTypeKind.Generic, CodeTypes.TextOf(genericType.Text, typeArguments)) { Element = genericType, Arguments = typeArguments };
    }

    /// <summary>.NET loads no array with more dimensions, or with none.</summary>
    private const int MostDimensions = 32;

    public CilType GetArrayType(CilType elementType, ArrayShape shape) => shape.Rank switch
    {
        < 1 => throw new NotModeledException("an array without dimensions"),
        > MostDimensions => throw new NotModeledException("an array with more than 32 dimensions"),
        // Written as .NET does, since `int[]` is another type.
        1 => Other(Unmarked(elementType).Text + "[*]", elementType) with { Dimensions = 1 },
        var many => Other($"{Unmarked(elementType).Text}[{new string(',', many - 1)}]", elementType) with { Dimensions = many },
    };

    public CilType GetByReferenceType(CilType elementType) => Other(elementType.Text + "&", elementType) with { IsPlace = true };

    public CilType GetPointerType(CilType elementType) => Other(elementType.Text + "*", elementType);

    public CilType GetPinnedType(CilType elementType) => Other("pinned " + elementType.Text, elementType);

    /// <summary>The text of every type of a function pointer. What it takes and gives is in <see cref="CilType.Called"/>.</summary>
    public const string FunctionPointer = "function pointer";

    public CilType GetFunctionPointerType(MethodSignature<CilType> signature)
        => Other(FunctionPointer, null) with { Called = [.. signature.ParameterTypes.Append(signature.ReturnType).Select(WithoutMark)], IsUnmanaged = signature.Header.CallingConvention != SignatureCallingConvention.Default };

    private CilType WithoutMark(CilType type)
    {
        while (type.Modifier is not null) type = type.IsPlace ? GetByReferenceType(type.Element!) : type.Element ?? GetPrimitiveType(type.Primitive);
        return type;
    }

    public CilType GetGenericMethodParameter(CilContext genericContext, int index)
        => index < genericContext.OfMethod.Count ? genericContext.OfMethod[index] : Other($"!!{index}", null);

    public CilType GetGenericTypeParameter(CilContext genericContext, int index)
        => index < genericContext.OfType.Count ? genericContext.OfType[index] : Other($"!{index}", null);

    // A modifier such as `in` or `volatile` changes what a caller may do. It is not dropped in silence.
    public CilType GetModifiedType(CilType modifier, CilType unmodifiedType, bool isRequired)
    {
        CilType modified = Other($"{unmodifiedType.Text} modified by {modifier.Text}", unmodifiedType) with { Modifier = (modifier, isRequired) };
        // The mark of `init`, which says who may call.
        if (unmodifiedType.Is(PrimitiveTypeCode.Void)) return unmodifiedType with { Text = modified.Text, Modifier = modified.Modifier };
        // The mark of `in`, which forbids to write there. That can only be less than what a model allows for.
        return unmodifiedType.IsPlace && modifier.Text == "System.Runtime.InteropServices.InAttribute" && assembly.IsOfCoreLib(modifier.Handle) ? modified with { Element = unmodifiedType.Element, IsPlace = true } : modified;
    }

    private static CilType Other(string text, CilType? element) => new(CilTypeKind.Other, text) { Element = element is null ? null : Short(element) };
}
