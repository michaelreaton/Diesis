// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Proving;

/// <summary>What the smallest parts of a value are.</summary>
internal enum LeafKind
{
    /// <summary>A whole number, a <c>bool</c> or a character.</summary>
    Number,

    /// <summary>A <c>float</c> or a <c>double</c>. In memory it is a number like any other.</summary>
    Real,

    /// <summary>The number of an object, or 0 for null.</summary>
    Object,

    /// <summary>One of the three numbers of a reference to a place. They stand one after the other.</summary>
    Place,

    /// <summary>
    /// All that is in a struct of a library whose file is not there, as one number: the same one for the same value, and 0 for <c>default</c>. Of an enum it is its number as it is on the stack, with 64 bits and the sign that it has there.
    /// </summary>
    Unknown,
}

/// <summary>A smallest part of a value.</summary>
/// <param name="Kind">What it is.</param>
/// <param name="Width">How many bits it has.</param>
/// <param name="Cell">In which cell it stands, counted from the first one of the value.</param>
/// <param name="Offset">How many bytes behind the beginning of that cell.</param>
/// <param name="Name">The fields that lead to it, for a reader. Null for a value that is only one part.</param>
internal readonly record struct MemoryLeaf(LeafKind Kind, int Width, int Cell, int Offset, string? Name)
{
    public ModelType Type => Kind == LeafKind.Real ? Width == 32 ? ModelType.Single : ModelType.Double : ModelType.Bits(Width);

    public int Bytes => Width / 8;
}

/// <summary>A field, and where it stands in a value or an object.</summary>
/// <param name="Name">Its name.</param>
/// <param name="First">The number of its first leaf.</param>
/// <param name="Cell">Its first cell.</param>
/// <param name="Offset">How many bytes it stands behind the beginning of that cell.</param>
/// <param name="Layout">What it has in it.</param>
internal sealed record MemoryField(string Name, int First, int Cell, int Offset, MemoryLayout Layout)
{
    /// <summary>Whether another field with objects of other types stands in the same cells. What was written as one of them and is read as the other is no object of its type.</summary>
    public bool IsShared { get; init; }
}

/// <summary>How the values of a type stand in memory, as a model with one memory has it.</summary>
/// <remarks>
/// A type without references has bytes, and .NET says where each field stands in them. For the others, and for those of which .NET chooses the order, nobody can say that. There each field has cells of its own.
/// </remarks>
internal sealed class MemoryLayout
{
    public required CilType Type { get; init; }

    /// <summary>Its smallest parts. Of a struct with very many of them there is no value in a model, only a place.</summary>
    public required ImmutableArray<MemoryLeaf> Leaves
    {
        get => HasLeaves ? field : throw new NotModeledException("a value with more than 256 parts");
        init;
    }

    /// <summary>Whether the parts are few enough to be values.</summary>
    public bool HasLeaves { get; init; } = true;

    /// <summary>How often a struct has its only field, as with <c>[InlineArray(8)]</c>. Null for any other type.</summary>
    public int? Times { get; init; }

    /// <summary>The cells: how many bytes, -1 for an object, -2 for a reference to a place.</summary>
    public required ImmutableArray<int> Cells { get; init; }

    /// <summary>What the place of such a value is a multiple of. Only for a type that <see cref="IsBytes"/>.</summary>
    public int Multiple { get; init; } = 1;

    /// <summary>The fields of a struct, or of an object.</summary>
    public Dictionary<(CodeAssembly Assembly, FieldDefinitionHandle Field), MemoryField> Fields { get; init; } = [];

    /// <summary>The type of the value or of the field that has one of its leaves. Null when two fields share it.</summary>
    public CilType? TypeOf(int leaf)
    {
        if (!IsStruct) return Type;
        MemoryField[] all = [.. Fields.Values.Where(f => f.First <= leaf && leaf < f.First + f.Layout.Leaves.Length)];
        return all is [var only] ? only.Layout.TypeOf(leaf - only.First) : null;
    }

    /// <summary>The bytes that belong to no field. Only for a type that <see cref="IsBytes"/>.</summary>
    /// <exception cref="NotModeledException">There are very many.</exception>
    public ImmutableArray<(int Offset, int Size)> Gaps
    {
        get => field.IsDefault ? throw new NotModeledException("a value with more than 256 parts and as many gaps") : field;
        init;
    } = [];

    /// <summary>The same for all cells of a value.</summary>
    public IEnumerable<(int Cell, int Offset, int Size)> AllGaps
        => IsBytes ? Gaps.Select(static g => (0, g.Offset, g.Size))
            : Times is { } times ? Enumerable.Range(0, times).SelectMany(i => First!.AllGaps.Select(g => (i * First.Cells.Length + g.Cell, g.Offset, g.Size)))
            : IsRaw ? [] : Fields.Values.Where(static f => f.Layout.IsStruct).SelectMany(static f => f.Layout.AllGaps.Select(g => (f.Cell + g.Cell, g.Offset, g.Size))).Distinct();

    public const int ObjectCell = -1, PlaceCell = -2;

    /// <summary>Whether a value is nothing but bytes, in one cell.</summary>
    public bool IsBytes => Cells is [>= 0] && !IsApart;

    /// <summary>Whether it is another one on another processor: a <c>Vector&lt;T&gt;</c>, or something with one in it.</summary>
    public bool IsOfProcessor { get => field || Fields.Values.Any(static f => f.Layout.IsOfProcessor); init; }

    /// <summary>How many bytes a <c>Vector&lt;T&gt;</c> is taken to have. A model with one says so in its conditions.</summary>
    public const int BytesOfVector = 32;

    /// <summary>How many bytes it has. Only for a type that <see cref="IsBytes"/>.</summary>
    public int Size => IsBytes ? Cells[0] : throw new NotModeledException($"the number of bytes of {Type.Text}");

    /// <summary>For a struct with pointers and without objects, how many bytes it has in .NET, and what its place is a multiple of. Null when that is not known.</summary>
    public (int Size, int Multiple)? InNet { get; init; }

    /// <summary>Whether a value is an object or null. A struct that has nothing but an object in it is none.</summary>
    public bool IsObject => !IsStruct && Cells is [ObjectCell];

    /// <summary>Whether a value is a reference to a place.</summary>
    public bool IsPlace => !IsStruct && Cells is [PlaceCell];

    public bool HasPlaces => Cells.Contains(PlaceCell);

    /// <summary>Whether it is a pointer. The collector does not follow one, so a struct with pointers and without objects is nothing but bytes for .NET.</summary>
    public bool IsPointer => IsPlace && Type.Text.EndsWith('*');

    /// <summary>Whether the collector follows something in such a value: an object, or a reference to a place. That is what <c>RuntimeHelpers.IsReferenceOrContainsReferences</c> says.</summary>
    /// <exception cref="NotModeledException">It has a struct in it of a library whose file is not there.</exception>
    public bool HasReferences
        => IsUnknown ? throw new NotModeledException($"what stands in {Type.Text}, which is in a library whose file is not there")
            : !IsStruct ? IsObject || (IsPlace && !IsPointer) : Times is not null ? First!.HasReferences : Fields.Values.Any(static f => f.Layout.HasReferences);

    /// <summary>The types that its fields say for the references to places in it, one after the other.</summary>
    public IEnumerable<CilType> PlaceTypes
        => IsPlace ? [Type] : !HasPlaces ? [] : Times is { } times ? Enumerable.Repeat(Fields.Values.Single().Layout.PlaceTypes, times).SelectMany(static t => t) : Fields.Values.OrderBy(static f => f.First).SelectMany(static f => f.Layout.PlaceTypes);

    /// <summary>The types that its fields say for the objects in it, one after the other.</summary>
    public IEnumerable<CilType> ObjectTypes
        => IsObject ? [Type] : !Cells.Contains(ObjectCell) ? [] : Times is { } times ? Enumerable.Repeat(Fields.Values.Single().Layout.ObjectTypes, times).SelectMany(static t => t) : Fields.Values.OrderBy(static f => f.First).SelectMany(static f => f.Layout.ObjectTypes);

    /// <summary>Whether it is a struct, so that its parts stay apart on the evaluation stack.</summary>
    public bool IsStruct { get; init; }

    /// <summary>Whether its leaves are not its fields but the bytes that these lie over.</summary>
    public bool IsRaw { get; init; }

    /// <summary>Whether each of its fields has cells of its own, so that nobody says how many bytes it has.</summary>
    public bool IsApart { get; init; }

    /// <summary>Whether it is a struct with references or pointers that leaves the order of its fields to .NET, or has such a one in a field.</summary>
    public bool IsFree { get; init; }

    /// <summary>Whether a struct with references says itself where its fields stand.</summary>
    public bool HasOffsets { get; init; }

    /// <summary>Whether it is a struct of a library whose file is not there, so that nobody knows its fields, or the object of a class that is one of such a library or is derived from one.</summary>
    public bool IsUnknown { get; init; }

    /// <summary>
    /// The number of the first cell of an object. It is 0 for all classes of which the code knows the base classes. The fields of a class whose file is not there, and of those that are derived from it, have numbers that no other class has: nobody
    /// knows what is above that class, and the same object can be taken for one of a class that the code does know.
    /// </summary>
    public ulong Begin { get; init; }

    /// <summary>How the code wants the fields of a struct to stand of which each one has cells of its own: in their order or not, how closely, and in how many bytes.</summary>
    public (TypeAttributes Kind, int Packing, int Size) Wanted { get; init; }

    /// <summary>
    /// What surely stands at the beginning of such a struct: its first field, when that is an object or the only one. .NET orders the fields itself, and begins with the objects as they come. Null when the first field is something else.
    /// </summary>
    public MemoryLayout? First { get; init; }

    /// <summary>Whether nobody has to know in which order .NET puts its fields: there is one thing, or the same one several times.</summary>
    private bool IsInOrder => !IsApart || (First is { IsInOrder: true } && Fields.Count == 1);

    /// <summary>Whether the first cell is what stands first in memory. In a struct with references that is often another field than the first one in the code.</summary>
    public bool IsBeginKnown => IsInOrder || InNet is not null || First is { IsBeginKnown: true };

    /// <summary>Whether a reference to a value of this type can be taken as one to a value of another type, so that the cells of the other are the first ones of this one in .NET, too.</summary>
    public bool CanBeTakenAs(MemoryLayout other)
    {
        for (MemoryLayout? at = this; at is not null; at = at.First)
            if (MemoryLayouts.StandAlike(at, other)) return true;
        return IsBeginKnown && other.IsInOrder && other.Cells.Length <= (IsInOrder ? Cells.Length : 1);
    }

    /// <summary>Whether a number of this type has a sign.</summary>
    public bool IsSigned { get; init; }

    /// <summary>The cells as <see cref="ModelValues.Cells"/> wants them.</summary>
    public static string TextOf(IEnumerable<int> cells)
        => string.Join(' ', cells.Select(static c => c switch { ObjectCell => "o", PlaceCell => "p", _ => c.ToString(CultureInfo.InvariantCulture) }));

    /// <summary>Whether the leaves of another type are the first ones of this one, so that a value of this type can be read as one of the other.</summary>
    public bool BeginsWith(MemoryLayout other, int first)
        => other.Leaves.Length <= Leaves.Length - first && Enumerable.Range(0, other.Leaves.Length).All(i =>
            Leaves[first + i] is var own && other.Leaves[i] is var wanted && own.Kind == wanted.Kind && own.Width == wanted.Width
            && own.Cell - Leaves[first].Cell == wanted.Cell - other.Leaves[0].Cell && own.Offset - Leaves[first].Offset == wanted.Offset - other.Leaves[0].Offset);
}

/// <summary>Finds the layouts of types.</summary>
internal sealed class MemoryLayouts(CodeLibrary library)
{
    private readonly Dictionary<(CodeAssembly?, EntityHandle, string), MemoryLayout?> _known = [];
    private readonly Dictionary<(CodeAssembly, TypeDefinitionHandle, string, bool), MemoryLayout> _objects = [];

    private readonly Dictionary<PrimitiveTypeCode, MemoryLayout> _native = [];

    /// <summary>Whether a value of a type has so many parts that it is never on the stack of a model. A variable of this type is a place in the memory.</summary>
    public bool IsOnlyPlace(CilType type)
    {
        try
        {
            return !Of(type).HasLeaves;
        }
        catch (NotModeledException)
        {
            // The method may not need the variable.
            return false;
        }
    }

    /// <summary>The layout of a value of a type.</summary>
    /// <exception cref="NotModeledException">Nobody can say how it looks.</exception>
    public MemoryLayout Of(CilType type)
    {
        type = Unmarked(type);
        if (type.Kind == CilTypeKind.Primitive) return type.Primitive is PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr ? OfNative(type) : OfPrimitive(type);
        if (type.Kind is CilTypeKind.Array or CilTypeKind.AnyClass || (type.Kind == CilTypeKind.Other && type.Text.EndsWith(']'))) return ObjectOf(type);
        if (type.IsPlace || type.Text.EndsWith('*')) return PlaceOf(type);
        // The address of a method is a number, and nobody knows which one.
        if (type.Text == CilTypeReader.FunctionPointer) return OfNative(library.Load("System.Private.CoreLib").Types.GetPrimitiveType(PrimitiveTypeCode.IntPtr));
        if (type.Kind == CilTypeKind.Other) throw new NotModeledException(type.Text.StartsWith('!') ? "a type parameter" : $"the type {type.Text}");
        CilType declared = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
        CilType under = CodeTypes.Underlying(type);
        if (under != type) return OfPrimitive(under);
        if (!CodeTypes.IsStruct(assembly, handle)) return ObjectOf(type);
        var key = (assembly, (EntityHandle)handle, library.KeyOf(type.Arguments));
        if (_known.TryGetValue(key, out MemoryLayout? known)) return known ?? throw new NotModeledException("a struct that has itself in a field");
        _known.Add(key, null);
        try
        {
            MemoryLayout made = OfStruct(type, assembly, handle);
            _known[key] = made;
            return made;
        }
        finally
        {
            if (_known[key] is null) _known.Remove(key);
        }
    }

    /// <summary>A type without the marks that a signature has for a variable, a <c>volatile</c> field or a pinned local.</summary>
    public static CilType Unmarked(CilType type)
    {
        while (type.Kind == CilTypeKind.Other && !type.IsPlace && type.Element is { } element && (type.Modifier is not null || type.Text.StartsWith("pinned ", StringComparison.Ordinal))) type = element;
        return type;
    }

    private static MemoryLayout OfPrimitive(CilType type)
    {
        return type.Primitive switch
        {
            PrimitiveTypeCode.Void => new MemoryLayout { Type = type, Leaves = [], Cells = [] },
            PrimitiveTypeCode.Boolean or PrimitiveTypeCode.Byte => Number(8),
            PrimitiveTypeCode.SByte => Number(8, true),
            PrimitiveTypeCode.Char or PrimitiveTypeCode.UInt16 => Number(16),
            PrimitiveTypeCode.Int16 => Number(16, true),
            PrimitiveTypeCode.UInt32 => Number(32),
            PrimitiveTypeCode.Int32 => Number(32, true),
            PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.UIntPtr => Number(64),
            PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr => Number(64, true),
            PrimitiveTypeCode.Single => Number(32, false, LeafKind.Real),
            PrimitiveTypeCode.Double => Number(64, false, LeafKind.Real),
            PrimitiveTypeCode.String or PrimitiveTypeCode.Object => ObjectOf(type),
            _ => throw new NotModeledException($"the type {type.Text}"),
        };

        MemoryLayout Number(int width, bool isSigned = false, LeafKind kind = LeafKind.Number)
            => new() { Type = type, Leaves = [new MemoryLeaf(kind, width, 0, 0, null)], Cells = [width / 8], Multiple = width / 8, IsSigned = isSigned };
    }

    /// <summary>The constructors of <c>nint</c> and <c>nuint</c> write to a field that is the number itself.</summary>
    private MemoryLayout OfNative(CilType type)
    {
        if (_native.TryGetValue(type.Primitive, out MemoryLayout? known)) return known;
        MemoryLayout number = _native[type.Primitive] = OfPrimitive(type);
        CodeAssembly core = library.Load("System.Private.CoreLib");
        if (!core.TryFindType(type.Primitive == PrimitiveTypeCode.IntPtr ? "System.IntPtr" : "System.UIntPtr", out TypeDefinitionHandle handle)) return number;
        foreach (FieldDefinitionHandle field in core.Metadata.GetTypeDefinition(handle).GetFields())
            if ((core.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.Static) == 0) number.Fields.Add((core, field), new MemoryField(core.Metadata.GetString(core.Metadata.GetFieldDefinition(field).Name), 0, 0, 0, OfPrimitive(type)));
        return number;
    }

    private static MemoryLayout ObjectOf(CilType type) => new() { Type = type, Leaves = [new MemoryLeaf(LeafKind.Object, 64, 0, 0, null)], Cells = [MemoryLayout.ObjectCell] };

    private static MemoryLayout PlaceOf(CilType type) => new()
    {
        Type = type,
        Leaves = [new MemoryLeaf(LeafKind.Place, 64, 0, 0, "object"), new MemoryLeaf(LeafKind.Place, 64, 0, 0, "cell"), new MemoryLeaf(LeafKind.Place, 64, 0, 0, "offset")],
        Cells = [MemoryLayout.PlaceCell],
    };

    // ---- structs --------------------------------------------------------------------------

    /// <summary>What .NET takes when a struct does not say how closely its fields may stand. Nothing wants more: a <c>Vector512&lt;T&gt;</c> stands at a multiple of its 64 bytes.</summary>
    private const int UsualPacking = 64;

    private MemoryLayout OfStruct(CilType type, CodeAssembly assembly, TypeDefinitionHandle handle)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        string name = assembly.NameOf(handle);
        if (definition.GetGenericParameters().Count != type.Arguments.Length) throw new NotModeledException("a generic type without its type arguments");
        // What is in it nobody knows. One number stands for all of that, and for the number that an enum is.
        if (assembly.IsMissing) return new MemoryLayout { Type = type, Leaves = [new MemoryLeaf(LeafKind.Unknown, 64, 0, 0, null)], Cells = [8], IsStruct = true, IsApart = true, IsUnknown = true };
        bool isOfNet = assembly.Name == "System.Private.CoreLib";
        if (isOfNet && name == "System.Numerics.Vector`1")
        {
            // Its two fields are only the smallest one. In memory it begins at a multiple of 8, however long it is. So has one of a type that is no number, and each calculation with that one throws.
            return new MemoryLayout { Type = type, Leaves = [.. Words(MemoryLayout.BytesOfVector)], Cells = [MemoryLayout.BytesOfVector], Multiple = 8, IsStruct = true, IsRaw = true, IsOfProcessor = true };
        }
        (string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] fields = FieldsOf(assembly, definition, type.Arguments, isStatic: false);
        TypeLayout own = definition.GetLayout();
        TypeAttributes kind = definition.Attributes & TypeAttributes.LayoutMask;
        int? times = TimesOf(assembly, definition);
        if (times is { } count)
        {
            if (fields is not [var only] || count <= 0 || own.Size != 0) throw new NotModeledException("a type that .NET may not load");
            return Repeated(type, assembly, only.Name, only.Handle, only.Layout, count);
        }
        bool hasOffsets = kind == TypeAttributes.ExplicitLayout;
        if (hasOffsets && !fields.All(static f => f.Layout.IsBytes)) return WithOffsets(type, assembly, fields);
        // Where there is a reference, each field has cells of its own. Else everybody can know where .NET puts the fields, also when it chooses the order itself, as in a `ValueTuple<int, byte>`.
        bool isFree = kind == TypeAttributes.AutoLayout;
        (int[] Places, int Size, int Multiple)? inNet = isFree && own is { Size: 0, PackingSize: 0 } && fields.All(static f => f.Layout.IsBytes) ? StructSizes.InOrderOfNet(fields.Select(static f => f.Layout)) : null;
        if (!hasOffsets && ((isFree && inNet is null) || !fields.All(static f => f.Layout.IsBytes)))
        {
            isFree |= fields.Any(static f => f.Layout.IsFree);
            return Apart(type, assembly, fields, (kind, own.PackingSize, own.Size), kind == TypeAttributes.SequentialLayout && !isFree ? SizeInNet(fields, own) : null);
        }

        int packing = own.PackingSize == 0 ? UsualPacking : own.PackingSize, size = 0, multiple = 1;
        var leaves = new List<MemoryLeaf>();
        var found = new Dictionary<(CodeAssembly, FieldDefinitionHandle), MemoryField>();
        var covered = new List<(int From, int To)>();
        bool hasLeaves = true;
        for (int i = 0; i < fields.Length; i++)
        {
            (string field, FieldDefinitionHandle at, int offset, MemoryLayout layout) = fields[i];
            int each = Math.Min(packing, layout.Multiple), begins = hasOffsets ? offset : inNet is { } places ? places.Places[i] : Up(size, each);
            multiple = Math.Max(multiple, each);
            found.Add((assembly, at), new MemoryField(field, leaves.Count, 0, begins, layout));
            hasLeaves &= layout.HasLeaves && leaves.Count + layout.Leaves.Length <= MostLeaves;
            foreach (MemoryLeaf leaf in hasLeaves ? layout.Leaves : []) leaves.Add(leaf with { Offset = begins + leaf.Offset, Name = NameOf(field, leaf.Name) });
            covered.Add((begins, begins + layout.Size));
            size = Math.Max(size, begins + layout.Size);
        }
        if (inNet is { } chosen) (_, size, multiple) = chosen;
        if (isOfNet && (name is "System.Int128" or "System.UInt128" || name.StartsWith("System.Runtime.Intrinsics.Vector", StringComparison.Ordinal))) multiple = Math.Max(size, 1);
        bool isLonger = own.Size > Math.Max(Up(size, multiple), 1);
        size = (int)StructSizes.WithSize(size, multiple, own.Size);
        // Fields over each other, and room without a field as in a buffer, are taken as what they are: bytes.
        (int From, int To)[] order = [.. covered.Order()];
        bool isRaw = isLonger || order.Zip(order.Skip(1)).Any(static p => p.First.To > p.Second.From);
        if (isRaw)
        {
            hasLeaves = size <= 8 * MostLeaves;
            leaves = hasLeaves ? [.. Words(size)] : [];
        }
        return new MemoryLayout { Type = type, Leaves = [.. leaves], HasLeaves = hasLeaves, Cells = [size], Multiple = multiple, IsStruct = true, Fields = found, IsRaw = isRaw, Gaps = isRaw ? [] : hasLeaves ? GapsIn(leaves, size) : GapsIn(found.Values, size) };
    }

    private const int MostLeaves = 256;

    /// <summary>So many cells a struct with references may have. A model writes them all down.</summary>
    private const int MostCells = 4096;

    private static string NameOf(string field, string? below) => below is null ? field : $"{field}.{below}";

    /// <summary>A struct of which each field has cells of its own.</summary>
    private static MemoryLayout Apart(CilType type, CodeAssembly assembly, (string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] fields, (TypeAttributes, int, int) wanted, (int, int)? inNet)
    {
        var leaves = new List<MemoryLeaf>();
        var cells = new List<int>();
        var found = new Dictionary<(CodeAssembly, FieldDefinitionHandle), MemoryField>();
        bool hasLeaves = true;
        foreach ((string field, FieldDefinitionHandle at, _, MemoryLayout layout) in fields)
        {
            found.Add((assembly, at), new MemoryField(field, leaves.Count, cells.Count, 0, layout));
            hasLeaves &= layout.HasLeaves && leaves.Count + layout.Leaves.Length <= MostLeaves;
            foreach (MemoryLeaf leaf in hasLeaves ? layout.Leaves : []) leaves.Add(leaf with { Cell = cells.Count + leaf.Cell, Name = NameOf(field, leaf.Name) });
            cells.AddRange(layout.Cells);
        }
        if (cells.Count > MostCells) throw new NotModeledException("a struct with more than 4096 fields");
        return new MemoryLayout { Type = type, Leaves = hasLeaves ? [.. leaves] : [], HasLeaves = hasLeaves, Cells = [.. cells], IsStruct = true, Fields = found, IsApart = true, Wanted = wanted, First = fields is [var first, .. var others] && (others.Length == 0 || first.Layout.IsObject) ? first.Layout : null, InNet = inNet };
    }

    private static (int Size, int Multiple)? SizeInNet(MemoryLayout layout) => layout.IsBytes ? (layout.Size, layout.Multiple) : layout.IsPlace && layout.Type.Text.EndsWith('*') ? (8, 8) : layout.InNet;

    /// <summary>How many bytes a struct has of which .NET leaves the fields in their order: one without objects. A pointer has 8.</summary>
    private static (int Size, int Multiple)? SizeInNet((string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] fields, TypeLayout own)
    {
        int packing = own.PackingSize == 0 ? UsualPacking : own.PackingSize, multiple = 1;
        long size = 0;
        foreach ((_, _, _, MemoryLayout layout) in fields)
        {
            if (SizeInNet(layout) is not var (bytes, needs)) return null;
            needs = Math.Min(needs, packing);
            multiple = Math.Max(multiple, needs);
            size = ((size + needs - 1) / needs * needs) + bytes;
        }
        size = StructSizes.WithSize(size, multiple, own.Size);
        return size <= int.MaxValue ? ((int)size, multiple) : null;
    }

    /// <summary>
    /// A struct that says where each of its fields stands, and has references in it. Fields over each other have one cell together, which is so many bytes. .NET loads no struct with a reference over a number. When they are of one generic
    /// struct with other type arguments, and its parts are the same with each of them, they have all of these parts together.
    /// </summary>
    private static MemoryLayout WithOffsets(CilType type, CodeAssembly assembly, (string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] fields, bool isClass = false)
    {
        const int Reference = 8;
        var leaves = new List<MemoryLeaf>();
        var cells = new List<int>();
        var found = new Dictionary<(CodeAssembly, FieldDefinitionHandle), MemoryField>();
        (string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] order = [.. fields.OrderBy(static f => f.Offset)];
        bool hasLeaves = true, isRaw = false;
        for (int i = 0, next; i < order.Length; i = next)
        {
            for (next = i + 1; next < order.Length && order[next].Offset == order[i].Offset && AreOneShape(order[i].Layout, order[next].Layout); next++) { }
            if (next > i + 1 && next == order.Length)
            {
                MemoryLayout one = order[i].Layout;
                for (int k = i; k < next; k++) found.Add((assembly, order[k].Handle), new MemoryField(order[k].Name, leaves.Count, cells.Count, 0, order[k].Layout) { IsShared = true });
                hasLeaves &= one.HasLeaves && leaves.Count + one.Leaves.Length <= MostLeaves;
                foreach (MemoryLeaf leaf in hasLeaves ? one.Leaves : []) leaves.Add(leaf with { Cell = cells.Count + leaf.Cell, Name = NameOf(order[i].Name, leaf.Name) });
                cells.AddRange(one.Cells);
                break;
            }
            int begins = order[i].Offset, end = EndOf(i);
            for (next = i + 1; next < order.Length && order[next].Offset < end; next++) end = Math.Max(end, EndOf(next));
            bool isShared = next > i + 1;
            if (isShared && !order[i..next].All(static f => f.Layout.IsBytes))
            {
                // In an object they have one cell, and whoever reads it asks what is there.
                if (!isClass || !order[i..next].All(f => f.Layout.IsObject && f.Offset == begins)) throw new NotModeledException($"a {(isClass ? "class" : "struct")} with references over each other");
                for (int k = i; k < next; k++) found.Add((assembly, order[k].Handle), new MemoryField(order[k].Name, -1, cells.Count, 0, order[k].Layout) { IsShared = true });
                cells.Add(MemoryLayout.ObjectCell);
                continue;
            }
            for (int k = i; k < next; k++) found.Add((assembly, order[k].Handle), new MemoryField(order[k].Name, leaves.Count, cells.Count, order[k].Offset - begins, order[k].Layout));
            IReadOnlyList<MemoryLeaf> own = isShared ? end - begins <= Reference * MostLeaves ? [.. Words(end - begins)] : [] : order[i].Layout.Leaves;
            hasLeaves &= (isShared ? own.Count > 0 : order[i].Layout.HasLeaves) && leaves.Count + own.Count <= MostLeaves;
            foreach (MemoryLeaf leaf in hasLeaves ? own : []) leaves.Add(leaf with { Cell = cells.Count + leaf.Cell, Name = NameOf(order[i].Name, leaf.Name) });
            if (isShared) cells.Add(end - begins);
            else cells.AddRange(order[i].Layout.Cells);
            isRaw |= isShared;
        }
        return new MemoryLayout { Type = type, Leaves = hasLeaves ? [.. leaves] : [], HasLeaves = hasLeaves, Cells = [.. cells], IsStruct = true, Fields = found, IsApart = true, IsRaw = isRaw, HasOffsets = true };

        // Behind the last field it does not matter how long it is.
        int EndOf(int at)
        {
            (_, _, int offset, MemoryLayout layout) = order[at];
            if (layout.IsBytes) return offset + layout.Size;
            return layout.IsObject ? offset + Reference : at == order.Length - 1 ? int.MaxValue : offset + (StructSizes.Of(layout) ?? throw new NotModeledException("a type with a layout of its own that has a reference"));
        }
    }

    /// <summary>Whether two types are one generic struct, and each part of it is the same with the type arguments of both. Then their order is the same, too.</summary>
    public static bool AreOneShape(MemoryLayout a, MemoryLayout b)
        => a is { IsApart: true, IsRaw: false, HasLeaves: true, Type.Kind: CilTypeKind.Generic } && b is { IsApart: true, IsRaw: false, HasLeaves: true, Type.Kind: CilTypeKind.Generic }
            && a.Type.Element!.Assembly == b.Type.Element!.Assembly && a.Type.Element.Handle == b.Type.Element.Handle && a.Leaves.Length == b.Leaves.Length && a.BeginsWith(b, 0) && StandAlike(a, b);

    /// <summary>
    /// Whether .NET puts the parts of two types at the same places. It orders the fields of a struct with references by what they are: first the objects, then the numbers by their size, then the structs. So two structs have to be alike
    /// field by field, and an object is not like a struct with one object in it.
    /// </summary>
    public static bool StandAlike(MemoryLayout a, MemoryLayout b)
        => ReferenceEquals(a, b) || (a.IsStruct == b.IsStruct && a.Type.IsPlace == b.Type.IsPlace && !a.HasOffsets && !b.HasOffsets && a.Times == b.Times && !a.IsUnknown && !b.IsUnknown && a.Multiple == b.Multiple && a.InNet == b.InNet && a.IsFree == b.IsFree && a.IsApart == b.IsApart && a.Wanted == b.Wanted
            && a.Cells.AsSpan().SequenceEqual(b.Cells.AsSpan()) && (!a.IsApart || (a.Fields.Count == b.Fields.Count && InTheirOrder(a).Zip(InTheirOrder(b)).All(static p => StandAlike(p.First.Layout, p.Second.Layout)))));

    private static IEnumerable<MemoryField> InTheirOrder(MemoryLayout type) => type.Fields.Values.OrderBy(static f => f.Cell);

    /// <summary>A struct that has its only field many times.</summary>
    private static MemoryLayout Repeated(CilType type, CodeAssembly assembly, string name, FieldDefinitionHandle field, MemoryLayout one, int times)
    {
        bool hasLeaves = one.HasLeaves && (long)one.Leaves.Length * times <= MostLeaves;
        if (one.IsBytes ? (long)one.Size * times > int.MaxValue : (long)one.Cells.Length * times > MostCells) throw new NotModeledException("a struct with more than 4096 fields");
        var leaves = new List<MemoryLeaf>();
        for (int i = 0; i < times && hasLeaves; i++)
            foreach (MemoryLeaf leaf in one.Leaves)
                leaves.Add(leaf with
                {
                    Name = NameOf(i.ToString(CultureInfo.InvariantCulture), leaf.Name),
                    Cell = one.IsBytes ? 0 : i * one.Cells.Length + leaf.Cell,
                    Offset = one.IsBytes ? i * one.Size + leaf.Offset : leaf.Offset,
                });
        return new MemoryLayout
        {
            Type = type,
            Leaves = [.. leaves],
            HasLeaves = hasLeaves,
            Cells = one.IsBytes ? [one.Size * times] : [.. Enumerable.Repeat(one.Cells, times).SelectMany(static c => c)],
            Multiple = one.Multiple,
            IsStruct = true,
            IsFree = one.IsFree,
            InNet = SizeInNet(one) is var (each, multiple) && (long)each * times <= int.MaxValue ? (each * times, multiple) : null,
            IsApart = !one.IsBytes,
            First = one,
            Times = times,
            Fields = { [(assembly, field)] = new MemoryField(name, 0, 0, 0, one) },
            Gaps = !one.IsBytes ? [] : hasLeaves ? GapsIn(leaves, one.Size * times) : one.Gaps.Length * (long)times > MostLeaves ? default : [.. Enumerable.Range(0, times).SelectMany(i => one.Gaps.Select(g => (i * one.Size + g.Offset, g.Size)))],
        };
    }

    /// <summary>So many bytes as numbers, the longest first.</summary>
    private static IEnumerable<MemoryLeaf> Words(int size)
    {
        for (int at = 0; at < size;)
        {
            int bytes = size - at >= 8 ? 8 : size - at >= 4 ? 4 : size - at >= 2 ? 2 : 1;
            yield return new MemoryLeaf(LeafKind.Number, 8 * bytes, 0, at, "at" + at.ToString(CultureInfo.InvariantCulture));
            at += bytes;
        }
    }

    private static ImmutableArray<(int Offset, int Size)> GapsIn(IEnumerable<MemoryLeaf> leaves, int size)
    {
        var gaps = ImmutableArray.CreateBuilder<(int, int)>();
        int at = 0;
        foreach (MemoryLeaf leaf in leaves.OrderBy(static l => l.Offset))
        {
            if (leaf.Offset > at) gaps.Add((at, leaf.Offset - at));
            at = Math.Max(at, leaf.Offset + leaf.Bytes);
        }
        if (size > at) gaps.Add((at, size - at));
        return gaps.ToImmutable();
    }

    /// <summary>The same for a struct with very many parts.</summary>
    private static ImmutableArray<(int Offset, int Size)> GapsIn(IEnumerable<MemoryField> fields, int size)
    {
        var gaps = new List<(int, int)>();
        int at = 0;
        foreach (MemoryField field in fields.OrderBy(static f => f.Offset))
        {
            if (field.Offset > at) gaps.Add((at, field.Offset - at));
            gaps.AddRange(field.Layout.Gaps.Select(g => (field.Offset + g.Offset, g.Size)));
            at = field.Offset + field.Layout.Size;
        }
        if (size > at) gaps.Add((at, size - at));
        return gaps.Count > MostLeaves ? default : [.. gaps];
    }

    private static int Up(int bytes, int multiple) => (bytes + multiple - 1) / multiple * multiple;

    /// <summary>How often a struct has its only field: <c>[InlineArray(8)]</c>.</summary>
    private static int? TimesOf(CodeAssembly assembly, TypeDefinition type)
    {
        foreach (CustomAttributeHandle attribute in type.GetCustomAttributes())
        {
            if (assembly.AttributeName(attribute) != "System.Runtime.CompilerServices.InlineArrayAttribute") continue;
            BlobReader reader = assembly.Metadata.GetBlobReader(assembly.Metadata.GetCustomAttribute(attribute).Value);
            return reader.Length >= 6 && reader.ReadUInt16() == 1 ? reader.ReadInt32() : 0;
        }
        return null;
    }

    private (string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] FieldsOf(CodeAssembly assembly, TypeDefinition definition, IReadOnlyList<CilType> arguments, bool isStatic)
    {
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new NotModeledException("types that are nested too deep");
        var context = new CilContext(arguments, []);
        var found = new List<(string, FieldDefinitionHandle, int, MemoryLayout)>();
        foreach (FieldDefinitionHandle handle in definition.GetFields())
        {
            FieldDefinition field = assembly.Metadata.GetFieldDefinition(handle);
            if ((field.Attributes & FieldAttributes.Literal) != 0 || (field.Attributes & FieldAttributes.Static) != 0 != isStatic) continue;
            found.Add((CodeTypes.NameOf(assembly.Metadata.GetString(field.Name)), handle, field.GetOffset(), Of(field.DecodeSignature(assembly.Types, context))));
        }
        return [.. found];
    }

    // ---- objects --------------------------------------------------------------------------

    /// <summary>The cells of an object of a class: those of the class below first, then one after the other for its own fields, as the file has them.</summary>
    public MemoryLayout OfObject(CilType type) => OfFields(type, isStatic: false);

    /// <summary>The cells with the static fields of a type.</summary>
    public MemoryLayout OfStatics(CilType type) => OfFields(type, isStatic: true);

    private MemoryLayout OfFields(CilType type, bool isStatic)
    {
        (CodeAssembly assembly, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(type, library.Load("System.Private.CoreLib"));
        var key = (assembly, handle, library.KeyOf(type.Arguments), isStatic);
        if (_objects.TryGetValue(key, out MemoryLayout? known)) return known;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new NotModeledException("types that are nested too deep");
        // In a memory a delegate has its object and its method, and .NET keeps more, in the two classes that all delegates have below them.
        if (!isStatic && (CodeTypes.IsDelegate(assembly, handle) || (assembly.Name == "System.Private.CoreLib" && assembly.NameOf(handle) is "System.Delegate" or "System.MulticastDelegate")))
            throw new NotModeledException("the fields of a delegate");
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        if (definition.GetGenericParameters().Count != type.Arguments.Length) throw new NotModeledException("a generic type without its type arguments");
        if (!isStatic && assembly.Name == "System.Private.CoreLib" && assembly.NameOf(handle) == "System.String") return _objects[key] = OfText(type, assembly, definition);
        var cells = new List<int>();
        var found = new Dictionary<(CodeAssembly, FieldDefinitionHandle), MemoryField>();
        // Of a class whose file is not there, only the fields have cells that the program names. What is in the others no code of a model reads.
        bool isUnknown = assembly.IsMissing;
        ulong begin = isUnknown && !isStatic ? BeginOf(assembly, handle) : 0;
        if (!isStatic && !isUnknown && !definition.BaseType.IsNil && assembly.NameOf(handle) != "System.Object")
        {
            MemoryLayout below = OfObject(CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, definition.BaseType, new CilContext(type.Arguments, []))));
            (isUnknown, begin) = (below.IsUnknown, below.Begin);
            cells.AddRange(below.Cells);
            foreach (((CodeAssembly, FieldDefinitionHandle) field, MemoryField at) in below.Fields) found.Add(field, at);
        }
        // What .NET keeps in the object of a type changes at any time, without a trace in the code. A text has all its characters in one cell, and no fields.
        bool isSilent = !isStatic && assembly.Name == "System.Private.CoreLib" && assembly.NameOf(handle) is "System.RuntimeType" or "System.String";
        (string Name, FieldDefinitionHandle Handle, int Offset, MemoryLayout Layout)[] own = isSilent ? [] : FieldsOf(assembly, definition, type.Arguments, isStatic);
        if ((definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout && !isStatic && !FieldPlaces.AreApart(assembly, handle))
        {
            if (!FieldPlaces.AreLoaded(assembly, handle)) throw new NotModeledException("a class with fields at places of which nobody knows whether .NET loads it");
            MemoryLayout over = WithOffsets(type, assembly, own, isClass: true);
            foreach (((CodeAssembly, FieldDefinitionHandle) field, MemoryField at) in over.Fields) found.Add(field, at with { First = -1, Cell = cells.Count + at.Cell });
            cells.AddRange(over.Cells);
            own = [];
        }
        foreach ((string name, FieldDefinitionHandle at, _, MemoryLayout layout) in own)
        {
            found.Add((assembly, at), new MemoryField(name, -1, cells.Count, 0, layout));
            cells.AddRange(layout.Cells);
        }
        var made = new MemoryLayout { Type = type, Leaves = [], Cells = [.. cells], Fields = found, IsUnknown = isUnknown, Begin = begin };
        if (begin != 0 && cells.Count > FieldsOfMissing) throw new NotModeledException("a class with too many fields, derived from one whose file is not there");
        _objects.Add(key, made);
        return made;
    }

    /// <summary>How many cells there are from the first one of such a class to that of the next.</summary>
    private const int FieldsOfMissing = 1 << 16;

    private readonly Dictionary<ulong, (CodeAssembly, TypeDefinitionHandle)> _begins = [];

    /// <summary>The first cell of a class whose file is not there. It depends on nothing but the name of the class.</summary>
    private ulong BeginOf(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        ulong begin = (BitConverter.ToUInt64(SHA256.HashData(Encoding.UTF8.GetBytes($"{assembly.Name} {assembly.NameOf(type)}"))) >> 20 << 16) + FieldsOfMissing;
        return _begins.TryAdd(begin, (assembly, type)) || _begins[begin] == (assembly, type) ? begin : throw new NotModeledException("two classes whose files are not there, and that nobody can tell apart");
    }

    /// <summary>A text has all its characters in one cell, and its length is not in a field. So only its first character has a place of its own.</summary>
    private MemoryLayout OfText(CilType type, CodeAssembly assembly, TypeDefinition definition)
    {
        var found = new Dictionary<(CodeAssembly, FieldDefinitionHandle), MemoryField>();
        foreach ((string name, FieldDefinitionHandle at, _, MemoryLayout layout) in FieldsOf(assembly, definition, type.Arguments, isStatic: false))
            if (name == "_firstChar") found.Add((assembly, at), new MemoryField(name, -1, 0, 0, layout));
        return new MemoryLayout { Type = type, Leaves = [], Cells = [0], Fields = found };
    }
}
