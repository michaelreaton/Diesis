// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

internal enum ModelTypeKind
{
    /// <summary>An integer of a fixed number of bits, without a sign.</summary>
    Bits,

    Bool,

    /// <summary>A <c>double</c>, a <c>float</c> or a <c>decimal</c>. A model does not say what a calculation with it gives, only which calculation it is.</summary>
    Real,

    /// <summary>A text that stands in the code, as a key of a dictionary.</summary>
    Text,

    /// <summary>A <c>string</c> of .NET as a value: null, or its characters of 16 bits. Which object it is, a model does not say.</summary>
    Characters,

    /// <summary>The result of a method that returns nothing.</summary>
    Unit,

    /// <summary>The fields of a struct or of an object, each by its name.</summary>
    Record,

    /// <summary>What an array has in it.</summary>
    Array,

    /// <summary>An array or object that may be null, as C# says it with <c>?</c> behind the type of a field.</summary>
    Optional,

    /// <summary>Several results of one call: what it returns, and what it leaves in the places it was given.</summary>
    Tuple,

    /// <summary>Where a value is: a variable, or a field of one. It has no place in a model, and the translator always knows which place it is.</summary>
    Address,

    /// <summary>An object of which nothing is known, or a text that .NET makes for a message. It can only become part of an exception's message.</summary>
    Opaque,

    /// <summary>A new exception that has not been thrown yet.</summary>
    Exception,

    /// <summary>How far a <c>foreach</c> is in its list. No model has one: the translator knows the list and what was asked of it.</summary>
    Enumerator,

    /// <summary>A delegate. No model has one: the translator knows the method that it runs, and what it runs it on.</summary>
    Function,

    /// <summary>All objects there are, with what is in them, for a model of the second kind.</summary>
    Memory,

    /// <summary>How a call ends that works in a memory. <see cref="ModelType.Element"/> is the type of its result.</summary>
    End,

    /// <summary>The cells of a new object, as they are before anybody has written to them.</summary>
    Cells,

    /// <summary>The names of some types.</summary>
    Names,

    /// <summary>A method that is called before its own definition: <see cref="ModelType.Parts"/> is what it is given, and <see cref="ModelType.Element"/> how it ends.</summary>
    Method,
}

/// <summary>The type of a value in a model.</summary>
internal sealed record ModelType(ModelTypeKind Kind, int Width = 0, ModelRecord? Record = null, string? Name = null, ModelType? Element = null)
{
    public static readonly ModelType Bool = new(ModelTypeKind.Bool);
    public static readonly ModelType Unit = new(ModelTypeKind.Unit);
    public static readonly ModelType Text = new(ModelTypeKind.Text);
    public static readonly ModelType Characters = new(ModelTypeKind.Characters);
    public static readonly ModelType Opaque = new(ModelTypeKind.Opaque);
    public static readonly ModelType Address = new(ModelTypeKind.Address);
    public static readonly ModelType Function = new(ModelTypeKind.Function);
    public static readonly ModelType Memory = new(ModelTypeKind.Memory);
    public static readonly ModelType Cells = new(ModelTypeKind.Cells);
    public static readonly ModelType Names = new(ModelTypeKind.Names);
    /// <summary>The place of the list, the number of the element that comes next, and whether there was one at the last step.</summary>
    public static readonly ModelType Enumerator = new(ModelTypeKind.Enumerator, 0, new ModelRecord("", "", [new("list", Address, null), new("next", new(ModelTypeKind.Bits, 32), null), new("open", Bool, null)], []));

    public static readonly ModelType Bits8 = new(ModelTypeKind.Bits, 8);
    public static readonly ModelType Bits16 = new(ModelTypeKind.Bits, 16);
    public static readonly ModelType Bits32 = new(ModelTypeKind.Bits, 32);
    public static readonly ModelType Bits64 = new(ModelTypeKind.Bits, 64);
    public static readonly ModelType Bits128 = new(ModelTypeKind.Bits, 128);

    public static readonly ModelType Double = new(ModelTypeKind.Real, 64, null, "Dotnet.Double");
    public static readonly ModelType Single = new(ModelTypeKind.Real, 32, null, "Dotnet.Single");
    public static readonly ModelType Decimal = new(ModelTypeKind.Real, 128, null, "Dotnet.Decimal");

    /// <summary>A whole number of any size. Its width stands for none.</summary>
    public static readonly ModelType BigInteger = new(ModelTypeKind.Real, 0, null, "Dotnet.BigInteger");

    public bool IsBits => Kind == ModelTypeKind.Bits;

    /// <summary>Whether the value can be written in Lean, and not only be thrown.</summary>
    public bool IsWritable => Kind is not (ModelTypeKind.Opaque or ModelTypeKind.Exception or ModelTypeKind.Address or ModelTypeKind.Enumerator or ModelTypeKind.Function);

    /// <summary>Whether it is made of parts.</summary>
    public bool HasParts => Record is not null;

    /// <summary>The types of the parts.</summary>
    public IReadOnlyList<ModelField> Parts => Record?.Fields ?? [];

    public static ModelType Bits(int width) => width switch
    {
        8 => Bits8,
        16 => Bits16,
        32 => Bits32,
        64 => Bits64,
        128 => Bits128,
        _ => throw new ArgumentOutOfRangeException(nameof(width)),
    };

    public static ModelType ArrayOf(ModelType element) => new(ModelTypeKind.Array, 0, null, null, element);

    public static ModelType EndOf(ModelType result) => new(ModelTypeKind.End, 0, null, null, result);

    public static ModelType MethodOf(IEnumerable<ModelType> given, ModelType end)
        => new(ModelTypeKind.Method, 0, new ModelRecord("", "", [.. given.Select(static (p, i) => new ModelField(i.ToString(CultureInfo.InvariantCulture), p, null))], []), null, end);

    public static ModelType OptionalOf(ModelType content) => new(ModelTypeKind.Optional, 0, null, null, content);

    /// <summary>Whether a value of this type is an array or object, or the null that a model speaks about.</summary>
    public bool IsOptional => Kind == ModelTypeKind.Optional;

    /// <summary>Whether it is a <c>double</c> or a <c>float</c>: a calculation with them is rounded, and one that is no number is unlike itself.</summary>
    public bool IsFloating => this == Double || this == Single;

    /// <summary>
    /// Whether a variable of this type has a reference, and what is changed through another variable with the same one is seen in this one. An object that nothing can change is
    /// a value like any other. Whether two names can be for one place is another question, which <see cref="LoadedTypes.MayShareBytes"/> and <see cref="CodeTypes.MayLeadInto"/> answer.
    /// </summary>
    public bool IsReference => Kind == ModelTypeKind.Array || Record is { IsObject: true, IsFixed: false };

    /// <summary>Whether a variable of this type has a reference, or null in its place.</summary>
    public bool LeadsToReference => IsReference || (IsOptional && Element!.LeadsToReference);

    /// <summary>Whether a variable of this type can be null without a model that says so.</summary>
    public bool CanBeNull => Kind == ModelTypeKind.Array || Record is { IsObject: true };

    /// <summary>Whether a new value of this type has a null somewhere in it.</summary>
    public bool BeginsWithNull => CanBeNull || Parts.Any(static p => p.Type.BeginsWithNull);

    /// <summary>Whether a value of this type has a reference somewhere in it. For an array or an object the question is about its elements or fields.</summary>
    public bool HasReferences => Parts.Any(static p => p.Type.IsReference || p.Type.HasReferences) || Element is { } e && (e.IsReference || e.HasReferences);

    /// <summary>Whether a variable of this type has a reference anywhere, itself or in a field of a struct. Only what has none is a value that nobody else can write to.</summary>
    public bool HoldsReference => IsReference || HasReferences;

    public static ModelType Of(ModelRecord record) => new(ModelTypeKind.Record, 0, record);

    /// <summary>Several values as one. One value is itself, and none is <see cref="Unit"/>.</summary>
    public static ModelType TupleOf(IReadOnlyList<ModelType> parts) => parts.Count switch
    {
        0 => Unit,
        1 => parts[0],
        _ => new(ModelTypeKind.Tuple, 0, new ModelRecord("", "", [.. parts.Select(static (p, i) => new ModelField(i.ToString(CultureInfo.InvariantCulture), p, null))], [])),
    };

    public static ModelType NewException(string name) => new(ModelTypeKind.Exception, 0, null, name);
}

/// <summary>A field of a struct or an object.</summary>
/// <param name="Name">Its name in Lean.</param>
/// <param name="Type">Its type in the model.</param>
/// <param name="Code">Its type in the code. Null for a part of several results.</param>
internal sealed record ModelField(string Name, ModelType Type, CilType? Code)
{
    public FieldDefinitionHandle Handle { get; init; }

    /// <summary>Where <see cref="Handle"/> is defined: that of a base class may be in another assembly.</summary>
    public CodeAssembly? Home { get; init; }

    /// <summary>For a property of an interface: the method that gives it, with what stands for the type parameters of its interface. There is no field then.</summary>
    public (CodeAssembly Home, MethodDefinitionHandle Method, string Arguments)? Getter { get; init; }

    /// <summary>Whether only a constructor can write it.</summary>
    public bool IsReadOnly { get; init; }

    /// <summary>Whether it is for an array or object, and C# says that it is never null.</summary>
    public bool IsNeverNull { get; init; }
}

/// <summary>
/// The fields of a struct or class. There is one object for each type of the code, so two of them are the same type only when they are the same object.
/// </summary>
/// <param name="name">Its name in Lean.</param>
/// <param name="about">What it is, for a reader.</param>
/// <param name="fields">The fields that a model speaks about.</param>
/// <param name="leftOut">The fields that no model speaks about, each with the reason.</param>
internal sealed class ModelRecord(string name, string about, IReadOnlyList<ModelField> fields, IReadOnlyList<string> leftOut) : IEquatable<ModelRecord>
{
    public string Name { get; } = name;

    public string About { get; } = about;

    public IReadOnlyList<ModelField> Fields { get; } = fields;

    public IReadOnlyList<string> LeftOut { get; } = leftOut;

    /// <summary>
    /// For a struct, the same fields as in <see cref="LeftOut"/>, each with its type where that can be read. A method that writes a whole struct writes them too, and a reference can lead into one of them.
    /// </summary>
    public IReadOnlyList<(FieldDefinitionHandle Handle, CilType? Code)> FieldsLeftOut { get; init; } = [];

    /// <summary>Whether it is a class.</summary>
    public bool IsObject { get; init; }

    /// <summary>
    /// Whether it is a class of which no field can be written once an object is made. Two variables with the same object are then no different from two with equal ones. This is about
    /// the fields that a model speaks of: a method that reads or writes one of <see cref="LeftOut"/> is refused.
    /// </summary>
    public bool IsFixed { get; init; }

    /// <summary>Whether it is an interface. The fields are then what its properties give, which is right only for an object whose properties give the same each time.</summary>
    public bool IsInterface { get; init; }

    /// <summary>
    /// The class that this one is derived from. Its fields are the first ones here, in the same order. Null for a struct, for a class right below <c>object</c>, and when the
    /// base class has no model: <see cref="LeftOut"/> says so then.
    /// </summary>
    public ModelRecord? Base { get; init; }

    /// <summary>Whether an object of this class is one of another class, or of one derived from it.</summary>
    public bool IsOrDerivesFrom(ModelRecord other)
    {
        for (ModelRecord? record = this; record is not null; record = record.Base)
            if (record == other) return true;
        return false;
    }

    /// <summary>Whether it has a field that can be written after an object is made, in a model or left out of it.</summary>
    public bool HasWritableFields { get; init; }

    /// <summary>What stands for the type parameters of the type.</summary>
    public IReadOnlyList<CilType> Arguments { get; init; } = [];

    /// <summary>Where the type is defined. Null for several results.</summary>
    public (CodeAssembly Assembly, TypeDefinitionHandle Type)? Definition { get; init; }

    /// <summary>Whether it is what C# writes as <c>int?</c>.</summary>
    public bool IsNullable => Definition is var (assembly, type) && assembly.Name == "System.Private.CoreLib" && assembly.NameOf(type) == "System.Nullable`1";

    // Several results have no type of the code. They are the same when their parts are.
    public bool Equals(ModelRecord? other) => ReferenceEquals(this, other)
        || (other is { Definition: null } && Definition is null && Fields.Select(static f => f.Type).SequenceEqual(other.Fields.Select(static f => f.Type)));

    public override bool Equals(object? obj) => Equals(obj as ModelRecord);

    public override int GetHashCode() => HashCode.Combine(Name, Fields.Count);
}

/// <summary>A place where a value is: a variable of the code, then the fields and array elements that lead from it to the value.</summary>
internal sealed record ModelPlace(int Variable, ImmutableArray<PlaceStep> Path)
{
    /// <summary>
    /// Whether a <c>ReadOnlySpan&lt;T&gt;</c> gave the reference to this place, or to what this place is in. What is there can be a text, or a table in the file of the program. C# lets nobody write through such a reference.
    /// </summary>
    public bool IsReadOnly { get; init; }

    public ModelPlace Below(PlaceStep step) => this with { Path = Path.Add(step) };

    public ModelPlace Below(int field) => Below(new PlaceStep(field, null));

    /// <summary>Whether this is another place or somewhere in it.</summary>
    public bool IsIn(ModelPlace other) => Variable == other.Variable && Path.AsSpan().StartsWith(other.Path.AsSpan());

    /// <summary>For a part of an array the array, and for anything else the same place. Whoever has a part has the array: a write through the one is seen through the other.</summary>
    public ModelPlace Shown => Path is [.., { IsPart: true }] ? this with { Path = Path[..^1] } : this;
}

/// <summary>From a value to a part of it.</summary>
/// <param name="Field">The number of a field.</param>
/// <param name="Index">For an element of an array, which one. For a part of one, where it begins.</param>
/// <param name="Count">For a part of an array, how many elements it has. It can only be the last step: an element of a part is an element of the array.</param>
internal readonly record struct PlaceStep(int Field, ModelValue? Index, ModelValue? Count = null)
{
    public bool IsPart => Count is not null;

    /// <summary>The type of what is there, in something of a type.</summary>
    public ModelType In(ModelType type) => IsPart ? type : Index is null && !type.IsOptional ? type.Parts[Field].Type : type.Element!;

    /// <summary>The same step with other numbers in it.</summary>
    public PlaceStep With(Func<ModelValue, ModelValue> other) => this with { Index = Index is null ? null : other(Index), Count = Count is null ? null : other(Count) };
}
