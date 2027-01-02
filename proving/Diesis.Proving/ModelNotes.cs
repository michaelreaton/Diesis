// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What some values of a model with one memory stand for in the code. Lean is not told of it: it is for those who look at a finished model.</summary>
internal sealed class ModelNotes
{
    /// <summary>For the name of a type, the type.</summary>
    public Dictionary<ModelValue, CilType> Types { get; } = [];

    /// <summary>For the name of a method, the method.</summary>
    public Dictionary<ModelValue, CilMethod> Methods { get; } = [];

    private readonly Dictionary<ModelValue, ImmutableArray<MemoryAccess>> _accesses = [];

    /// <summary>
    /// For an object or a place that is read from the memory, and for a write of one, what the instructions say that do it. There can be several: two classes can have a field of one name in the same cell, and what a method reads from an object that can be of
    /// either is one value then.
    /// </summary>
    public ImmutableArray<MemoryAccess> AccessesOf(ModelValue value) => _accesses.GetValueOrDefault(value, [MemoryAccess.Unknown]);

    /// <summary>Notes one more instruction for a value.</summary>
    public void Add(ModelValue value, MemoryAccess by)
    {
        ImmutableArray<MemoryAccess> known = _accesses.GetValueOrDefault(value, []);
        if (!known.Any(by.IsSame)) _accesses[value] = known.Add(by);
    }

    /// <summary>For an object or a place that the method is given, the type that the code of the method has for it.</summary>
    public Dictionary<ModelValue, CilType> Given { get; } = [];

    /// <summary>For an object that somebody else has made, the classes that it can have. There are no others.</summary>
    public Dictionary<ModelValue, ImmutableArray<CilType>> Classes { get; } = [];

    /// <summary>For such a delegate, the methods that it can call. There are no others.</summary>
    public Dictionary<ModelValue, ImmutableArray<CilMethod>> Codes { get; } = [];

    /// <summary>
    /// What the code knows of the class of an object where it hands it on: as after a cast, or after a question for its class. Such a place is the step of a call, the memory after it was written somewhere, or the end of the method.
    /// </summary>
    public Dictionary<(object Place, ModelValue Object), (CilType Type, bool IsExactly)> Seen { get; } = [];

    /// <summary>For the name of the method that an object of an unknown class has for a virtual one, which a delegate is made of.</summary>
    public Dictionary<ModelValue, VirtualCodeNote> Virtual { get; } = [];
}

/// <summary>What an instruction says of the place where it reads or writes.</summary>
/// <param name="Owner">The type that has the field, or an array of any type for one of its elements. Null when the instruction names neither, as one that is given a reference.</param>
/// <param name="Field">The field, when an object alone stands in it.</param>
/// <param name="Type">The type of the object in the field, when it is a part of a struct there.</param>
internal sealed record MemoryAccess(CilType? Owner, (CodeAssembly Assembly, FieldDefinitionHandle Handle)? Field = null, CilType? Type = null)
{
    public static readonly MemoryAccess Unknown = new(Owner: null);

    /// <summary>The classes that the object in the field can have, when the code shows that there are no others.</summary>
    public ImmutableArray<CilType>? Classes { get; init; }

    /// <summary>For such a delegate, the methods that it can call. There are no others.</summary>
    public ImmutableArray<CilMethod> Codes { get; init; } = [];

    public bool IsSame(MemoryAccess other)
        => Field == other.Field && Type?.Text == other.Type?.Text && (Owner is null ? other.Owner is null : other.Owner is not null && CodeLibrary.ByHome.Equals(Owner, other.Owner));
}

/// <param name="Method">The virtual method.</param>
/// <param name="Origin">Where the delegate is made.</param>
/// <param name="Asked">The classes that the code has asked for before. For each of these there is another delegate.</param>
internal sealed record VirtualCodeNote(CilMethod Method, CodeOrigin Origin, AskedFor? Asked);
