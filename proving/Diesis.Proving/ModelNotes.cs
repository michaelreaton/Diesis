// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What some values of a model with one memory stand for in the code. Lean is not told of it: it is for those who look at a finished model.</summary>
internal sealed class ModelNotes
{
    /// <summary>For the name of a type, the type.</summary>
    public Dictionary<ModelValue, CilType> Types { get; } = [];

    /// <summary>For the name of a method, the method.</summary>
    public Dictionary<ModelValue, CilMethod> Methods { get; } = [];

    /// <summary>For an object that was read from a field, the field, and what stands for the type parameters of its type.</summary>
    public Dictionary<ModelValue, (CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner)> Fields { get; } = [];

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

/// <param name="Method">The virtual method.</param>
/// <param name="Origin">Where the delegate is made.</param>
/// <param name="Asked">The classes that the code has asked for before. For each of these there is another delegate.</param>
internal sealed record VirtualCodeNote(CilMethod Method, CodeOrigin Origin, AskedFor? Asked);
