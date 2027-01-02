// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Whether a value can have a part of an array in it.</summary>
/// <remarks>
/// Who calls a method has a copy where the code has a part of an array. So it is asked of everything that leaves a method what it can contain, and not whether it is one of the containers somebody thought of:
/// whatever has such an array in its model is taken to have a part of one, unless its type shows that the array is one of its own.
/// </remarks>
internal static partial class CodeTypes
{
    /// <summary>Whether a value of a type can contain a <c>Span</c> or <c>Memory</c> that is a part of one of these arrays, at any depth.</summary>
    public static bool MayHavePart(CilType type, IReadOnlyCollection<ModelType> arrays) => MayHavePart(type, arrays, []);

    /// <summary>Whether a type has another one in it.</summary>
    public static bool Has(ModelType type, ModelType wanted) => type == wanted || (type.Element is { } element && Has(element, wanted)) || type.Parts.Any(p => Has(p.Type, wanted));

    private static bool MayHavePart(CilType type, IReadOnlyCollection<ModelType> arrays, HashSet<string> open)
    {
        if (type.IsPlace) return MayHavePart(type.Element!, arrays, open);
        ModelType model;
        try
        {
            model = Of(type);
        }
        catch (NotModeledException)
        {
            return true;
        }
        if (!arrays.Any(array => Has(model, array))) return false;
        if (type.Kind == CilTypeKind.Array) return MayHavePart(type.Element!, arrays, open);
        if (ElementOfList(type) is { } listed) return MayHavePart(listed, arrays, open);
        if (PairOfDictionary(type) is var (key, value)) return MayHavePart(key, arrays, open) || MayHavePart(value, arrays, open);
        // What an interface gives is code of others.
        if (model.Record is not { IsInterface: false } record || !open.Add(type.Key)) return true;
        bool may = record.Fields.Any(f => f.Code is null || MayHavePart(f.Code, arrays, open));
        open.Remove(type.Key);
        return may;
    }
}
