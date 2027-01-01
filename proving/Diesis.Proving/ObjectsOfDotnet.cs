// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>What gives an object of a class that stands in .NET itself. Whatever is called of such a one runs a method of .NET.</summary>
/// <remarks>
/// A method of .NET can also give back what somebody has handed to it, or what a program has put into a static property such as <c>Console.Out</c>. So only what stands here counts, and everything else is unknown.
/// </remarks>
internal static class ObjectsOfDotnet
{
    /// <summary>
    /// The methods of <c>Enumerable</c> that give a sequence of .NET over the one that they are given, or that one itself. Whoever goes through the new one goes through the other as well.
    /// </summary>
    public static readonly ImmutableHashSet<string> OfSequences =
    [
        "AggregateBy", "Append", "AsEnumerable", "Cast", "Chunk", "Concat", "CountBy", "DefaultIfEmpty", "Distinct", "DistinctBy", "Empty", "Except", "ExceptBy", "GroupBy", "GroupJoin", "Index", "InfiniteSequence", "Intersect",
        "IntersectBy", "Join", "LeftJoin", "OfType", "Order", "OrderBy", "OrderByDescending", "OrderDescending", "Prepend", "Range", "Repeat", "Reverse", "RightJoin", "Select", "SelectMany", "Sequence", "Shuffle", "Skip", "SkipLast",
        "SkipWhile", "Take", "TakeLast", "TakeWhile", "ToLookup", "Union", "UnionBy", "Where", "Zip",
    ];

    /// <summary>Those that ask the sequence itself for the new one. A class of a program can give what it likes there.</summary>
    public static readonly ImmutableHashSet<string> OfOrdered = ["ThenBy", "ThenByDescending"];

    /// <summary>Those that fill a new list or table. It is of exactly the class that they name.</summary>
    public static readonly ImmutableHashSet<string> OfLists = ["ToDictionary", "ToHashSet", "ToList"];

    /// <summary>The classes whose objects go through what they have in them with a class of .NET. One that is made around something else, as <c>ReadOnlyCollection</c> is, asks that.</summary>
    private static readonly ImmutableHashSet<string> s_collections =
    [
        "System.Collections.ArrayList", "System.Collections.BitArray", "System.Collections.Generic.Dictionary`2", "System.Collections.Generic.HashSet`1", "System.Collections.Generic.LinkedList`1", "System.Collections.Generic.List`1",
        "System.Collections.Generic.Queue`1", "System.Collections.Generic.SortedDictionary`2", "System.Collections.Generic.SortedList`2", "System.Collections.Generic.SortedSet`1", "System.Collections.Generic.Stack`1",
        "System.Collections.Hashtable", "System.Collections.Queue", "System.Collections.SortedList", "System.Collections.Stack", "System.String",
    ];

    /// <summary>What a method gives that runs as it is named. Null when nobody can tell.</summary>
    /// <param name="called">The method.</param>
    /// <param name="given">What it is called with, <c>this</c> first.</param>
    /// <param name="gives">The type of its result.</param>
    public static ImmutableHashSet<Birth>? GivenBy(CilMethod called, IReadOnlyList<ImmutableHashSet<Birth>> given, CilType gives)
    {
        if (!called.Assembly.IsPartOfDotnet) return null;
        switch (called.Assembly.NameOf(called.DeclaringType))
        {
            // C# writes it for `new T()`.
            case "System.Activator" when called is { Name: "CreateInstance", TypeArguments.Count: 1 } && !gives.Text.Contains('!'):
                return [Birth.Made(gives)];
            case "System.Array" when called.Name == "GetEnumerator":
                return [Birth.OfDotnet];
            case "System.Linq.Enumerable" when OfSequences.Contains(called.Name):
                return [Birth.OfDotnet, .. given.Where((_, i) => MayBeSequence(called.Signature.ParameterTypes[i])).SelectMany(static g => g)];
            case "System.Linq.Enumerable" when OfOrdered.Contains(called.Name) && given[0].All(static o => o.Kind == BirthKind.OfDotnet):
                return [Birth.OfDotnet];
            case "System.Linq.Enumerable" when OfLists.Contains(called.Name):
                return [Birth.Made(gives)];
            default:
                return null;
        }
    }

    /// <summary>What a virtual method gives when it is called of some object. Null when nobody can tell.</summary>
    public static ImmutableHashSet<Birth>? GivenBy(CilMethod called, Birth one)
        => called.Name == "GetEnumerator" && called.Assembly.IsPartOfDotnet && (one.Kind == BirthKind.OfDotnet || one.Type?.Kind == CilTypeKind.Array || (one.Kind == BirthKind.Made && IsCollection(one.Type!))) ? [Birth.OfDotnet] : null;

    /// <summary>A number, a delegate and a comparer are none.</summary>
    private static bool MayBeSequence(CilType type) => ObjectsInCode.IsTold(type) && type.Element?.Text is not ("System.Collections.Generic.IComparer`1" or "System.Collections.Generic.IEqualityComparer`1");

    /// <summary>Whether the compiler has made a class for a list in brackets where the code asks for an interface. It hands everything on to an array or a <c>List&lt;T&gt;</c> that nobody else has.</summary>
    public static bool IsListInBrackets(CodeAssembly assembly, System.Reflection.Metadata.TypeDefinitionHandle type) => assembly.IsMadeByCompiler(type) && assembly.NameOf(type).StartsWith("<>z__ReadOnly", System.StringComparison.Ordinal);

    private static bool IsCollection(CilType type)
    {
        if (type.Is(System.Reflection.Metadata.PrimitiveTypeCode.String)) return true;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
        try
        {
            (CodeAssembly home, System.Reflection.Metadata.TypeDefinitionHandle found) = CilMethod.DefinitionOf(type, (type.Element ?? type).Assembly!);
            return home.IsPartOfDotnet && s_collections.Contains(home.NameOf(found));
        }
        catch (NotModeledException)
        {
            return false;
        }
    }
}
