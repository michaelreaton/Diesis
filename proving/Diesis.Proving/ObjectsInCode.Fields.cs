// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

/// <summary>Of which classes the objects can be that are in a field.</summary>
internal sealed partial class ObjectsInCode
{
    private readonly Dictionary<FieldDefinitionHandle, Births?> _kept = [];

    /// <summary>The same objects without a word about fields. An empty set is null, or something that the code does not say.</summary>
    public Births WithoutFields(Births objects)
    {
        if (!objects.Any(static o => o.Kind == BirthKind.Kept)) return objects;
        var all = ImmutableHashSet.CreateBuilder<Birth>();
        var seen = new HashSet<Birth>();
        var open = new Stack<Birth>(objects);
        while (open.TryPop(out Birth next))
        {
            if (next.Kind != BirthKind.Kept)
            {
                all.Add(next);
                continue;
            }
            if (!seen.Add(next)) continue;
            if (KeptIn(next.Field) is not { } kept)
            {
                all.Add(Birth.Elsewhere(next.Type));
                continue;
            }
            // In the code of a generic type its type parameters stand for themselves.
            foreach (Birth one in kept) open.Push(IsToldAnywhere(one) ? one : Birth.Elsewhere(next.Type));
        }
        return all.ToImmutable();
    }

    /// <summary>
    /// Whether what is said of an object also says something where other code has it. A type parameter stands for another type there. And another test can have made a delegate: without its method nobody knows what that runs.
    /// </summary>
    private static bool IsToldAnywhere(Birth one) => one.Kind == BirthKind.OfDotnet || one.Method is not null || (one.Type?.Text.Contains('!') == false && !(one.Kind == BirthKind.Made && IsDelegate(one.Type)));

    /// <summary>What all code together puts into a field. Null when nobody can tell.</summary>
    private Births? KeptIn(FieldDefinitionHandle field)
    {
        if (_kept.TryGetValue(field, out Births? known)) return known;
        known = IsOnlyWrittenHere(field) ? FindKept(field) : null;
        _kept.Add(field, known);
        return known;
    }

    /// <summary>Whether all that is ever in a field is what an instruction of this assembly puts there, with the name of the field.</summary>
    /// <remarks>
    /// A library can look through the objects that it gets, and write to their public fields, so the field is private, or <c>readonly</c>, or one of a class that the compiler has made. Reflection finds a private one, too. An
    /// attribute can tell a library to do so, and then it has a word in it. When the program itself does it, its code has the name of the field as a text or in an expression tree, or it asks for fields without a name. It writes
    /// to one with one of a few methods of .NET, and when any code of the program names such a method, no field counts any more.
    /// </remarks>
    private bool IsOnlyWrittenHere(FieldDefinitionHandle field)
    {
        FieldDefinition declared = assembly.Metadata.GetFieldDefinition(field);
        TypeDefinitionHandle owner = declared.GetDeclaringType();
        bool isPrivate = CodeTypes.IsHidden(assembly, field) && ((declared.Attributes & FieldAttributes.FieldAccessMask) == FieldAttributes.Private || (assembly.IsMadeByCompiler(owner) && assembly.HasHiddenName(owner)));
        bool isReadOnly = (declared.Attributes & FieldAttributes.InitOnly) != 0 && !assembly.Library.IsNothingHidden && !assembly.Library.ReachesField(assembly, field);
        if ((!isPrivate && !isReadOnly) || assembly.NamesItself || assembly.ReferredFields.Contains(field) || assembly.ShownFields.Contains(field)) return false;
        if (CanHaveAnotherName(declared)) return false;
        TypeDefinition around = assembly.Metadata.GetTypeDefinition(owner);
        // Such a type can have the layout of one in native code, and then .NET fills its fields from there.
        if ((declared.Attributes & FieldAttributes.Static) == 0 && (around.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.AutoLayout) return false;
        // The field of an array in a struct stands for all its elements, and code writes to these without its name.
        if (OwnFields.TellsOthers(assembly, declared.GetCustomAttributes()) || OwnFields.TellsOthers(assembly, around.GetCustomAttributes(), ForTestFrameworks) || (around.Attributes & OwnFields.Serializable) != 0
            || assembly.HasAttributeOfDotnet(around.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute")) return false;
        string name = assembly.Metadata.GetString(declared.Name);
        return !_isAnyFieldSet.Value && !program.Homes.Any(home => home.Texts.Contains(name));
    }

    /// <summary>
    /// Whether code of the program could write to a field under another name: when it takes an object or a struct for one of another type, or goes on from a reference to one field to the next. The project does not know the types
    /// of the test, but a helper in it can do so with what it gets. A static field is in no object. The object with the variables of a lambda comes to others only as the target of a delegate, or in an expression tree, and there
    /// the code has the name of one of its fields. An iterator is an object that the caller gets.
    /// </summary>
    private bool CanHaveAnotherName(FieldDefinition field)
    {
        if (!program.Homes.Any(static h => h.IsUnsafe)) return false;
        TypeDefinition around = assembly.Metadata.GetTypeDefinition(field.GetDeclaringType());
        if (around.GetFields().Any(f => assembly.ReferredFields.Contains(f) || assembly.ShownFields.Contains(f))) return true;
        if ((field.Attributes & FieldAttributes.Static) != 0) return false;
        bool isOfLambda = assembly.IsMadeByCompiler(field.GetDeclaringType()) && assembly.HasHiddenName(field.GetDeclaringType()) && around.GetInterfaceImplementations().Count == 0;
        return !isOfLambda || program.Homes.Any(static h => h.AsksForTargets);
    }

    /// <summary>Whether the program can write to a field that it does not name. One assembly can find it, and another one put it into an expression tree.</summary>
    private readonly Lazy<bool> _isAnyFieldSet = new(() => program.Homes.Any(static h => h.SetsFoundFields) || (program.Homes.Any(static h => h.FindsFields) && program.Homes.Any(static h => h.PutsFieldsIntoExpressions)));

    /// <summary>The attributes by which a test framework finds its tests and says when they run. It calls the constructor and the methods of the class, and leaves its private fields alone.</summary>
    private static readonly HashSet<string> ForTestFrameworks =
    [
        "Xunit.CollectionAttribute", "Xunit.CollectionAttribute`1", "Xunit.TraitAttribute",
        "NUnit.Framework.CategoryAttribute", "NUnit.Framework.NonParallelizableAttribute", "NUnit.Framework.ParallelizableAttribute", "NUnit.Framework.TestFixtureAttribute",
        "Microsoft.VisualStudio.TestTools.UnitTesting.DoNotParallelizeAttribute", "Microsoft.VisualStudio.TestTools.UnitTesting.TestCategoryAttribute", "Microsoft.VisualStudio.TestTools.UnitTesting.TestClassAttribute",
    ];

    private Births? FindKept(FieldDefinitionHandle field)
    {
        Births all = [];
        try
        {
            foreach ((MethodDefinitionHandle method, bool writes) in assembly.UsesOfOwnFields[field])
            {
                if (!writes) continue;
                // Another test can have called it, with anything.
                if (!In(new CilMethod(assembly, method), null).Kept.TryGetValue(field, out Births? kept)) return null;
                all = all.Union(kept);
            }
        }
        catch (NotModeledException)
        {
            return null;
        }
        // Where no code writes to it, .NET can have done so.
        return all.IsEmpty ? null : all;
    }

    private readonly Dictionary<EntityHandle, bool> _overlaps = [];

    /// <summary>Whether two fields of a type can be in one place. Then an object of one class can be in a field for another, and no type says what it is.</summary>
    private bool CanOverlap(EntityHandle field)
    {
        if (_overlaps.TryGetValue(field, out bool known)) return known;
        try
        {
            (CodeAssembly home, FieldDefinitionHandle found) = CodeTypes.FieldOf(assembly, field);
            known = (home.Metadata.GetTypeDefinition(home.Metadata.GetFieldDefinition(found).GetDeclaringType()).Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout;
        }
        catch (NotModeledException)
        {
            // Without its library there is no object with the field.
        }
        _overlaps.Add(field, known);
        return known;
    }
}
