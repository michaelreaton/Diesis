// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A static constructor with loops, with objects of the program or with tables that it fills is no row of calculations. It is followed as a whole then, by a <see cref="ConstructorRun"/>. What that one
/// knows about a field becomes its value here. Of a number that it does not know, such as a square root, the part of the constructor that calculates it may still say which one it is.
/// </remarks>
internal sealed partial class StaticFields
{
    /// <summary>A type of which the constructor is being followed has neither yet.</summary>
    private sealed class RunOfType
    {
        public ConstructorRun? Run { get; set; }

        public string? Problem { get; set; }
    }

    private readonly Dictionary<(CodeAssembly, TypeDefinitionHandle, string), RunOfType> _runs = [];

    /// <summary>What the static constructor of a type leaves behind, for the type arguments that it is given.</summary>
    /// <exception cref="NotModeledException">
    /// It is not known, or that constructor needs this one. Which values the types in such a ring find depends on which of them a program uses first. So none of them has any here, nor has a type that
    /// asks for one of them.
    /// </exception>
    public ConstructorRun RunOf(CodeAssembly home, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments)
    {
        (CodeAssembly, TypeDefinitionHandle, string) key = (home, type, CilContext.KeyOf(arguments));
        if (_runs.TryGetValue(key, out RunOfType? known)) return known.Run ?? throw new NotModeledException(known.Problem ?? "a static constructor that needs its own type");
        _runs.Add(key, known = new RunOfType());
        try
        {
            if (home.Metadata.GetTypeDefinition(type).GetGenericParameters().Count != arguments.Count) throw new NotModeledException("a static field of a generic type");
            var run = new ConstructorRun(this, home, type, arguments);
            MethodDefinitionHandle constructor = CilMethod.StaticConstructorOf(home, type);
            if (!constructor.IsNil) run.ToTheEnd(constructor);
            known.Run = run;
            return run;
        }
        catch (NotModeledException problem)
        {
            known.Problem = problem.Construct;
            throw;
        }
        catch (BadImageFormatException)
        {
            known.Problem = "code that cannot be read";
            throw new NotModeledException(known.Problem);
        }
    }

    private static bool IsStaticConstructor(CodeAssembly home, MethodDefinitionHandle method, TypeDefinitionHandle type)
        => home.Metadata.GetMethodDefinition(method) is var definition && definition.GetDeclaringType() == type && CilMethod.IsNamedByTheRuntime(definition) && home.Metadata.StringComparer.Equals(definition.Name, ".cctor");

    /// <summary>Follows a static constructor as a whole, and takes the values from there.</summary>
    /// <param name="home">The assembly with the type.</param>
    /// <param name="type">The type.</param>
    /// <param name="fields">Where to put them.</param>
    /// <param name="models">Gives the model of a method.</param>
    /// <param name="isKnownToEnd">Whether it has been followed in parts already, so that only the values are of interest that are not there yet.</param>
    /// <returns>Whether it is known to end.</returns>
    private bool TryRun(CodeAssembly home, TypeDefinitionHandle type, TypeFields fields, Func<CilMethod, MethodModel> models, bool isKnownToEnd)
    {
        ConstructorRun run;
        try
        {
            run = RunOf(home, type, []);
        }
        catch (NotModeledException)
        {
            return false;
        }
        // The code that nobody has followed could have changed them afterwards.
        if (!isKnownToEnd)
        {
            fields.Values.Clear();
            fields.Problems.Clear();
        }
        Dictionary<FieldDefinitionHandle, (ModelValue Value, CilMethod? Initializer)> parts = isKnownToEnd ? [] : PartsOf(home, type, models);
        MetadataReader metadata = home.Metadata;
        MethodDefinitionHandle constructor = CilMethod.StaticConstructorOf(home, type);
        foreach (FieldDefinitionHandle field in metadata.GetTypeDefinition(type).GetFields())
        {
            FieldDefinition definition = metadata.GetFieldDefinition(field);
            if (fields.Values.ContainsKey(field) || (definition.Attributes & (FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRVA)) != (FieldAttributes.Static | FieldAttributes.InitOnly)) continue;
            try
            {
                if (run.ModelOf(field) is { } value) fields.Values.Add(field, (value, new CilMethod(home, constructor, initializer: StaticInitializer.Whole(field))));
                else if (parts.TryGetValue(field, out (ModelValue Value, CilMethod? Initializer) part)) fields.Values.Add(field, part);
                else fields.Problems.TryAdd(field, Unknown);
            }
            catch (NotModeledException problem)
            {
                if (problem.Construct == ConstructorRun.ReadEarly) fields.Problems[field] = problem.Construct;
                else fields.Problems.TryAdd(field, Unknown);
            }
        }
        return true;
    }

    /// <summary>Whether a <c>static readonly</c> field has <c>StringComparer.OrdinalIgnoreCase</c>, or <c>StringComparer.Ordinal</c>. Both are objects of .NET that nobody can change. Null when it has neither, and when it is not known what it has.</summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    /// <param name="reader">The method that reads it. A part of a static constructor is told nothing: the field may have no value yet.</param>
    public bool? IgnoresCase(CodeAssembly home, FieldDefinitionHandle field, CilMethod reader)
    {
        FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
        if (reader.Initializer is not null || (definition.Attributes & (FieldAttributes.Static | FieldAttributes.InitOnly)) != (FieldAttributes.Static | FieldAttributes.InitOnly)
            || home.Metadata.GetTypeDefinition(definition.GetDeclaringType()).GetGenericParameters().Count > 0 || home.HasAttributeOfDotnet(definition.GetCustomAttributes(), "System.ThreadStaticAttribute")) return null;
        try
        {
            return RunOf(home, definition.GetDeclaringType(), []).IgnoresCase(field) is { } ignoresCase && !MayBeWritten(home, field) ? ignoresCase : null;
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>The numbers that single parts of a constructor calculate, when it is known that all of it ends. A part finds nothing of the other fields but such numbers.</summary>
    private Dictionary<FieldDefinitionHandle, (ModelValue Value, CilMethod? Initializer)> PartsOf(CodeAssembly home, TypeDefinitionHandle type, Func<CilMethod, MethodModel> models)
    {
        TypeFields fields = _types[(home, type)];
        fields.OfParts = [];
        try
        {
            Follow(home, type, fields, models, isKnownToEnd: true);
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            // Those before it are known.
        }
        Dictionary<FieldDefinitionHandle, (ModelValue Value, CilMethod? Initializer)> parts = fields.OfParts;
        fields.OfParts = null;
        fields.Problems.Clear();
        return parts;
    }

    /// <summary>A <c>decimal</c> or <c>BigInteger</c> as a value.</summary>
    public ModelValue ConstantOf(ModelType type, object number) => Constant(_values, type, number);

    /// <summary>Makes the values that stand here.</summary>
    public ModelValues Values => _values;
}
