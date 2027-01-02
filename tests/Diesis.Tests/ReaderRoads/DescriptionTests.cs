// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests.ReaderRoads;

/// <summary>
/// The tests of the reader compare declarations by their description. A member that the description leaves out could
/// be read wrongly and no test would say so, so each thing that a declaration is made of is changed here alone.
/// </summary>
public sealed class DescriptionTests
{
    private static string[] Declarations => [.. typeof(ExportedDeclaration).Assembly.GetTypes()
        .Where(static t => t.IsSubclassOf(typeof(ExportedDeclaration))).Select(static t => t.Name).Order(StringComparer.Ordinal)];

    public static TheoryData<string> Kinds => [.. Declarations];

    [Fact]
    public void There_are_six_kinds_of_declarations()
        => Assert.Equal(["ExportedAxiom", "ExportedDefinition", "ExportedInductive", "ExportedOpaque", "ExportedQuot", "ExportedTheorem"], Declarations);

    [Theory]
    [MemberData(nameof(Kinds))]
    public void A_declaration_with_one_thing_changed_is_described_otherwise(string kind)
    {
        var seen = new Dictionary<string, string>();
        foreach ((string change, object? declaration) in Ways(typeof(ExportedDeclaration).Assembly.GetType("Diesis.Load." + kind, throwOnError: true)!))
        {
            string description = ReadResult.Describe(declaration);
            Assert.True(seen.TryAdd(description, change), $"{kind}: [{change}] is described like [{seen.GetValueOrDefault(description)}]: {description}");
        }

        // What it is made of: at least a name, the universe parameters and a type.
        Assert.True(seen.Count > 3, $"{kind} was changed in {seen.Count} ways only");
    }

    /// <summary>A thing of this type, and then things that differ from it in one place each, with what was changed.</summary>
    private static IEnumerable<(string Change, object? Made)> Ways(Type type)
    {
        if (Nullable.GetUnderlyingType(type) is { } inner) return [.. Ways(inner), ("none", null)];
        if (type == typeof(NameId)) return [("", new NameId(3)), ("another name", new NameId(4))];
        if (type == typeof(ExprId)) return [("", new ExprId(8)), ("another term", new ExprId(16))];
        if (type == typeof(bool)) return [("", false), ("the other", true)];
        if (type == typeof(uint)) return [("", 1u), ("another number", 2u)];
        if (type.IsEnum) return Enum.GetValuesAsUnderlyingType(type).Cast<object>().Select((v, i) => (i == 0 ? "" : $"{v}", (object?)Enum.ToObject(type, v)));
        if (type.IsArray)
        {
            Type of = type.GetElementType()!;
            (string Change, object? Made)[] elements = [.. Ways(of)];
            return
            [
                .. elements.Select(e => (e.Change, (object?)Row(of, e.Made))),
                ("one more", Row(of, elements[0].Made, elements[0].Made)),
                ("none", Row(of)),
            ];
        }

        System.Reflection.ConstructorInfo made = type.GetConstructors(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)
            .MaxBy(static c => c.GetParameters().Length)!;
        ParameterInfo[] parameters = made.GetParameters();
        Assert.NotEmpty(parameters);
        object?[] plain = [.. parameters.Select(static p => Ways(p.ParameterType).First().Made)];
        return
        [
            ("", made.Invoke(plain)),
            .. parameters.SelectMany((p, at) => Ways(p.ParameterType).Skip(1).Select(way
                => ($"{p.Name} {way.Change}", (object?)made.Invoke([.. plain.Select((given, i) => i == at ? way.Made : given)])))),
        ];
    }

    private static Array Row(Type of, params object?[] elements)
    {
        var row = Array.CreateInstance(of, elements.Length);
        for (int i = 0; i < elements.Length; i++) row.SetValue(elements[i], i);
        return row;
    }
}
