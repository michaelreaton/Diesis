// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Behind some types there can be no object of a class that the assembly does not have. A model then asks for these, and for no other one.</summary>
public sealed class ClosedFamilyTests : IDisposable
{
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(ClosedFamilies).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    /// <param name="type">The type. <c>?</c> stands for any class as its type argument.</param>
    /// <param name="classes">All classes. <c>?</c> when there can be others.</param>
    [Theory]
    [InlineData("Step", "Down, Left, Up")]
    [InlineData("Aside", "Left")]
    [InlineData("IPart", "Bolt, Wheel")]
    [InlineData("Alone", "Alone")]
    [InlineData("Shape", "Shape.Circle, Shape.Square")]
    [InlineData("Tree", "?")]
    [InlineData("IHidden", "?")]
    [InlineData("IHiddenOfAbstract", "?")]
    [InlineData("IOnlySealed", "ShownSealed")]
    [InlineData("Chain`1 int", "Link<int>, NumberLink")]
    [InlineData("Chain`1 string", "Link<string>, TextLink")]
    [InlineData("Chain`1 ?", "Link<!T>, TextLink")]
    [InlineData("Row`1 int", "?")]
    [InlineData("ITakes`1 string", "?")]
    [InlineData("IForFriends", "?")]
    [InlineData("Holder.ForFamily", "?")]
    [InlineData("IOfAnotherProgram", "?")]
    [InlineData("ITakenOn", "?")]
    public void Only_a_type_below_which_nobody_else_can_have_a_class_has_all_of_them(string type, string classes)
    {
        string[] parts = type.Split(' ');
        CodeAssembly assembly = _library.Open(typeof(ClosedFamilies).Assembly.Location);
        CilType found = TypeOf(assembly, parts[0]);
        if (parts.Length > 1) found = assembly.Types.GetGenericInstantiation(found, [parts[1] == "?" ? new CilType(CilTypeKind.AnyClass, AnyClass.Mark + "T") : assembly.Types.GetPrimitiveType(parts[1] == "int" ? PrimitiveTypeCode.Int32 : PrimitiveTypeCode.String)]);
        string here = typeof(ClosedFamilies).FullName + ".";
        Assert.Equal(classes, ClassesBelow.AllBehind(found) is { } all ? string.Join(", ", all.Select(c => c.Text.Replace(here, "", StringComparison.Ordinal))) : "?");
    }

    private static CilType TypeOf(CodeAssembly assembly, string name)
    {
        Type declared = name.Split('.').Aggregate(typeof(ClosedFamilies), static (around, part) => around.GetNestedType(part, BindingFlags.Public | BindingFlags.NonPublic)!);
        return CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, (TypeDefinitionHandle)MetadataTokens.EntityHandle(declared.MetadataToken), (byte)SignatureTypeKind.Class));
    }

    public static TheoryData<string> Names => [.. typeof(ClosedFamilies.Calls).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Select(static m => m.Name)];

    /// <summary>Nothing says what stands in an element of an array, and still nothing is unknown.</summary>
    [Theory, MemberData(nameof(Names))]
    public void A_call_on_an_object_behind_such_a_type_has_an_exact_model(string name)
    {
        MethodInfo method = typeof(ClosedFamilies.Calls).GetMethod(name)!;
        CilMethod compiled = new(_library.Open(typeof(ClosedFamilies).Assembly.Location), (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken));
        Assert.Empty(CodeModels.InMemoryWithCallees(compiled).SelectMany(static g => g).SelectMany(static m => CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(m))).Select(static c => c.Unknown).OfType<string>());
        var runs = new MemoryRuns(_library, typeof(ClosedFamilies).Assembly);
        var call = new RealCall(method);
        foreach (object?[] given in InputsFor(method))
        {
            (MemoryRunOutcome outcome, string about) = runs.Compare(CodeModels.InMemoryOf(compiled), call, given);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}({string.Join(", ", given)}): {outcome}: {about}");
        }
    }

    private static object?[][] InputsFor(MethodInfo method)
    {
        int[] numbers = [0, 1, 2, 3, -5, int.MaxValue];
        return method.GetParameters().Length == 1 ? [.. numbers.Select(static n => new object?[] { n })] : [.. numbers.SelectMany(a => numbers.Select(b => new object?[] { a, b }))];
    }

    /// <summary>A class can be below a type without anybody seeing it, when something above it stands in an assembly that is not there.</summary>
    [Fact]
    public void Where_an_assembly_is_missing_there_can_be_more_classes()
    {
        string folder = Directory.CreateTempSubdirectory().FullName, net = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        try
        {
            foreach (string file in new[] { typeof(ClosedFamilies).Assembly.Location, Path.Combine(net, "System.Runtime.dll"), typeof(object).Assembly.Location }) File.Copy(file, Path.Combine(folder, Path.GetFileName(file)));
            using CodeLibrary library = CodeLibrary.Beside(Path.Combine(folder, Path.GetFileName(typeof(ClosedFamilies).Assembly.Location)), folder);
            CodeAssembly assembly = library.Open(Path.Combine(folder, Path.GetFileName(typeof(ClosedFamilies).Assembly.Location)));
            Assert.Null(ClassesBelow.AllBehind(TypeOf(assembly, "Step")));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>This one makes classes while the program runs, and nobody can tell from what they are derived.</summary>
    [Fact]
    public void An_assembly_that_makes_classes_has_no_such_type()
    {
        CodeAssembly assembly = _library.Load("System.Linq.Expressions");
        foreach (TypeDefinitionHandle type in assembly.Metadata.TypeDefinitions.Where(t => assembly.Metadata.GetTypeDefinition(t).GetGenericParameters().Count == 0))
            Assert.Null(ClassesBelow.AllBehind(CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, type, (byte)SignatureTypeKind.Class))));
    }
}
