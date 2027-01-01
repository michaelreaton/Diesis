// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// What <c>ref</c>, <c>in</c> and <c>out</c> refer to and a field, an element or another variable can be one place. That holds for whatever stands there, also for a text and for an object that never changes.
/// </summary>
public sealed class OnePlaceTests
{
    private const string Samples = "Diesis.Samples.";

    /// <summary>Each type, each place where it can stand, and each way to write to the one name and look at the other.</summary>
    [Theory]
    [InlineData("Number", 14)]
    [InlineData("Truth", 14)]
    [InlineData("Text", 14)]
    [InlineData("TextOrNull", 14)]
    [InlineData("Settled", 14)]
    [InlineData("SettledOrNull", 1)]
    [InlineData("Pair", 14)]
    [InlineData("NumberOrNull", 14)]
    [InlineData("Decimal", 14)]
    [InlineData("Large", 14)]
    [InlineData("StructWithOne", 14)]
    [InlineData("Behind", 9)]
    public void One_place_with_two_names_needs_a_condition(string kind, int least)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            CodeAssembly samples = library.Open(path);
            var context = LoadedCopies.New("one-place");
            Assembly running = context.LoadFromAssemblyPath(path);
            CilMethod[] all = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + "PlaceFor" + kind).SelectMany(t => CilMethod.OfType(samples, t))];
            CilMethod[] asked = [.. all.Where(static m => m.Name.Contains("In", StringComparison.Ordinal) && !m.Name.EndsWith("Is", StringComparison.Ordinal))];
            Assert.Equal(33, asked.Length);
            var wrong = new List<string>();
            int conditions = 0;
            foreach (CilMethod method in asked)
            {
                // .NET sees the change when both are one place.
                Assert.Equal(true, CompiledCodeSupport.Loaded(running, all.Single(m => m.Name == method.Name + "Is")).Invoke(null, null));
                try
                {
                    if (CodeModels.ModelOf(method).Apart.Count > 0) conditions++;
                    else wrong.Add($"{method.Display} has a model without a condition");
                }
                catch (NotModeledException)
                {
                }
            }
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
            Assert.True(conditions >= least, $"{conditions} models with a condition");
        }
    }

    [Theory]
    [InlineData("ANumberAndRecords")]
    [InlineData("ATextAndRecords")]
    [InlineData("ARecordAndTexts")]
    [InlineData("InsideARecord")]
    [InlineData("ARecordAndARecord")]
    [InlineData("AKeyOfAMap")]
    [InlineData("OnlyLookedAt")]
    public void Where_no_place_can_have_both_names_there_is_no_condition(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            Assert.Empty(CodeModels.ModelOf(Assert.Single(CodeModels.Find(library.Open(path), Samples + "PlacesApartAnyway." + method))).Apart);
        }
    }

    /// <summary>A type with <c>LayoutKind.Explicit</c> can have two fields of different types in one place. Nobody sees that in the method that is given both.</summary>
    [Fact]
    public void Two_places_of_different_types_need_a_condition()
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            CodeAssembly samples = library.Open(path);
            Assembly running = LoadedCopies.New("two types").LoadFromAssemblyPath(path);
            CilMethod[] all = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + "PlacesOfTwoTypes").SelectMany(t => CilMethod.OfType(samples, t))];
            CilMethod[] asked = [.. all.Where(m => all.Any(other => other.Name == m.Name + "Is"))];
            Assert.Equal(23, asked.Length);
            foreach (CilMethod method in asked)
            {
                // With two places it would be 1, or 4 where the length of a text is counted.
                Assert.Equal(9, CompiledCodeSupport.Loaded(running, all.Single(m => m.Name == method.Name + "Is")).Invoke(null, null));
                Assert.Equal((method.Name, "a and b"), (method.Name, string.Join("; ", CodeModels.ModelOf(method).DifferentPlaces().Select(static p => $"{p.First} and {p.Second}"))));
            }
            // And a method of a struct is given the place of the struct. What names it there does not say that it is one.
            CilMethod turned = samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + "Duo").SelectMany(t => CilMethod.OfType(samples, t)).Single(static m => m.Name == "Turned");
            Assert.Equal(("self", "from"), CodeModels.ModelOf(turned).DifferentPlaces().Single());
        }
    }

    /// <summary>An <c>object</c> with a struct in it is a place of that struct, too, and <c>ref</c> can lead into it.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_place_and_what_an_object_has_in_it_need_a_condition(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        using var library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        Assembly running = LoadedCopies.New("boxes").LoadFromAssemblyPath(path);
        CilMethod[] all = [.. Of("PlacesInABox")], ofTheStruct = [.. Of("Marble")];
        CilMethod[] given = [.. all.Where(static m => m.Name.EndsWith("Is", StringComparison.Ordinal))];
        Assert.Equal(16, given.Length);
        foreach (CilMethod one in given)
        {
            // In the object there is a 1, and the method looks into it after the place was written.
            Assert.Equal((one.Name, 9), (one.Name, CompiledCodeSupport.Loaded(running, one).Invoke(null, null)));
            CilMethod? method = all.SingleOrDefault(m => m.Name + "Is" == one.Name);
            string places = method is null ? "self and other" : "a and b";
            method ??= ofTheStruct.Single(m => m.Name + "Is" == one.Name);
            Assert.Equal((method.Name, places), (method.Name, string.Join("; ", CodeModels.ModelOf(method).DifferentPlaces().Select(static p => $"{p.First} and {p.Second}"))));
        }

        IEnumerable<CilMethod> Of(string type) => samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + type).SelectMany(t => CilMethod.OfType(samples, t));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_place_that_is_in_no_such_object_needs_none(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        using var library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilMethod[] all = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + "PlacesOutsideOfABox").SelectMany(t => CilMethod.OfType(samples, t))];
        Assert.Equal(14, all.Length);
        foreach (CilMethod method in all) Assert.Equal((method.Display, 0), (method.Display, CodeModels.ModelOf(method).Apart.Count));
    }

    [Fact]
    public void Two_places_of_types_that_NET_keeps_apart_need_none()
    {
        string path = CompiledCodeSupport.Samples(true);
        using var library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilMethod[] all = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + "PlacesOfTwoTypesThatAreApart").SelectMany(t => CilMethod.OfType(samples, t))];
        Assert.Equal(10, all.Length);
        foreach (CilMethod method in all) Assert.Equal((method.Display, 0), (method.Display, CodeModels.ModelOf(method).Apart.Count));
    }

    /// <summary>
    /// The one reason why two variables have no byte in common, asked of the .NET that runs this. Each two of the types are laid over each other in every way, and .NET says whether it loads that. One that it loads must be one
    /// of which the translator says that it can be.
    /// </summary>
    [Fact]
    public void What_NET_lays_over_each_other_may_share_bytes()
    {
        string path = CompiledCodeSupport.Samples(true);
        using var library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        // One that can be unloaded would not do: the types that are made below stay.
        Type types = new AssemblyLoadContext("bytes").LoadFromAssemblyPath(path).GetType(Samples + "TypesOfPlaces", throwOnError: true)!;
        TypeDefinitionHandle read = samples.Metadata.TypeDefinitions.Single(t => samples.NameOf(t) == Samples + "TypesOfPlaces");
        (string Name, CilType Code, Type Type, int Size)[] all = [.. samples.Metadata.GetTypeDefinition(read).GetFields().Select(samples.Metadata.GetFieldDefinition).Select(f =>
        {
            string name = samples.Metadata.GetString(f.Name);
            Type type = types.GetField(name)!.FieldType;
            return (name, f.DecodeSignature(samples.Types, CilContext.None), type, (int)typeof(Unsafe).GetMethod(nameof(Unsafe.SizeOf))!.MakeGenericMethod(type).Invoke(null, null)!);
        })];
        AssemblyBuilder unions = AssemblyBuilder.DefineDynamicAssembly(new AssemblyName("unions"), AssemblyBuilderAccess.Run);
        ModuleBuilder made = unions.DefineDynamicModule("unions");
        // The runtime knows this attribute by its name, and there is no class for it. Without it, a type with a field of an internal one of another library is not loaded.
        TypeBuilder ignores = made.DefineType("System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute", TypeAttributes.Public, typeof(Attribute));
        ignores.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(string)]).GetILGenerator().Emit(OpCodes.Ret);
        unions.SetCustomAttribute(new CustomAttributeBuilder(ignores.CreateType().GetConstructors()[0], ["Diesis.Samples"]));
        int together = 0, apart = 0;
        var wrong = new List<string>();
        foreach (var a in all)
        {
            foreach (var b in all)
            {
                if (string.CompareOrdinal(a.Name, b.Name) > 0) continue;
                // Both begin somewhere in the room that the two take one behind the other. What has an object in it has to begin at a multiple of its size, and a number of a byte can be in any other.
                int? at = Enumerable.Range(1 - b.Size, a.Size + b.Size - 1).Cast<int?>().FirstOrDefault(d => IsLoaded(a.Type, 64, b.Type, 64 + d!.Value));
                bool may = library.LoadedTypes.MayShareBytes(a.Code, b.Code);
                Assert.Equal(may, library.LoadedTypes.MayShareBytes(b.Code, a.Code));
                if (at is not null && !may) wrong.Add($"{a.Name} and {b.Name}, {at} bytes behind it");
                if (at is not null) together++;
                if (!may) apart++;
            }
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(together > 650 && apart > 200, $"{together} together, {apart} apart");

        bool IsLoaded(Type first, int at, Type second, int there)
        {
            TypeBuilder type = made.DefineType($"U{made.GetTypes().Length}", TypeAttributes.Public | TypeAttributes.ExplicitLayout | TypeAttributes.Sealed, typeof(ValueType));
            type.DefineField("First", first, FieldAttributes.Public).SetOffset(at);
            type.DefineField("Second", second, FieldAttributes.Public).SetOffset(there);
            try
            {
                return RuntimeHelpers.GetUninitializedObject(type.CreateType()) is not null;
            }
            catch (TypeLoadException)
            {
                return false;
            }
        }
    }
}
