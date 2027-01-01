// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>How a person names a generic method: for every class at once, or with the types that are to stand there.</summary>
public sealed class MethodNameTests : IDisposable
{
    private const string Samples = "Diesis.Proving.Tests.AnyClassSamples", Structs = "Diesis.Proving.Tests.AnyStructSamples";

    private static readonly string s_file = typeof(AnyClassSamples).Assembly.Location;

    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-names-").FullName;

    public void Dispose() => Directory.Delete(_folder, recursive: true);

    /// <summary>What stands for the type parameters of the methods that a name is for. Nothing stands there when the name has no types, and a mark is before one that is any class.</summary>
    private static string[] TypesOf(string name)
    {
        using CodeLibrary library = CodeLibrary.Beside(s_file, Path.GetDirectoryName(typeof(object).Assembly.Location));
        return [.. CodeModels.Find(library.Open(s_file), name).Select(TypesOf)];
    }

    private static string TypesOf(CilMethod method) => $"{method.Name}: {string.Join(", ", method.Context.OfType.Concat(method.TypeArguments).Select(static t => t.Text))}";

    [Theory]
    [InlineData(Samples + ".Same", "Same: ")]
    [InlineData(Samples + ".Same<>", "Same: !T")]
    [InlineData(Samples + ".Same<T>", "Same: !T")]
    [InlineData(Samples + ".Same<string>", "Same: string")]
    [InlineData(Samples + ".Same<string?>", "Same: string")]
    [InlineData(Samples + ".Same<int>", "Same: int")]
    [InlineData(Samples + ".Same<int>(int)", "Same: int")]
    [InlineData(Samples + ".Same<System.Int32>", "Same: int")]
    [InlineData(Samples + ".Same<int?>", "Same: System.Nullable<int>")]
    [InlineData(Samples + ".Same<decimal[][]>", "Same: System.Decimal[][]")]
    [InlineData(Samples + ".Same<(int, string?)>", "Same: System.ValueTuple<int, string>")]
    [InlineData(Samples + ".Same<System.Collections.Generic.Dictionary<string, (int, int)[]>>", "Same: System.Collections.Generic.Dictionary<string, System.ValueTuple<int, int>[]>")]
    [InlineData(Samples + ".Same<System.Collections.Generic.List<int>.Enumerator>", "Same: System.Collections.Generic.List.Enumerator<int>")]
    [InlineData(Samples + ".Same<" + Samples + ".Box<" + Samples + ".Small>>", "Same: " + Samples + ".Box<" + Samples + ".Small>")]
    [InlineData(Samples + ".CompareWith<" + Samples + ".BelowOrdered>", "CompareWith: " + Samples + ".BelowOrdered")]
    [InlineData(Samples + ".AreOne<T, string>", "AreOne: !T, string")]
    [InlineData(Samples + ".AreOne<, TOther>", "AreOne: !T, !TOther")]
    [InlineData(Samples + ".Box<int>.Has", "Has: int")]
    [InlineData(Samples + ".Box<T>.Has", "Has: !T")]
    [InlineData(Samples + ".Box`1.Has", "Has: ")]
    [InlineData(Structs + ".Cache<string, " + Samples + ".Box<string>, " + Structs + ".Policy<string>>.KeyAgain", "KeyAgain: string, " + Samples + ".Box<string>, " + Structs + ".Policy<string>")]
    [InlineData(Structs + ".OrNothing<System.Guid>", "OrNothing: System.Guid")]
    public void A_name_says_what_stands_for_a_type_parameter(string name, string types) => Assert.Equal([types], TypesOf(name));

    [Fact]
    public void A_whole_type_has_the_same_types_in_each_of_its_methods()
    {
        string[] all = TypesOf(Samples + ".Box<int>");
        Assert.True(all.Length > 3);
        Assert.All(all, static one => Assert.EndsWith(": int", one, StringComparison.Ordinal));
        Assert.Equal(all.Select(static one => one.Replace(": int", ": !T", StringComparison.Ordinal)), TypesOf(Samples + ".Box<T>"));
    }

    [Theory]
    [InlineData(Samples + ".Same<Small>", "the type Small, which is not there (its name needs the namespace),")]
    [InlineData(Samples + ".Same<System.Collections.Generic.List>", "the type System.Collections.Generic.List, which is not there (its name needs the namespace),")]
    [InlineData(Samples + ".Same<System.Collections.Generic.List<int, int>>", "the type System.Collections.Generic.List<int, int>, which is not there (its name needs the namespace),")]
    [InlineData(Samples + ".Same<int", "a name with a bracket that is not closed")]
    [InlineData(Samples + ".CompareWith<object>", "<object>, which .NET does not let stand")]
    [InlineData(Structs + ".OrNothing<string>", "<string>, which .NET does not let stand")]
    [InlineData(Structs + ".OrNothing<int?>", "<int?>, which .NET does not let stand")]
    [InlineData(Structs + ".OrNothing<T>", "the type parameter T, for which only a struct can stand (name one in its place, as in <int>),")]
    [InlineData(Structs + ".OrNothing<>", "the type parameter T, for which only a struct can stand (name one in its place, as in <int>),")]
    [InlineData(Structs + ".Second<,>", "the type parameter TValue, for which only a struct can stand (name one in its place, as in <T, int>),")]
    [InlineData(Structs + ".Join<,>", "the type parameter TJoins, for which only a struct can stand (name one in its place, as in <Diesis.Proving.Tests.AnyStructSamples.Sum, int>),")]
    [InlineData(Structs + ".Twice<,>.Join", "the type parameter TJoins, for which only a struct can stand (name one in its place, as in <int, Diesis.Proving.Tests.AnyStructSamples.Sum>.Join),")]
    [InlineData(Structs + ".Cache<,,>.Other<>", "the type parameter TPolicy, for which only a struct can stand (name one in its place),")]
    [InlineData("Diesis.Proving.Tests.NoStructSamples.OfNobody<>", "the type parameter T, for which only a struct can stand (name one in its place, as in <struct>),")]
    public void What_cannot_stand_there_is_refused_by_name(string name, string construct)
        => Assert.Equal(construct, Assert.Throws<NotModeledException>(() => TypesOf(name)).Construct);

    [Theory]
    [InlineData(Samples + ".Same<int, int>")]
    [InlineData(Samples + ".Box<int, int>.Has")]
    [InlineData(Samples + ".Same<int>(string)")]
    [InlineData(Samples + ".Small<int>")]
    public void With_another_number_of_types_there_is_no_such_method(string name) => Assert.Empty(TypesOf(name));

    // ---- claims -----------------------------------------------------------------------------------

    /// <summary>A theorem about every class says something about each, and nothing about a struct.</summary>
    [Theory]
    [InlineData(".Same<T>", ".Same<string>", true)]
    [InlineData(".Same<T>", ".Same<int[]>", true)]
    [InlineData(".Same<T>", ".Same<int>", false)]
    [InlineData(".Same<T>", ".Same<int?>", false)]
    [InlineData(".Same<T>", ".Same<T>", false)]
    [InlineData(".Same<string>", ".Same<string>", false)]
    [InlineData(".Same<T>", ".OrElse<string>", false)]
    [InlineData(".Box<T>.Has", ".Box<System.Version>.Has", true)]
    [InlineData(".AreOne<T, TOther>", ".AreOne<string, object>", true)]
    [InlineData(".AreOne<T, string>", ".AreOne<object, string>", true)]
    [InlineData(".AreOne<T, string>", ".AreOne<object, object>", false)]
    [InlineData(".AreOne<T, int>", ".AreOne<object, int>", true)]
    [InlineData(".AreOne<T, int>", ".AreOne<int, int>", false)]
    public void A_theorem_about_every_class_takes_the_place_of_a_test_with_one(string proved, string used, bool covers)
    {
        using CodeLibrary library = CodeLibrary.Beside(s_file, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CodeAssembly assembly = library.Open(s_file);
        CilMethod many = Assert.Single(CodeModels.Find(assembly, Samples + proved)), one = Assert.Single(CodeModels.Find(assembly, Samples + used));
        // What is one and the same method needs no such question.
        Assert.Equal(covers || many.Equals(one), ReplacedTest.UseOf(one).Is(ReplacedTest.UseOf(many)));
    }

    /// <summary>C# can name a method only with types. This is the one for every class that a claim then looks for.</summary>
    [Theory]
    [InlineData(".Same<string>", "Same: !T")]
    [InlineData(".Box<System.Version>.Has", "Has: !T")]
    [InlineData(".AreOne<object, int>", "AreOne: !T, int")]
    [InlineData(".Same<int>", null)]
    [InlineData(".Same<T>", null)]
    public void For_a_method_with_classes_there_is_one_for_every_class(string used, string? types)
    {
        using CodeLibrary library = CodeLibrary.Beside(s_file, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CilMethod? found = AnyClass.InPlaceOfClasses(Assert.Single(CodeModels.Find(library.Open(s_file), Samples + used)));
        Assert.Equal(types, found is null ? null : TypesOf(found));
    }

    /// <summary>A statement has only the names of its models, and each has to lead to its method again.</summary>
    [Fact]
    public void The_name_of_a_model_for_every_class_leads_to_its_method()
    {
        using CodeLibrary library = CodeLibrary.Beside(s_file, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CodeAssembly assembly = library.Open(s_file);
        CilMethod[] all = [.. CodeModels.Find(assembly, Samples).Concat(CodeModels.Find(assembly, Samples + ".Box<T>")).Concat(CodeModels.Find(assembly, Samples + ".Shelf<T>")).Where(static m => m.IsOpen || AnyClass.IsIn(m)).Select(MethodName.ForAnyClass)];
        Assert.True(all.Length > 50);
        Assert.All(all, method => Assert.Equal(method, Assert.Single(LeanNames.MethodsForAnyClass(assembly, LeanNames.Of(method)))));
        Assert.Empty(LeanNames.MethodsForAnyClass(assembly, $"Compiled.{Samples}.Same_of_any_U"));
    }

    [Theory]
    [InlineData("Compiled.Shop.Box_of_any_T.Has.inMemory", "Shop.Box<T>.Has")]
    [InlineData("Compiled.Shop.Box_of_any_T.Has.inMemory.when", "Shop.Box<T>.Has")]
    [InlineData("Compiled.Shop.Cache_of_any_TKey_any_TItem.Get_of_any_T.inMemory", "Shop.Cache<TKey, TItem>.Get<T>")]
    [InlineData("Compiled.Shop.Sorter.Sort_of_any_T.inMemory", "Shop.Sorter.Sort<T>")]
    public void A_printed_test_names_the_method_as_a_claim_takes_it(string model, string name) => Assert.Equal(name, ClaimsCommand.NameForAnyClass(model));

    /// <summary>That another thread may take part is asked by a method that is called, and the caller has nothing of that kind itself.</summary>
    [Fact]
    public void A_model_asks_for_what_the_models_below_it_ask_for()
    {
        using CodeLibrary library = CodeLibrary.Beside(s_file, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CilMethod method = Assert.Single(CodeModels.Find(library.Open(s_file), Samples + ".PlaceOf<T>"));
        MethodModel model = CodeModels.InMemoryOf(method);
        Assert.False(model.HasConditions);
        Assert.True(CodeModels.WithConditionsOf(model).HasConditions);
        Assert.EndsWith(LeanNames.InMemory + LeanNames.When, new CodeModels().AddInMemory(method), StringComparison.Ordinal);
    }

    // ---- the command ------------------------------------------------------------------------------

    private (int Exit, string Error) Model(params string[] names)
    {
        var error = new StringWriter();
        int exit = ConsoleOfTest.Run(() => ModelCommand.Run([s_file, .. names, "--out", _folder], static (_, run) => run()), error, both: false);
        return (exit, error.ToString());
    }

    private string Models => File.ReadAllText(Path.Combine(_folder, "Compiled.lean"));

    /// <summary>The names of the models that have one of the samples in their name, without their conditions.</summary>
    private string[] Written => [.. Models.Split('\n').Where(static l => l.StartsWith("def Compiled." + Samples, StringComparison.Ordinal)).Select(static l => l[("def Compiled." + Samples).Length..].Split(' ')[0]).Where(static n => !n.EndsWith(".when", StringComparison.Ordinal))];

    /// <summary>What is said about every class is said of a memory. A model for one type is of the usual kind, as long as nobody asks for the other one.</summary>
    [Theory]
    [InlineData(".Same", ".Same_of_any_T.inMemory")]
    [InlineData(".Same<T>", ".Same_of_any_T.inMemory")]
    [InlineData(".Same<int>", ".Same_of_int")]
    [InlineData(".Same<int>.inMemory", ".Same_of_int.inMemory")]
    public void The_command_makes_the_kind_of_model_that_a_name_asks_for(string name, string model)
    {
        Assert.Equal((CheckExport.ExitAccepted, ""), Model(Samples + name));
        Assert.Equal([model], Written);
    }

    /// <summary>.NET lets this struct stand there for one class only. So a model for every class says nothing about its methods.</summary>
    [Fact]
    public void Where_a_struct_fits_only_some_classes_the_model_calls_none_of_its_methods()
    {
        Assert.Equal((CheckExport.ExitAccepted, ""), Model(Structs + ".Cache<TKey, TItem, " + Structs + ".Policy<string>>.KeyAgain"));
        Assert.Contains("on, because of a call of Make through an interface\" (TKey, TItem, key, key)", Models, StringComparison.Ordinal);
        Assert.DoesNotContain("Policy_of_string.Make", Models, StringComparison.Ordinal);
    }

    /// <summary>A person names one method, and writes the folder again later without a word about types or kinds.</summary>
    [Fact]
    public void The_folder_keeps_the_types_and_the_kind()
    {
        Assert.Equal((CheckExport.ExitAccepted, ""), Model(Samples + ".Same<(int, string)>.inMemory"));
        Assert.Equal((CheckExport.ExitAccepted, ""), Model(Samples + ".Same<int>"));
        Assert.Equal((CheckExport.ExitAccepted, ""), Model(Samples + ".Same"));
        string all = Models;
        Assert.Equal(3, Written.Length);
        Assert.Equal((CheckExport.ExitAccepted, ""), Model());
        Assert.Equal(all, Models);
    }

    /// <summary>Of a type, all is modeled that can be, and each method for which the types do not fit is told.</summary>
    [Fact]
    public void A_name_that_fits_nothing_is_said_and_writes_nothing()
    {
        (int exit, string error) = Model(Structs + ".OrNothing");
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("the type parameter T, for which only a struct can stand (name one in its place, as in <int>),", error, StringComparison.Ordinal);
        Assert.False(File.Exists(Path.Combine(_folder, "Compiled.lean")));
    }

    [Fact]
    public void The_start_of_a_proof_about_every_class_says_what_the_names_are()
    {
        Assert.Equal((CheckExport.ExitAccepted, ""), Model(Samples + ".Same", "--start", "Start.lean"));
        string text = File.ReadAllText(Path.Combine(_folder, "Start.lean"));
        Assert.Contains($"\ntheorem {Samples}.Same_of_any_T.inMemory_is_right (m : Dotnet.Memory) (_T : String) (one : BitVec 64) :\n    (Compiled.{Samples}.Same_of_any_T.inMemory m _T one).gives fun r m' => sorry := by\n", text, StringComparison.Ordinal);
        Assert.Contains("`T`: the name of a class, as \"string\" or \"Shop.Order[]\". What is proved holds for each class that .NET lets stand there.", text, StringComparison.Ordinal);
    }
}
