// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Security;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// A generic method has one model for every class. It runs beside the method for many of them: classes that nothing can be derived from, a <c>string</c>, arrays of which the elements are of a class below, delegates, interfaces, generic
/// classes, those that say themselves what is equal, and some that are only written while the test runs.
/// </summary>
public sealed class AnyClassTests(MadeUpClasses madeUp) : IClassFixture<MadeUpClasses>
{
    /// <summary>For so many choices of classes a method runs at most, and with so many inputs for each.</summary>
    private const int MostChoices = 40, Inputs = 6;

    private static readonly Type[] s_classes =
    [
        typeof(string), typeof(object), typeof(int[]), typeof(string[]), typeof(object[]), typeof(List<int>), typeof(List<string>), typeof(IComparable), typeof(IEnumerable<string>), typeof(Func<int>), typeof(Version),
        typeof(Exception), typeof(ArgumentException), typeof(ArgumentNullException), typeof(InvalidOperationException),
        typeof(AnyClassSamples.IThing), typeof(AnyClassSamples.Small), typeof(AnyClassSamples.Large), typeof(AnyClassSamples.Ordered), typeof(AnyClassSamples.BelowOrdered), typeof(AnyClassSamples.Equal),
        typeof(AnyClassSamples.SaysTwoThings), typeof(AnyClassSamples.BelowSaysTwoThings), typeof(AnyClassSamples.EqualAsObject), typeof(AnyClassSamples.MadeHere), typeof(AnyClassSamples.CountsItself), typeof(AnyClassSamples.Restless), typeof(AnyClassSamples.Forgetful), typeof(AnyClassSamples.TwoBoxes), typeof(AnyClassSamples.TextBox), typeof(AnyClassSamples.Box<string>),
        typeof(AnyClassSamples.MarkedTwice<string>), typeof(AnyClassSamples.MarkedTwice<object>),
    ];

    /// <summary>The types that inputs are made of.</summary>
    private static readonly Type[] s_samples = [.. typeof(AnyClassSamples).Assembly.GetTypes().Where(static t => t.FullName!.StartsWith(typeof(AnyClassSamples).FullName!, StringComparison.Ordinal))];

    private readonly Assembly _loaded = typeof(AnyClassSamples).Assembly;
    private readonly CodeLibrary _library = madeUp.Library;

    public static TheoryData<string> Names => [.. MethodsOf(typeof(AnyClassSamples)).Select(NameOf)];

    public static TheoryData<string> NamesForStructs => [.. MethodsOf(typeof(AnyStructSamples)).Concat(MethodsOf(typeof(NoStructSamples))).Select(NameOf)];

    private static string NameOf(MethodBase method) => method.DeclaringType!.IsNested ? $"{method.DeclaringType.Name}.{method.Name}" : method.Name;

    private static IEnumerable<MethodBase> MethodsOf(Type samples)
        => samples.GetNestedTypes().Where(static t => t is { IsInterface: false, IsGenericType: true }).Prepend(samples)
            .SelectMany(static t => t.GetMembers(BindingFlags.Static | BindingFlags.Instance | BindingFlags.Public | BindingFlags.DeclaredOnly)).OfType<MethodBase>().Where(static m => m.ContainsGenericParameters);

    [Theory, MemberData(nameof(Names))]
    public void A_model_for_any_class_does_what_the_method_does_for_each_class(string name)
    {
        MethodBase method = MethodsOf(typeof(AnyClassSamples)).Single(m => NameOf(m) == name);
        CilMethod declared = Declared(method);
        MethodModel model = ModelOf(AnyClass.Of(declared, new CilType?[AnyClass.ParametersIn(declared).Count()]));
        (int same, int classes, List<string> lost) = (0, 0, []);
        foreach (Type[] types in ChoicesFor(method))
        {
            (int sameHere, List<string> lostHere) = RunFor(model, method, types);
            same += sameHere;
            lost.AddRange(lostHere);
            if (sameHere > 0) classes++;
        }
        // With one class, a model for that class would do.
        Assert.True(classes > 1, $"{classes} choices of classes could be compared");
        // Also where an array of a class below stands for one of its base class, and .NET looks at what is stored.
        Assert.True(lost.Count == 0, $"the same {same} times, and lost {lost.Count} times:\n{string.Join('\n', lost)}");
    }

    [Theory, MemberData(nameof(NamesForStructs))]
    public void A_struct_has_a_model_of_its_own(string name)
    {
        MethodBase method = MethodsOf(typeof(AnyStructSamples)).Concat(MethodsOf(typeof(NoStructSamples))).Single(m => NameOf(m) == name);
        IReadOnlyList<CilMethod> choices = TypeChoices.Of(Declared(method));
        Assert.NotEmpty(choices);
        StandInCode.Load(_library, _loaded.GetName().Name!);
        foreach (CilMethod chosen in choices)
        {
            MethodModel model = ModelOf(chosen);
            IReadOnlyList<CilType> open = AnyClass.ParametersOf(chosen);
            int same = 0;
            foreach (Type one in open.Count == 0 ? [typeof(object)] : (Type[])[typeof(string), typeof(object), typeof(int[]), typeof(AnyClassSamples.Small), .. madeUp.Types])
            {
                var world = new RealMemory(_library, _loaded);
                Type[] types = [.. chosen.Context.OfType.Concat(chosen.TypeArguments).Select(t => world.TypeFor(t, [.. open.Select(static o => o.Text)], [.. open.Select(_ => _library.NameOf(world.TypeOf(one))!)]))];
                same += RunFor(model, method, types, [.. open.Select(_ => one)]).Same;
            }
            Assert.True(same > 0, $"{chosen.Display} could not be compared");
        }
    }

    [Theory]
    [InlineData("Same", "!T")]
    [InlineData("AreOne", "!T, !TOther")]
    [InlineData("OrNothing", "bool; byte; char; int; long; double; System.Guid; System.DateTime; System.DayOfWeek; System.ValueTuple<int, int>")]
    [InlineData("CornersOf", "Triangle; Named<!T>")]
    [InlineData("Cache`3.KeyAgain", "!TKey, Box<!TKey>, Policy<!TKey>")]
    [InlineData("Cache`3.Other", "!TKey, Box<!TKey>, Policy<!TKey>, !TOther")]
    [InlineData("Ring`1.Free", "Triangle")]
    [InlineData("TwiceBy", "Work, int; Work, long")]
    [InlineData("Join", "Sum, int; FirstText, string; FirstBox<!TJoins>, Box<!TJoins>; LastOfClass<!TJoins>, !TJoins; Twice<int, Sum>, int; Twice<string, FirstText>, string; Twice<Box<!TJoins>, FirstBox<!TJoins>>, Box<!TJoins>; Twice<!TJoins, LastOfClass<!TJoins>>, !TJoins")]
    [InlineData("OfNobody", "SomeStruct.INobody")]
    [InlineData("For", "SomeStruct.IAction")]
    [InlineData("SumOf", "SomeStruct.IAdds_of_itself")]
    [InlineData("GivenBy", "SomeStruct.IPasses<!TPasses>, !TPasses")]
    [InlineData("LengthOf", "SomeStruct.IPasses_of_int")]
    [InlineData("MadeBy", "SomeStruct.IMakes_of_SomeStruct_Diesis_Proving_Tests_NoStructSamples_IAsked, SomeStruct.IAsked")]
    [InlineData("Runner`1.Run", "SomeStruct.IAction")]
    [InlineData("Second", "!T, bool; !T, byte; !T, char; !T, int; !T, long; !T, double; !T, System.Guid; !T, System.DateTime; !T, System.DayOfWeek; !T, System.ValueTuple<int, int>")]
    public void A_generic_method_has_a_model_for_every_class_or_for_the_structs_that_its_assembly_uses(string name, string choices) => Assert.Equal(choices, Short(ChoicesOf(name)));

    /// <summary>The code with a method often has none of the structs for it, and the library with the interface has some.</summary>
    [Fact]
    public void Structs_are_also_looked_for_where_the_interface_is_declared()
    {
        CodeAssembly made = _library.Open(madeUp.File);
        CilMethod method = made.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(made, t)).Single(static m => m.Name == MadeUpClasses.ForJoining);
        Assert.Equal("Sum; Twice<int, Sum>", Short(ChoicesOf(method)));
    }

    private static string Short(string choices) => choices.Replace("Diesis.Proving.Tests.AnyClassSamples.", "", StringComparison.Ordinal).Replace("Diesis.Proving.Tests.AnyStructSamples.", "", StringComparison.Ordinal).Replace("Diesis.Proving.Tests.NoStructSamples.", "", StringComparison.Ordinal);

    [Theory]
    [InlineData(nameof(AnyStructSamples.IsNamed))]
    [InlineData(nameof(AnyStructSamples.AreEqualEnums))]
    public void Where_only_an_enum_can_stand_no_other_struct_is_chosen(string name)
    {
        string[] chosen = ChoicesOf(name).Split("; ");
        Assert.Equal("System.DayOfWeek", chosen[0]);
        // The others are those of this assembly. A model writes a point before the name of a type that stands in another one.
        ILookup<string, Type> types = _loaded.GetTypes().ToLookup(static t => t.FullName!.Replace('+', '.'), StringComparer.Ordinal);
        Assert.All(chosen[1..], one => Assert.True(types[one].Single().IsEnum));
    }

    private string ChoicesOf(string name)
    {
        return ChoicesOf(Declared(MethodsOf(typeof(AnyStructSamples)).Concat(MethodsOf(typeof(AnyClassSamples))).Concat(MethodsOf(typeof(NoStructSamples))).First(m => NameOf(m) == name)));
    }

    private static string ChoicesOf(CilMethod method) => string.Join("; ", TypeChoices.Of(method).Select(static c => string.Join(", ", c.Context.OfType.Concat(c.TypeArguments).Select(static t => t.Text))));

    [Fact]
    public void The_classes_that_an_assembly_itself_puts_in_are_no_choices_of_their_own()
    {
        // `SizeOfThing` is one for every class, and its assembly never uses it. `CornersOf` is used with two structs.
        IReadOnlyList<CilMethod> all = TypeChoices.Of(Declared(MethodsOf(typeof(AnyClassSamples)).First(static m => m.Name == nameof(AnyClassSamples.SizeOfThing))), withOwnStructs: true);
        Assert.Equal("!T", Assert.Single(Assert.Single(all).TypeArguments).Text);
    }

    /// <summary>A struct that somebody writes can do anything in the methods that the interfaces ask for, and in those that it has anyway. In a box it has the same ones.</summary>
    [Theory]
    [InlineData("For", "void SomeStruct.{0}IAction.{0}IAction.Invoke(int)")]
    [InlineData("TextOf", "string SomeStruct.{0}IAction.ToString()")]
    [InlineData("IsSame", "bool SomeStruct.{0}IAction.Equals(object)", "int SomeStruct.{0}IAction.GetHashCode()")]
    [InlineData("ThroughAnObject", "void SomeStruct.{0}IAction.{0}IAction.Invoke(int)")]
    [InlineData("BothNothings", "int SomeStruct.{0}IAsked.{0}IAsked.Nothing()", "int SomeStruct.{0}IAsked.{1}INobody.Nothing()")]
    [InlineData("TwiceAndAt", "int SomeStruct.{0}IAsked.{0}IAsked.Twice()", "int SomeStruct.{0}IAsked.{0}IAsked.get_At()", "void SomeStruct.{0}IAsked.{0}IAsked.set_At(int)")]
    [InlineData("HasOnly")]
    [InlineData("CountIn")]
    public void Nobody_knows_what_a_struct_does_that_nobody_has_written(string name, params string[] calls)
    {
        CilMethod method = Assert.Single(TypeChoices.Of(Declared(MethodsOf(typeof(NoStructSamples)).Single(m => NameOf(m) == name))));
        IEnumerable<string> unknown = CodeModels.InMemoryWithCallees(method).SelectMany(static g => g).SelectMany(m => CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(m))).Select(static c => c.Unknown).OfType<string>();
        string here = typeof(NoStructSamples).FullName + ".", there = typeof(AnyStructSamples).FullName + ".";
        Assert.Equal(calls.Select(c => c.Replace("{0}", here, StringComparison.Ordinal).Replace("{1}", there, StringComparison.Ordinal)).Order(StringComparer.Ordinal), unknown.Distinct().Order(StringComparer.Ordinal));
    }

    [Fact]
    public void A_model_says_which_structs_it_is_about()
    {
        var models = new CodeModels();
        models.AddInMemory(Assert.Single(TypeChoices.Of(Declared(MethodsOf(typeof(NoStructSamples)).Single(static m => m.Name == nameof(NoStructSamples.GivenBy))))));
        Assert.Contains("in a memory, for any class `TPasses`, where `SomeStruct.Diesis.Proving.Tests.NoStructSamples.IPasses<TPasses>` is any struct without a field that has the interfaces in its name and no others -/", models.Write(), StringComparison.Ordinal);
    }

    /// <summary>Lean goes down a chain of <c>else if</c> by one call for each, and it gives up when nobody allows more of them than it does itself.</summary>
    [Theory]
    [InlineData(40, "/-- A chain")]
    [InlineData(200, "set_option maxRecDepth 4000 in")]
    public void A_long_chain_of_choices_may_go_deep_in_Lean(int length, string first)
    {
        LeanTerm number = LeanTerm.Const("Nat"), chain = LeanSyntax.Nat(0);
        for (int i = 0; i < length; i++) chain = LeanSyntax.If(number, LeanTerm.Const("Bool.true"), LeanSyntax.Nat(i), chain);
        string[] lines = new LeanDefinition("Chain", "A chain", [], number, chain).Write().Split('\n');
        Assert.StartsWith(first, lines[0], StringComparison.Ordinal);
        Assert.DoesNotContain(lines, static l => l.StartsWith("    ", StringComparison.Ordinal));
    }

    /// <summary>Others keep the text of a model without a memory beside their proofs, so a new version of Diesis writes the same one.</summary>
    [Fact]
    public void Only_a_model_with_one_memory_says_how_deep_Lean_may_go()
    {
        string tests = typeof(AnyClassTests).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(tests, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CilMethod method = Declared(library.Open(tests), typeof(AnyClassTests).GetMethod(nameof(Chosen), BindingFlags.Static | BindingFlags.NonPublic)!);
        CodeModels without = new(), within = new();
        without.Add(method);
        within.AddInMemory(method);
        Assert.Contains("else if x = 69#32", without.Write(), StringComparison.Ordinal);
        Assert.DoesNotContain("maxRecDepth", without.Write(), StringComparison.Ordinal);
        Assert.Contains("set_option maxRecDepth 2000 in", within.Write(), StringComparison.Ordinal);
    }

    private static int Chosen(int x) =>
        (x == 0) ? 3 : (x == 1) ? 10 : (x == 2) ? 6 : (x == 3) ? 2 : (x == 4) ? 9 : (x == 5) ? 5 : (x == 6) ? 1 : (x == 7) ? 8 : (x == 8) ? 4 : (x == 9) ? 0 :
        (x == 10) ? 7 : (x == 11) ? 3 : (x == 12) ? 10 : (x == 13) ? 6 : (x == 14) ? 2 : (x == 15) ? 9 : (x == 16) ? 5 : (x == 17) ? 1 : (x == 18) ? 8 : (x == 19) ? 4 :
        (x == 20) ? 0 : (x == 21) ? 7 : (x == 22) ? 3 : (x == 23) ? 10 : (x == 24) ? 6 : (x == 25) ? 2 : (x == 26) ? 9 : (x == 27) ? 5 : (x == 28) ? 1 : (x == 29) ? 8 :
        (x == 30) ? 4 : (x == 31) ? 0 : (x == 32) ? 7 : (x == 33) ? 3 : (x == 34) ? 10 : (x == 35) ? 6 : (x == 36) ? 2 : (x == 37) ? 9 : (x == 38) ? 5 : (x == 39) ? 1 :
        (x == 40) ? 8 : (x == 41) ? 4 : (x == 42) ? 0 : (x == 43) ? 7 : (x == 44) ? 3 : (x == 45) ? 10 : (x == 46) ? 6 : (x == 47) ? 2 : (x == 48) ? 9 : (x == 49) ? 5 :
        (x == 50) ? 1 : (x == 51) ? 8 : (x == 52) ? 4 : (x == 53) ? 0 : (x == 54) ? 7 : (x == 55) ? 3 : (x == 56) ? 10 : (x == 57) ? 6 : (x == 58) ? 2 : (x == 59) ? 9 :
        (x == 60) ? 5 : (x == 61) ? 1 : (x == 62) ? 8 : (x == 63) ? 4 : (x == 64) ? 0 : (x == 65) ? 7 : (x == 66) ? 3 : (x == 67) ? 10 : (x == 68) ? 6 : (x == 69) ? 2 :
        0;

    /// <summary>A claim about a model is refused when the table of the library does not have each of its words, and the table is made from this list.</summary>
    [Fact]
    public void Every_word_of_a_model_with_one_memory_is_in_the_list()
    {
        var terms = new KernelTerms(new ExprArena(new LevelArena()), new NameTable());
        foreach (LeanTerm word in LeanSyntax.Vocabulary()) terms.Of(word);
        string[] known = [.. terms.Constants];
        IEnumerable<CilMethod> generic = MethodsOf(typeof(AnyClassSamples)).Select(m => AnyClass.Of(Declared(m), new CilType?[AnyClass.ParametersIn(Declared(m)).Count()]));
        const BindingFlags all = BindingFlags.Static | BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
        // What is opened in the library of the samples is a part of their program from then on, so these have one of their own.
        string tests = typeof(OneMemorySamples).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(tests, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CodeAssembly ofTests = library.Open(tests);
        IEnumerable<CilMethod> others = typeof(OneMemorySamples).GetMethods(all).Where(static m => !m.ContainsGenericParameters && m.GetMethodBody() is not null && m.Name != nameof(OneMemorySamples.GoesAnywhere)).Select(m => Declared(ofTests, m));
        LeanDefinition[] written = [.. WrittenFor(generic), .. WrittenFor(others)];
        Assert.True(written.Length > 100, $"{written.Length} definitions were written");
        foreach (LeanDefinition definition in written)
        {
            terms.Of(definition.Type);
            terms.Of(definition.Value);
        }
        string[] missing = [.. terms.Constants.Except(known).Where(static n => !n.StartsWith(LeanNames.Models + ".", StringComparison.Ordinal))];
        Assert.Empty(missing);
    }

    /// <summary>What is written for some methods, but for those that call .NET. To translate that as well would take a minute, as for <c>GoesAnywhere</c>, and would show no other words.</summary>
    private static IReadOnlyList<LeanDefinition> WrittenFor(IEnumerable<CilMethod> methods)
    {
        var models = new CodeModels();
        foreach (CilMethod method in methods.Where(static m => CallsOnlyItsAssembly(m, [m]))) models.AddInMemory(method);
        return [.. models.Definitions];
    }

    private static bool CallsOnlyItsAssembly(CilMethod method, HashSet<CilMethod> seen)
    {
        try
        {
            return CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(method)).Where(static c => c.Unknown is null).All(c => c.Method.Assembly == method.Assembly && (!seen.Add(c.Method) || CallsOnlyItsAssembly(c.Method, seen)));
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>The class of an object can be known although nobody knows <c>T</c>. Then the model says what its methods do.</summary>
    [Theory]
    [InlineData(nameof(AnyClassSamples.AreEqualBoxes))]
    [InlineData(nameof(AnyClassSamples.IsTwoOfItself))]
    [InlineData(nameof(AnyClassSamples.CompareWithVersion))]
    [InlineData(nameof(AnyClassSamples.HasTheKeyOfBoxes))]
    public void Of_an_object_whose_class_is_known_nothing_is_unknown(string name)
    {
        CilMethod declared = Declared(typeof(AnyClassSamples).GetMethod(name)!);
        var models = new CodeModels();
        models.AddInMemory(AnyClass.Of(declared, [null]));
        Assert.DoesNotContain(".unknown ", models.Write(), StringComparison.Ordinal);
    }

    /// <summary>Two assemblies can each have a class with the same name.</summary>
    [Fact]
    public void Two_classes_that_are_written_alike_have_two_names_and_two_models()
    {
        Type first = typeof(AnyClassSamples.Small), second = madeUp.Types.Single(static t => t.Name == nameof(AnyClassSamples.Small));
        var world = new RealMemory(_library, _loaded);
        (CilType one, CilType other) = (world.TypeOf(first), world.TypeOf(second));
        Assert.Equal(one.Text, other.Text);
        Assert.NotEqual(_library.NameOf(one), _library.NameOf(other));
        CilMethod declared = Declared(typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.IsSmall))!);
        (CilMethod ofOne, CilMethod ofOther) = (AnyClass.Of(declared, [one]), AnyClass.Of(declared, [other]));
        Assert.NotEqual(ofOne, ofOther);
        Assert.Equal(1, RunFor(ModelOf(ofOne), typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.IsSmall))!, [first], [], 1).Same);
        Assert.Equal(1, RunFor(ModelOf(ofOther), typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.IsSmall))!, [second], [], 1).Same);
    }

    /// <summary>.NET asks a type what it can do, and takes the first comparer that fits. The model has the same questions in the same order, for any class and for one that it knows.</summary>
    [Theory]
    [InlineData(nameof(AnyClassSamples.ComparerOf))]
    [InlineData(nameof(AnyClassSamples.OrderOf))]
    public void The_comparer_that_NET_chooses_is_the_first_one_that_fits(string name)
    {
        MethodInfo method = typeof(AnyClassSamples).GetMethod(name)!;
        bool isForOrder = name == nameof(AnyClassSamples.OrderOf);
        var world = new RealMemory(_library, _loaded);
        IReadOnlyList<(CilType Class, CilType? Above)> all = ComparersOf(Assert.Single(AnyClass.Of(Declared(method), [null]).TypeArguments));
        var chosen = new HashSet<string>();
        foreach (Type type in (Type[])[.. s_classes, .. madeUp.Types])
        {
            Type real = method.MakeGenericMethod(type).Invoke(null, null)!.GetType();
            string wanted = (real.IsGenericType ? real.GetGenericTypeDefinition() : real).FullName!, said = FirstFor(type, all);
            Assert.Equal(wanted, said);
            Assert.Equal(wanted, FirstFor(type, ComparersOf(world.TypeOf(type))));
            chosen.Add(said);
        }
        Assert.Equal(all.Count, chosen.Count);

        IReadOnlyList<(CilType Class, CilType? Above)> ComparersOf(CilType type) => MemoryCode.UsualComparersOf(type, _library.Load("System.Private.CoreLib"), isForOrder);

        static string FirstFor(Type type, IReadOnlyList<(CilType Class, CilType? Above)> all)
        {
            CilType first = all.First(one => one.Above is null || Fits(type, (one.Above.Element ?? one.Above).Text)).Class;
            return (first.Element ?? first).Text;
        }

        static bool Fits(Type type, string above) => above switch
        {
            "string" => type == typeof(string),
            "System.IEquatable`1" => typeof(IEquatable<>).MakeGenericType(type).IsAssignableFrom(type),
            "System.IComparable`1" => typeof(IComparable<>).MakeGenericType(type).IsAssignableFrom(type),
            _ => throw new ArgumentException(above, nameof(above)),
        };
    }

    /// <summary>Such a call is known by the names of its types. Two calls with one name would have one answer.</summary>
    [Theory]
    [InlineData(nameof(AnyClassSamples.PickedBy))]
    [InlineData(nameof(AnyClassSamples.IsMarked))]
    public void What_nobody_knows_has_another_name_for_a_class_that_is_written_like_another_one(string name)
    {
        string[][] unknown = [.. OfBothSmall(name).Select(UnknownIn)];
        Assert.All(unknown, Assert.NotEmpty);
        Assert.Empty(unknown[0].Intersect(unknown[1]));
    }

    /// <summary>Of <c>new T()</c> it is known what it makes, and the two models have to make objects of two classes.</summary>
    [Fact]
    public void A_class_that_is_written_like_another_one_has_objects_of_its_own()
    {
        CilMethod[] both = OfBothSmall(nameof(AnyClassSamples.Create));
        Assert.All(both, static m => Assert.Empty(UnknownIn(m)));
        string[] names = [.. both.Select(m => _library.NameOf(m.TypeArguments[0])!)];
        Assert.Equal(2, names.Distinct().Count());
        for (int i = 0; i < 2; i++)
        {
            var models = new CodeModels();
            models.AddInMemory(both[i]);
            string text = models.Write();
            Assert.Contains($"addObject \"{names[i]}\"", text, StringComparison.Ordinal);
            Assert.DoesNotContain($"addObject \"{names[1 - i]}\"", text, StringComparison.Ordinal);
        }
    }

    /// <summary>A method for a class of the samples, and for one of another assembly with the same name.</summary>
    private CilMethod[] OfBothSmall(string name)
    {
        var world = new RealMemory(_library, _loaded);
        CilMethod declared = Declared(typeof(AnyClassSamples).GetMethod(name)!);
        return [.. ((Type[])[typeof(AnyClassSamples.Small), madeUp.Types.Single(static t => t.Name == nameof(AnyClassSamples.Small))]).Select(t => AnyClass.Of(declared, [world.TypeOf(t)])!)];
    }

    private static string[] UnknownIn(CilMethod method) => [.. CodeModels.InMemoryCallsOf(ModelOf(method)).Select(static c => c.Unknown).OfType<string>()];

    /// <summary>What a method calls <c>T</c> can be a list of what its caller calls <c>T</c>. So the condition speaks of each class.</summary>
    [Fact]
    public void The_condition_about_a_static_constructor_speaks_of_every_class()
    {
        CilMethod method = AnyClass.Of(Declared(typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.AtOfList))!), [null]);
        Assert.All(CodeModels.StartedTypesOf(method), static type => Assert.Contains("any T", type, StringComparison.Ordinal));
        Assert.NotEmpty(CodeModels.StartedTypesOf(method));
    }

    /// <summary>From some length on, nobody knows what the call does. Without an end of this kind, the translator would not come to one.</summary>
    [Fact]
    public void A_method_that_calls_itself_with_a_longer_type_each_time_has_a_model()
    {
        CilMethod declared = Declared(typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.Depth))!);
        CilType number = _library.Load("System.Private.CoreLib").Types.GetPrimitiveType(System.Reflection.Metadata.PrimitiveTypeCode.Int32);
        CilMethod ofNumber = AnyClass.Of(declared, [number]);
        MethodModel model = ModelOf(ofNumber);
        var models = new CodeModels();
        models.AddInMemory(ofNumber);
        Assert.Contains(".unknown ", models.Write(), StringComparison.Ordinal);
        Assert.Equal(Inputs, RunFor(model, typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.Depth))!, [typeof(int)], []).Same);
    }

    /// <summary>Otherwise these would fill the list, and each name in it would be longer than the one before.</summary>
    [Fact]
    public void A_type_that_grows_with_each_call_is_followed_only_for_a_few_calls()
    {
        CilMethod depth = Declared(typeof(AnyClassSamples).GetMethod(nameof(AnyClassSamples.Depth))!);
        Assert.Equal(["Box<Box<string>>", "Box<string>", "string"], depth.Assembly.Uses.Generic[depth.Handle].Select(static m => Short(m.TypeArguments[0].Text)).Order(StringComparer.Ordinal));
    }

    /// <summary>Runs a model and its method for some types.</summary>
    /// <param name="model">The model.</param>
    /// <param name="method">The method as it is declared.</param>
    /// <param name="types">What stands for its type parameters.</param>
    /// <param name="named">The types whose names the model is given. Null for all of these.</param>
    /// <param name="inputs">With how many inputs.</param>
    private (int Same, List<string> Lost) RunFor(MethodModel model, MethodBase method, Type[] types, Type[]? named = null, int inputs = Inputs)
    {
        (int same, List<string> lost) = (0, []);
        MethodBase compiled = Compiled(method, types)!;
        var world = new RealMemory(_library, _loaded);
        var runs = new MemoryRuns(_library, _loaded) { Types = [.. (named ?? types).Select(t => _library.NameOf(world.TypeOf(t))!)], MayRun = static _ => true, AsksWhoDecides = true };
        var call = new RealCall(compiled);
        for (int seed = 0; seed < inputs; seed++)
        {
            if (InputFor(compiled, call, seed) is null) continue;
            (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, call, () => InputFor(compiled, call, seed)!);
            string shown = $"{NameOf(method)}<{string.Join(", ", types.Select(static t => t.ToString()))}> with input {seed}: {about}";
            Assert.False(outcome == MemoryRunOutcome.Different, shown);
            Assert.False(outcome == MemoryRunOutcome.NotRun, "not run: " + shown);
            if (outcome == MemoryRunOutcome.Lost) lost.Add(shown);
            else same++;
        }
        return (same, lost);
    }

    /// <summary>What a method is given, each time the same for a seed. Null when it needs an object and there is none.</summary>
    private object?[]? InputFor(MethodBase compiled, RealCall call, int seed)
    {
        StandInCode.Start(seed);
        var make = new RealInputs(new Random(seed), _loaded) { Types = [.. s_samples, .. madeUp.Types], Library = _library };
        object?[] given = [.. call.Given.Select(make.For)];
        if (compiled.IsStatic) return given;
        if (compiled.IsConstructor) given[0] = RuntimeHelpers.GetUninitializedObject(compiled.DeclaringType!);
        for (int again = 0; given[0] is null && again < 20; again++) given[0] = make.For(call.Given[0]);
        return given[0] is null ? null : given;
    }

    /// <summary>The choices of classes that .NET takes, all of them or a part that stays the same from run to run.</summary>
    private List<Type[]> ChoicesFor(MethodBase method)
    {
        Type[] all = [.. s_classes, .. madeUp.Types];
        int count = (method.DeclaringType!.IsGenericType ? method.DeclaringType.GetGenericArguments().Length : 0) + (method.IsGenericMethod ? method.GetGenericArguments().Length : 0);
        if (count == 1) return [.. all.Select(static t => (Type[])[t]).Where(t => Compiled(method, t) is not null)];
        // Of two, those that are one, and those of which one is above the other, show most.
        var random = new Random(1);
        Type[][] pairs = [.. all.SelectMany(a => all.Select(b => (Type[])[a, b])).Where(t => Compiled(method, t) is not null)];
        random.Shuffle(pairs);
        return [.. pairs.OrderByDescending(static p => p[1].IsAssignableFrom(p[0])).Take(MostChoices / 2), .. pairs.Take(MostChoices / 2)];
    }

    /// <summary>The method for some types, or null when .NET does not let them stand there.</summary>
    private static MethodBase? Compiled(MethodBase method, Type[] types)
    {
        try
        {
            Type declaring = method.DeclaringType!;
            int ofType = declaring.IsGenericType ? declaring.GetGenericArguments().Length : 0;
            if (ofType > 0) method = MethodBase.GetMethodFromHandle(method.MethodHandle, declaring.MakeGenericType(types[..ofType]).TypeHandle)!;
            return method.IsGenericMethodDefinition ? ((MethodInfo)method).MakeGenericMethod(types[ofType..]) : method;
        }
        catch (Exception problem) when (problem is ArgumentException or TypeLoadException or VerificationException)
        {
            return null;
        }
    }

    private CilMethod Declared(MethodBase method) => Declared(madeUp.Samples, method);

    private static CilMethod Declared(CodeAssembly assembly, MethodBase method)
        => CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);

    private static MethodModel ModelOf(CilMethod method)
    {
        CodeModels.InMemoryWithCallees(method);
        return CodeModels.InMemoryOf(CodeModels.Closest(method));
    }
}
