// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Models of methods that use a library whose file is not there. What the code says of it is known, and everything else is an answer that nobody knows. .NET has the library, and both have to agree.</summary>
public class MissingLibraryTests
{
    private const string Missing = "Diesis.Samples.Elsewhere", Here = "Diesis.Samples.Borrowed";

    private static readonly string[] s_types = ["EnumsFromElsewhere", "Lesson", "Taker", "LargeBasket", "TroubleHere", "FromElsewhere", "Guests", "Spare", "Reached"];

    public static TheoryData<bool, bool, string> Types()
    {
        var data = new TheoryData<bool, bool, string>();
        foreach (bool optimized in new[] { true, false })
            foreach (bool isThere in new[] { true, false })
                foreach (string type in s_types) data.Add(optimized, isThere, type);
        return data;
    }

    [Theory]
    [MemberData(nameof(Types))]
    public void A_model_made_without_a_library_ends_as_the_compiled_method_does(bool optimized, bool isThere, string type)
        => WithSamples(optimized, isThere, (library, assembly, loaded) =>
        {
            var wrong = new List<string>();
            var runs = new MemoryRuns(library, loaded) { MayRun = static _ => true };
            CilMethod[] methods = MethodsOf(assembly, type);
            Assert.NotEmpty(methods);
            foreach (CilMethod method in methods)
            {
                // What is compared is what stands in a file of Lean, too.
                new CodeModels().AddInMemory(method);
                MemoryCheck check = runs.CheckInPieces(method, 40, seed => new RealInputs(new Random((7919 * seed) + 1), loaded));
                // A field of a struct that nobody knows is the one thing here without an answer.
                bool isEnd = !isThere && method.Name == "OtherOf";
                // With the code of the library a model is followed into it, and ends where that goes on behind a field: .NET orders the fields of a struct with references itself.
                bool isLost = isThere && method.Name == "BesideAField";
                if (check.Difference is { } difference) wrong.Add($"{method.Display}: {difference}");
                else if (isLost ? check.Same > 0 || check.Lost == 0 : isEnd ? check.Same > 0 || check.Why?.Contains("the field Other of another type", StringComparison.Ordinal) != true : check.Same == 0) wrong.Add($"{method.Display}: {check.Same} inputs the same, {check.Lost} lost, {check.NotRun} not run because of {check.Why}");
            }
            Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        });

    /// <summary>A call is named, and what it is given is there. The name of the library stands in it.</summary>
    [Fact]
    public void A_call_into_such_a_library_is_an_answer_of_its_own()
        => WithSamples(optimized: true, isThere: false, static (_, assembly, _) =>
        {
            Assert.Contains("m.unknown (BitVec 32) \"int Diesis.Samples.Elsewhere.Tools.Twice(int)\" «given»", TextOf(assembly, "FromElsewhere.TwiceOf"), StringComparison.Ordinal);
            // The object decides which method runs, and a base call says which one it is. These are two.
            string both = TextOf(assembly, "LargeBasket.TakesTheSame");
            Assert.Contains("\"int Diesis.Samples.Elsewhere.Basket.Take(int)\"", both, StringComparison.Ordinal);
            Assert.Contains("\"virtual int Diesis.Samples.Elsewhere.Basket.Take(int)\"", both, StringComparison.Ordinal);
            Assert.DoesNotContain("\"virtual int Diesis.Samples.Elsewhere.Basket.Take(int)\"", TextOf(assembly, "LargeBasket.TakeBelow"), StringComparison.Ordinal);
        });

    /// <summary>Two libraries of one maker can each have a hidden class with one name, and then both can be in one file of Lean. The one that refers to the other says its library behind the name.</summary>
    [Fact]
    public void A_hidden_class_with_the_name_of_one_in_such_a_library_has_its_own_library_in_the_name_of_the_model()
        => WithSamples(optimized: true, isThere: true, static (_, assembly, _) =>
        {
            const string Name = "Compiled.Diesis.Samples.Borrowed.Spare.After", Own = Name + ".«in Diesis_Samples_Borrowed»";
            string[] models = [.. TextOf(assembly, "Spare.OfBoth").Split('\n').Where(static l => l.StartsWith("def " + Name, StringComparison.Ordinal)).Select(static l => l[4..(l.IndexOf(LeanNames.InMemory, StringComparison.Ordinal) + LeanNames.InMemory.Length)]).Distinct()];
            Assert.Equal([Name + LeanNames.InMemory, Own + LeanNames.InMemory], models.Order(StringComparer.Ordinal));
            CilMethod own = Assert.Single(CodeModels.Find(assembly, Here + ".Spare.After"));
            Assert.Equal(Own + LeanNames.InMemory, LeanNames.OfInMemory(own));
            Assert.Equal(LeanNames.Of(own), LeanNames.WithoutMemory(LeanNames.OfInMemory(own)));
        });

    /// <summary>The library calls a method of a class that has an interface of it. Whether its file is there or not, the code of the program does not show all that this method is given.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_method_that_such_a_library_can_call_is_not_given_only_what_the_program_shows(bool isThere)
        => WithSamples(optimized: true, isThere, static (_, assembly, _) =>
        {
            IReadOnlyList<OpenCall> calls = WhoDecides.Of(Assert.Single(CodeModels.Find(assembly, Here + ".Porter.Letters")));
            Assert.Contains(calls, static c => c.Who == Decider.Code && c.Why!.Contains("which others call through its base class or an interface", StringComparison.Ordinal));
        });

    /// <summary>What a method of the library does, no code says that is there. So the name of the method decides, and the name says why.</summary>
    [Theory]
    [InlineData("FromElsewhere.TwiceOf", "int Diesis.Samples.Elsewhere.Tools.Twice(int)")]
    [InlineData("Guests.TakenByOther", "int Diesis.Samples.Elsewhere.Basket.Take(int)")]
    [InlineData("Guests.TakenByOneOf", "int Diesis.Samples.Elsewhere.Basket.Take(int)")]
    public void A_call_into_such_a_library_is_decided_by_it(string method, string name)
        => WithSamples(optimized: true, isThere: false, (_, assembly, _) =>
        {
            OpenCall[] calls = [.. WhoDecides.Of(Assert.Single(CodeModels.Find(assembly, Here + "." + method)))];
            Assert.Equal(Decider.Name, calls.Max(static c => c.Who));
            Assert.Contains(name + WhoDecides.NotThere, calls.SelectMany(static c => c.Names));
            // The call itself says what it asks, unless an object decides which method runs.
            Assert.All(calls.Where(static c => c.Who == Decider.Name), static c => Assert.Equal(c.Call.Unknown!.StartsWith("virtual ", StringComparison.Ordinal) ? null : $"what {Missing} does, whose file is not there", c.Call.Asks));
        });

    /// <summary>A method that gets a reference can keep the address behind it. That a later call leaves the variable as it is can only be said when nobody does so.</summary>
    [Theory]
    [InlineData("Reached.BesideAnother", true)]
    [InlineData("KeptThere.ByAReference", false)]
    [InlineData("Reached.ReadTwice", false)]
    public void What_a_later_call_leaves_as_it_is_asks_that_nobody_kept_an_address(string method, bool isAsked)
        => WithSamples(optimized: true, isThere: false, (_, assembly, _) => Assert.Equal(isAsked, CodeModels.WithConditionsOf(CodeModels.InMemoryOf(Assert.Single(CodeModels.Find(assembly, Here + "." + method)))).ShowsAddresses));

    /// <summary>Such a method can start a thread, whatever it is given.</summary>
    [Theory]
    [InlineData("FromElsewhere.TwiceOf")]
    [InlineData("Reached.ReadTwice")]
    public void A_call_into_such_a_library_asks_that_no_other_thread_works_with_the_same_objects(string method)
        => WithSamples(optimized: true, isThere: false, (_, assembly, _) => Assert.True(CodeModels.WithConditionsOf(CodeModels.InMemoryOf(Assert.Single(CodeModels.Find(assembly, Here + "." + method)))).IsForOneThread));

    /// <summary>A class can be below a type without anybody seeing it, when it is derived from one of such a library.</summary>
    [Fact]
    public void Behind_no_type_are_all_classes_known_then()
    {
        WithSamples(optimized: true, isThere: true, static (_, assembly, _) => Assert.Equal(["Diesis.Samples.Borrowed.Coat"], ClassesBelow.AllBehind(ClassOf(assembly, "Coat"))!.Select(static c => c.Text)));
        WithSamples(optimized: true, isThere: false, static (_, assembly, _) => Assert.Null(ClassesBelow.AllBehind(ClassOf(assembly, "Coat"))));
    }

    /// <summary>A model with places has no word for what nobody knows. What it says without the library is what it says with it, or it says nothing: <c>typeof(Grade).IsEnum</c> would be false, and two values of a struct would be one.</summary>
    [Fact]
    public void A_model_with_places_says_nothing_else_without_the_library()
    {
        Dictionary<string, string> there = [], without = [];
        WithSamples(optimized: true, isThere: true, (_, assembly, _) => there = PlacesOf(assembly));
        WithSamples(optimized: true, isThere: false, (_, assembly, _) =>
        {
            // Whoever has asked for the other kind before changes nothing.
            foreach (string name in s_ofEnums) TextOf(assembly, "EnumsFromElsewhere." + name);
            without = PlacesOf(assembly);
        });
        Assert.NotEmpty(without);
        Assert.Contains("Diesis.Samples.Borrowed.FromElsewhere.IsEnum()", there.Keys);
        Assert.DoesNotContain("Diesis.Samples.Borrowed.FromElsewhere.IsEnum()", without.Keys);
        // The structure of a class from here leaves out what stands in the library, and says so.
        (string Method, string Silent)[] shorter =
        [
            ("Diesis.Samples.Borrowed.LargeBasket.Peek()", $"Nothing is said here about: what it has from {Missing}.Basket -/"),
            ("Diesis.Samples.Borrowed.Lesson.new()", $"Nothing is said here about: _grade (the missing assembly {Missing}), _tint (the missing assembly {Missing}), _marks (the missing assembly {Missing}) -/"),
        ];
        Assert.Equal(shorter.Select(static s => s.Method), without.Where(one => there.GetValueOrDefault(one.Key) != one.Value).Select(static one => one.Key).Order(StringComparer.Ordinal));
        Assert.All(shorter, one => Assert.Contains(one.Silent, without[one.Method], StringComparison.Ordinal));

        static Dictionary<string, string> PlacesOf(CodeAssembly assembly)
        {
            var found = new Dictionary<string, string>();
            foreach (CilMethod method in s_types.SelectMany(t => MethodsOf(assembly, t)))
            {
                try
                {
                    var models = new CodeModels();
                    models.AddWithCondition(method);
                    found.Add(method.Display, models.Write());
                }
                catch (NotModeledException)
                {
                    // It has no such model.
                }
            }
            return found;
        }
    }

    /// <summary>
    /// A class has moved here from a library, and this assembly still asks for it there, which sends .NET back to here. Without the file of the library nobody can say that the two names are not of one class. Of a class that
    /// nobody here has, the name is enough.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_type_that_may_have_moved_here_is_not_taken_for_another_one(bool isThere)
        => TwinTypesTests.InAFolder(folder =>
        {
            Type[] asked = [];
            TwinTypesTests.Save(folder, "Library", module => asked = [module.DefineType("Bag", TypeAttributes.Public).CreateType(), module.DefineType("Other", TypeAttributes.Public).CreateType()]);
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder bag = module.DefineType("Bag", TypeAttributes.Public);
                ConstructorBuilder made = bag.DefineDefaultConstructor(MethodAttributes.Public);
                bag.CreateType();
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                foreach (Type type in asked)
                {
                    ILGenerator code = user.DefineMethod("Is" + type.Name, MethodAttributes.Public | MethodAttributes.Static, typeof(bool), []).GetILGenerator();
                    code.Emit(OpCodes.Newobj, made);
                    code.Emit(OpCodes.Isinst, type);
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Cgt_Un);
                    code.Emit(OpCodes.Ret);
                }
                user.CreateType();
            });
            if (isThere) TwinTypesTests.SaveMoving(folder, "Library", "Written", "Bag");
            else File.Delete(Path.Combine(folder, "Library.dll"));
            using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            EntityHandle bag = Token("Bag"), other = Token("Other");
            if (isThere)
            {
                Assert.Equal("Written", read.Resolve(bag).Assembly.Name);
                return;
            }
            Assert.Equal("a type with the name Bag that is not found", Assert.Throws<NotModeledException>(() => read.Resolve(bag)).Construct);
            Assert.True(read.Resolve(other).Assembly.IsMissing);
            // For whoever needs to know a library itself neither is there.
            using (library.Strict())
            {
                Assert.Throws<NotModeledException>(() => read.Resolve(other));
                Assert.Throws<NotModeledException>(() => library.Load("Library"));
            }
            Assert.True(read.Resolve(other).Assembly.IsMissing);

            EntityHandle Token(string name) => read.Metadata.TypeReferences.Select(static t => (EntityHandle)t).Single(t => read.NameOf(t) == name);
        });

    private static CilType ClassOf(CodeAssembly assembly, string name)
        => MemoryCode.TypeOf(CilMethod.OfType(assembly, assembly.Metadata.TypeDefinitions.Single(t => assembly.NameOf(t) == Here + "." + name)).First());

    private static readonly string[] s_ofEnums = ["IsHigh", "IsBelow", "NumberOf", "Both", "WeightOf", "Raise", "CountOf"];

    /// <summary>The code says that an enum is a number, and no more: not how large it is, and not which names it has.</summary>
    [Fact]
    public void An_enum_of_such_a_library_is_a_number()
        => WithSamples(optimized: true, isThere: false, static (_, assembly, _) =>
        {
            foreach (string name in s_ofEnums)
            {
                string text = TextOf(assembly, "EnumsFromElsewhere." + name);
                Assert.Contains("BitVec 64", text, StringComparison.Ordinal);
                Assert.DoesNotContain("m.unknown", text, StringComparison.Ordinal);
            }
        });

    private static string TextOf(CodeAssembly assembly, string name)
    {
        var models = new CodeModels();
        models.AddInMemory(Assert.Single(CodeModels.Find(assembly, Here + "." + name)));
        return models.Write();
    }

    private static CilMethod[] MethodsOf(CodeAssembly assembly, string type)
        => [.. assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t) == Here + "." + type).SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler)];

    private static void WithSamples(bool optimized, bool isThere, Action<CodeLibrary, CodeAssembly, Assembly> run)
    {
        string folder = Path.Combine(AppContext.BaseDirectory, "samples", optimized ? "optimized" : "plain"), path = Path.Combine(folder, Here + ".dll");
        AssemblyLoadContext context = LoadedCopies.New(Here);
        CompiledCodeSupport.LoadCopy(context, Path.Combine(folder, Missing + ".dll"));
        string runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        using var library = new CodeLibrary(name => new[] { folder, runtime }.Select(f => Path.Combine(f, name + ".dll")).FirstOrDefault(p => File.Exists(p) && (isThere || name != Missing)));
        run(library, library.Open(path), CompiledCodeSupport.LoadCopy(context, path));
    }
}
