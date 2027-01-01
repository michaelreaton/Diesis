// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Linq.Expressions;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Runtime.Loader;
using System.Threading;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Which method a call runs depends on the class of the object. An old test says it only where its code shows how the object was made. Each sample is also run here, and what it runs has to be in its list.
/// </summary>
public class BirthsOfObjectsTests
{
    private const string Project = "Diesis.Samples.Births", Samples = "Diesis.Samples.OldTests.BirthsOfObjects";

    private const string Cost = "IItem.Cost()", OfAGift = "Gift.Cost()", OfAPrice = "Price.Cost()", OfASale = "Sale.Cost()", NewGift = "Gift.new()", NewPrice = "Price.new()", NewSale = "Sale.new()";

    /// <summary>
    /// The list for an old test, and what the test runs, also after another one. A method without a body stands for all that can run in its place: no theorem is about it, and the test stays.
    /// </summary>
    [Theory]
    // Another test, or the project, has put the object there. The code of this one does not say so, but that of the whole assembly does, or nobody knows.
    [InlineData("OfASharedSetter", OfAGift, NewGift, OfAPrice)]
    [InlineData("OfAFieldSetElsewhere", OfAGift, NewGift, OfAPrice)]
    [InlineData("OfAClassOfTheTest", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Special()")]
    [InlineData("OfAnAdapter", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Special()")]
    [InlineData("OfAMethodOfNet", Cost, OfAGift, NewGift)]
    // The project gets the list, and can put another object into it. What its parameter is called does not matter.
    [InlineData("OfAListOfItsOwnClass", Cost, OfAGift, NewGift, "Load<Diesis.Samples.OldTests.BirthsOfObjects.Shelf>(Diesis.Samples.OldTests.BirthsOfObjects.Shelf)")]
    [InlineData("OfAnArrayForATypeParameter", Cost, OfAGift, NewGift, "Fill<!!0>(!!0)")]
    [InlineData("OfAListGivenAsSomethingToRead", Cost, OfAGift, NewGift, "Reset(System.Collections.Generic.IEnumerable<Diesis.Samples.Births.IItem>)")]
    // The type says something about the object, and it can be of a class below.
    [InlineData("OfAListOfItself", "Leaf.Size()", "Node.Size()", "Node.new()")]
    [InlineData("OfAListOfItselfForAnotherType", "Branch.Size()", "Root()", "Tree<Diesis.Samples.Births.IItem>.Size()")]
    [InlineData("OfAReaderOfEverything", "ReadsAll.Read(object)", "ReadsWords.Read(string)", "ReadsWords.new()")]
    [InlineData("OfATypeParameter", "Price.ToString()", NewPrice)]
    // A method of .NET asks what it is given with its own name, or the object that has it.
    [InlineData("OfWhatAPairAsks", "Amount.CompareTo(Diesis.Samples.Births.Amount)", "Amount.Equals(Diesis.Samples.Births.Amount)", "Amount.Equals(object)", "Amount.new(int)")]
    [InlineData("OfWhatASequenceAsks", "Amount.Equals(Diesis.Samples.Births.Amount)", "Amount.Equals(object)", "Amount.new(int)")]
    [InlineData("OfAMethodWithMoreParameters", "Reader()", "Words.ConvertFrom(System.ComponentModel.ITypeDescriptorContext, System.Globalization.CultureInfo, object)")]
    // The code of an iterator stands for the method with `yield`.
    [InlineData("OfAnIterator", "Stock.Count()", "Stock.Read()", "Stock.new()")]
    [InlineData("OfAnyNumbers", "Stock.Count()", "Stock.Inside()", "Stock.get_Numbers()", "Stock.new()")]
    [InlineData("OfALocalIterator", "Stock.Inside()")]
    [InlineData("OfAnAsyncIterator", "Stock.Wait()", "Stock.get_Later()")]
    // The test shows the class, so only the method of that one is in the list.
    [InlineData("OfWhatTheProjectMakes", "Best()", OfASale)]
    [InlineData("OfAReadonlyField", "Best()", OfASale)]
    [InlineData("OfALambda", "Best()", OfASale)]
    [InlineData("AcrossAnAwait", "Best()", OfASale)]
    [InlineData("OfAnArrayOfItsOwn", OfAGift, NewGift, OfASale, NewSale)]
    [InlineData("OfABuilder", OfAGift, NewGift)]
    [InlineData("OfAnInterfaceTwice", OfAGift, NewGift, "Repeated.Diesis.Samples.Births.IPair<System.Int32,System.String>.Pair()", "Repeated.new()")]
    // After a thousand ways nobody asks any more which objects these are.
    [InlineData("OfVeryManyWays", Cost, OfAGift, NewGift, OfAPrice, NewPrice, OfASale, NewSale)]
    // LINQ and an iterator hand an object on. They do not say so.
    [InlineData("OfACastOfAll", Cost, OfAGift, NewGift)]
    [InlineData("OfAnOwnIterator", Cost, OfAGift, NewGift, OfAPrice, NewPrice)]
    // A delegate runs what it was made of, wherever that was.
    [InlineData("OfAKeptDelegate", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("OfADelegateOfAnUnknownObject", OfAGift, NewGift, "a delegate that the test does not make, of the type System.Func<int>")]
    [InlineData("OfADelegateOfTheProject", "Rule()", "Special()")]
    [InlineData("OfAMethodAsADelegate", "Best()", OfASale)]
    [InlineData("OfACapturedParameter", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("OfAnExpression", OfAPrice, OfASale, NewSale, "typeof(Diesis.Samples.Births.Price)", "a delegate that the test does not make, of the type System.Func<Diesis.Samples.Births.Price, int>")]
    // No instruction names the method itself.
    [InlineData("OfAnObjectForATypeParameter", OfAPrice, NewPrice)]
    [InlineData("OfAnAccessor", "Safe.Open(int)", "Safe.new(int)")]
    [InlineData("ByReflection", NewPrice, "typeof(Diesis.Samples.Births.Price)", "System.Reflection.MethodBase.Invoke(object, object[]), which can run any method of the project")]
    // Somebody calls a method of the test whom the code does not show. So nobody knows what the field has.
    [InlineData("OfAMethodFoundByName", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodFoundByAnAttribute", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodWithAnAttribute", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodNamedByADelegate", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodOfAnInterface", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodThatAnAccessorReaches", Cost, OfAGift, NewGift)]
    [InlineData("OfATypeHandedOut", Cost, OfAGift, NewGift)]
    [InlineData("OfACircle", Cost, OfAGift, NewGift)]
    [InlineData("OfAPropertyThatNobodyNames", OfAGift, NewGift, OfAPrice)]
    public void What_an_old_test_runs_is_in_its_list(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] uses = ListOf(optimized, [name], null);
            Assert.Equal(used.Select(InFull).Order(StringComparer.Ordinal), uses.Order(StringComparer.Ordinal));
            string[] ran = Run(optimized, name);
            Assert.NotEmpty(ran);
            Assert.All(ran, method => Assert.True(uses.Any(use => use == method || (IsOfAnInterface(use) && NameOf(use) == NameOf(method)) || IsOfAnything(use)), method));
        }
    }

    private const string Row2 = "Row<" + Row + "<int>>", Row3 = "Row<" + Row + "<" + Row + "<int>>>", Row4 = "Row<" + Row + "<" + Row + "<" + Row + "<int>>>>", Row = Project + ".Row";

    /// <summary>Most of them are methods of the samples, and stand here without the type around them.</summary>
    private static string InFull(string use) => use.Contains(" of the project", StringComparison.Ordinal) || use.Contains("the test does not make", StringComparison.Ordinal) || use.StartsWith("typeof", StringComparison.Ordinal) ? use : $"{Project}.{use}";

    private static bool IsOfAnInterface(string use) => use.StartsWith(Project + ".I", StringComparison.Ordinal) && char.IsUpper(use[Project.Length + 2]);

    /// <summary>Whether an entry says that nobody can tell what runs.</summary>
    private static bool IsOfAnything(string use) => use.Contains("which can run any method", StringComparison.Ordinal) || use.StartsWith("a delegate that the test does not make", StringComparison.Ordinal);

    private static string NameOf(string method) => method[..method.LastIndexOf('(')].Split('.')[^1];

    /// <summary>C# makes a call site for <c>dynamic</c>, and finds the method when the test runs.</summary>
    [Fact]
    public void A_dynamic_call_can_run_any_method()
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Contains(ListOf(optimized, ["ByADynamicCall"], null), static u => u.StartsWith("Microsoft.CSharp.RuntimeBinder.Binder.InvokeMember(", StringComparison.Ordinal) && IsOfAnything(u));
    }

    /// <summary>The same for lists of which not each entry runs.</summary>
    [Theory]
    // Who runs the test gives it the pair.
    [InlineData("OfAnyPair", "IPair<int, string>.Pair()")]
    // The list ends, and where it does, nobody can tell the type any more.
    [InlineData("OfRowsWithoutAnEnd", "Row<int>.Count()", "Row<int>.Rows()", "Row<int>.new()", Row2 + ".Count()", Row2 + ".Rows()", Row3 + ".Count()", Row3 + ".Rows()", Row4 + ".Count()", Row4 + ".Rows()", "Row`1.Count()", "Row`1.Rows()")]
    // The framework makes the object of such a class, too, and nobody sees with what.
    [InlineData("AsksOne.AskTwice", Cost)]
    // No method of the project runs there. So a run does not say that the test reads the field.
    [InlineData("AFieldByReflection", "typeof(Diesis.Samples.Births)", "System.Reflection.FieldInfo.GetValue(object), which can find any field of the project")]
    // LINQ finds the amounts through another class of .NET, and that is not seen.
    [InlineData("OfWhatAListAsks", "Amount.new(int)")]
    public void A_list_has_what_the_code_of_an_old_test_says(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Equal(used.Select(InFull).Order(StringComparer.Ordinal), ListOf(optimized, [name], null).Order(StringComparer.Ordinal));
    }

    /// <summary>When very many methods can run, the list has one line for them. It names none that could be mistaken for the one that runs.</summary>
    [Theory]
    [InlineData("Cases`1.Text")]
    [InlineData("OfAConstraint")]
    public void A_list_has_one_line_for_every_text_of_a_project(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] uses = ListOf(optimized, [name], null);
            Assert.StartsWith("System.Object.ToString() of an object that the test does not make, and ", Assert.Single(uses), StringComparison.Ordinal);
        }
    }

    /// <summary>Code that says of an object that it is of a class, where nobody checks it. Then nothing that stands in the test can be believed, and it stays.</summary>
    [Theory]
    [InlineData("OfAnUncheckedCast")]
    [InlineData("OfTwoFieldsInOnePlace")]
    public void An_old_test_with_an_object_under_a_false_name_cannot_be_read(string name)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Throws<NotModeledException>(() => ListOf(optimized, [name], null));
    }

    /// <summary>A test can stand in a class above the one whose object runs it. What another class below has in place of a method does not run then.</summary>
    [Theory]
    [InlineData("Suite.Test", "OfPrices", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("Suite.Test", "OfSpecials", OfAGift, NewGift, "Special()")]
    [InlineData("Suite.Test", "OfPrices OfSpecials", OfAGift, NewGift, OfAPrice, NewPrice, "Special()")]
    // The framework makes the fixture as well, and hands it over.
    [InlineData("WithAFixture.Cost", "WithAFixture", "Best()", OfASale)]
    public void The_object_of_a_test_is_of_the_class_that_the_framework_names(string name, string classes, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] of = classes.Split(' ');
            Assert.Equal(used.Select(InFull).Order(StringComparer.Ordinal), ListOf(optimized, [.. of.Select(_ => name)], of).Order(StringComparer.Ordinal));
        }
    }

    /// <summary>What the samples of other tests have in place of the same methods is left out.</summary>
    private static string[] ListOf(bool optimized, string[] names, string[]? classes)
    {
        string tests = CompiledCodeSupport.OldTests(optimized);
        using CodeLibrary library = CodeLibrary.Beside(tests);
        CodeAssembly own = library.Open(tests);
        MethodDefinitionHandle[] found = [.. names.Select(n => Assert.Single(CodeModels.Find(own, $"{Samples}.{n}")).Handle)];
        TypeDefinitionHandle[] objects = [.. (classes ?? []).Select(c => own.Metadata.TypeDefinitions.Single(t => own.NameOf(t) == $"{Samples}.{c}"))];
        return [.. ReplacedTest.Read(own, found, objects, static n => n == "Diesis.Samples", []).Select(static u => u.Text).Where(static u => !u.StartsWith("Diesis.Samples.", StringComparison.Ordinal) || u.StartsWith(Project + ".", StringComparison.Ordinal))];
    }

    /// <summary>Each run has both assemblies for itself. What one leaves in a static field does not meet the next one.</summary>
    private static string[] Run(bool optimized, string name)
    {
        var context = new AssemblyLoadContext("births", isCollectible: true);
        Assembly samples = CompiledCodeSupport.LoadCopy(context, CompiledCodeSupport.Samples(optimized));
        Type tests = CompiledCodeSupport.LoadCopy(context, CompiledCodeSupport.OldTests(optimized)).GetType(Samples, throwOnError: true)!;
        tests.GetMethod("Before" + name)?.Invoke(null, []);
        var ran = (List<string>)samples.GetType(Project, throwOnError: true)!.GetField("Ran")!.GetValue(null)!;
        ran.Clear();
        tests.GetMethod(name)!.Invoke(null, []);
        string[] methods = [.. ran.Distinct().Select(static m => $"{Project}.{m}")];
        context.Unload();
        return methods;
    }

    // ---- assemblies that are written here ---------------------------------------------------------

    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static, Hidden = MethodAttributes.Private | MethodAttributes.Static;
    private const TypeAttributes OnlyShared = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract;

    /// <summary>A method of the test puts an object into a private field. Who can call it is a matter of the whole program, and nobody knows what comes from others.</summary>
    [Theory]
    [InlineData("nobody else", "Gift.Cost()", "Gift.new()")]
    [InlineData("a library beside it", "Gift.Cost()", "Gift.new()", "IItem.Cost()")]
    [InlineData("a library that can name what is private", "Gift.Cost()", "Gift.new()", "IItem.Cost()")]
    // So a test framework finds the rows of a test.
    [InlineData("an attribute with its name", "Gift.Cost()", "Gift.new()", "IItem.Cost()")]
    // The method with which a program begins is private, and no instruction calls it.
    [InlineData("the program", "Gift.Cost()", "Gift.new()", "Price.Cost()")]
    public void What_a_field_of_a_test_has_depends_on_who_can_call_its_methods(string who, params string[] used)
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, Type price) = SaveProject(folder);
            ConstructorInfo marks = SaveMark(folder, "RowsAttribute");
            MethodInfo? keep = null;
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                FieldBuilder kept = type.DefineField("s_item", item, FieldAttributes.Private | FieldAttributes.Static);
                keep = Method(type, "Keep", who == "a library that can name what is private" ? Hidden : Shared, typeof(void), [item], (OpCodes.Ldarg_0, null), (OpCodes.Stsfld, kept));
                MethodBuilder use = Method(type, "Use", Shared, typeof(int), [], (OpCodes.Ldsfld, kept), (OpCodes.Callvirt, item.GetMethod("Cost")), (OpCodes.Newobj, gift.GetConstructor([])), (OpCodes.Call, keep));
                if (who == "an attribute with its name") use.SetCustomAttribute(new CustomAttributeBuilder(marks, ["Keep"]));
                MethodBuilder? main = who != "the program" ? null : Method(type, "Main", Hidden, typeof(void), [], (OpCodes.Newobj, price.GetConstructor([])), (OpCodes.Stsfld, kept));
                type.CreateType();
                return main;
            });
            Type? mark = null;
            SaveProgram(folder, "Marks", module =>
            {
                TypeBuilder type = module.DefineType("System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute", TypeAttributes.Public, typeof(Attribute));
                type.DefineDefaultConstructor(MethodAttributes.Public);
                mark = type.CreateType();
                return null;
            });
            if (who.StartsWith("a library", StringComparison.Ordinal)) SaveProgram(folder, "Beside", module =>
            {
                if (keep!.IsPrivate) ((AssemblyBuilder)module.Assembly).SetCustomAttribute(mark!.GetConstructor([])!, [1, 0, 0, 0]);
                TypeBuilder type = module.DefineType("Others", OnlyShared);
                Method(type, "Before", Shared, typeof(void), [], (OpCodes.Newobj, price.GetConstructor([])), (OpCodes.Call, keep));
                type.CreateType();
                return null;
            });
            Assert.Equal(used, UsesOf(folder, "Tests.Use", "Project", "Beside"));
        });

    /// <summary>A class has a private field with what its constructor gets. The code shows one call of that, with a gift. But others can make an object as well, when somebody tells them the type.</summary>
    [Theory]
    [InlineData("nobody else", "Gift.Cost()")]
    [InlineData("code that gets the type as an object", "IItem.Cost()")]
    [InlineData("code for every type that hands its type on", "IItem.Cost()")]
    [InlineData("an attribute with its name", "IItem.Cost()")]
    // A test framework makes the object of a test class, and can choose with what.
    [InlineData("a test in it", "IItem.Cost()")]
    [InlineData("a test in the class above", "IItem.Cost()")]
    [InlineData("an attribute of a test framework", "IItem.Cost()")]
    public void What_a_constructor_is_called_with_depends_on_who_can_make_an_object(string who, params string[] used)
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, _) = SaveProject(folder);
            var mark = new CustomAttributeBuilder(SaveMark(folder, who == "an attribute of a test framework" ? "NUnit.Framework.TestFixtureAttribute" : "RowsAttribute"), [who == "an attribute with its name" ? "Kept" : ""]);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder above = module.DefineType("Above", TypeAttributes.Public);
                ConstructorBuilder ofAbove = above.DefineDefaultConstructor(MethodAttributes.Public);
                MethodBuilder first = Method(above, "First", MethodAttributes.Public, typeof(void), []);
                if (who == "a test in the class above") first.SetCustomAttribute(mark);

                TypeBuilder type = module.DefineType("Kept", TypeAttributes.Public | TypeAttributes.Sealed, above);
                FieldBuilder kept = type.DefineField("_item", item, FieldAttributes.Private);
                ConstructorBuilder make = type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [item]);
                ILGenerator writer = make.GetILGenerator();
                writer.Emit(OpCodes.Ldarg_0);
                writer.Emit(OpCodes.Call, ofAbove);
                writer.Emit(OpCodes.Ldarg_0);
                writer.Emit(OpCodes.Ldarg_1);
                writer.Emit(OpCodes.Stfld, kept);
                writer.Emit(OpCodes.Ret);
                MethodBuilder ask = Method(type, "Ask", MethodAttributes.Public, typeof(int), [], (OpCodes.Ldarg_0, null), (OpCodes.Ldfld, kept), (OpCodes.Callvirt, item.GetMethod("Cost")));
                MethodBuilder second = Method(type, "Second", MethodAttributes.Public, typeof(void), []);
                if (who == "a test in it") second.SetCustomAttribute(mark);
                if (who == "an attribute of a test framework") type.SetCustomAttribute(mark);

                TypeBuilder tests = module.DefineType("Tests", OnlyShared);
                Method(tests, "Make", Shared, type, [], (OpCodes.Newobj, gift.GetConstructor([])), (OpCodes.Newobj, make));
                MethodBuilder use = Method(tests, "Use", Shared, typeof(int), [type], (OpCodes.Ldarg_0, null), (OpCodes.Call, ask));
                if (who == "an attribute with its name") use.SetCustomAttribute(mark);
                if (who == "code that gets the type as an object") Method(tests, "Tell", Shared, typeof(void), [], (OpCodes.Ldtoken, type), (OpCodes.Pop, null));
                if (who == "code for every type that hands its type on")
                {
                    MethodBuilder tell = tests.DefineMethod("Tell", Shared, typeof(void), []);
                    GenericTypeParameterBuilder any = tell.DefineGenericParameters("T")[0];
                    writer = tell.GetILGenerator();
                    writer.Emit(OpCodes.Ldtoken, any);
                    writer.Emit(OpCodes.Pop);
                    writer.Emit(OpCodes.Ret);
                    Method(tests, "TellIt", Shared, typeof(void), [], (OpCodes.Call, tell.MakeGenericMethod(type)));
                }
                above.CreateType();
                type.CreateType();
                tests.CreateType();
                return null;
            });
            Assert.Equal(used, UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>A serializer can have put something into a field to which no code writes. So the field is not as good as empty, where another object stands beside it.</summary>
    [Fact]
    public void A_field_that_no_code_writes_can_have_any_object()
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, _) = SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                FieldBuilder kept = type.DefineField("s_item", item, FieldAttributes.Private | FieldAttributes.Static);
                Method(type, "Use", Shared, typeof(int), [], (OpCodes.Ldc_I4_2, null), (OpCodes.Newarr, item), (OpCodes.Dup, null), (OpCodes.Ldc_I4_0, null), (OpCodes.Ldsfld, kept), (OpCodes.Stelem_Ref, null),
                    (OpCodes.Dup, null), (OpCodes.Ldc_I4_1, null), (OpCodes.Newobj, gift.GetConstructor([])), (OpCodes.Stelem_Ref, null), (OpCodes.Ldc_I4_0, null), (OpCodes.Ldelem_Ref, null), (OpCodes.Callvirt, item.GetMethod("Cost")));
                type.CreateType();
                return null;
            });
            Assert.Equal(["Gift.Cost()", "Gift.new()", "IItem.Cost()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>A program can find a library at run time that no other one names. Its classes can stand for those that the test knows.</summary>
    [Fact]
    public void A_library_beside_the_test_can_have_the_class_of_an_object()
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, _, Type price) = SaveProject(folder);
            SaveProgram(folder, "Plugin", module =>
            {
                TypeBuilder dear = module.DefineType("Dear", TypeAttributes.Public, price);
                Method(dear, "Cost", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(int), [], (OpCodes.Ldc_I4_7, null));
                dear.CreateType();
                return null;
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(int), [price], (OpCodes.Ldarg_0, null), (OpCodes.Callvirt, price.GetMethod("Cost")));
                type.CreateType();
                return null;
            });
            Assert.Equal(["Dear.Cost()", "Price.Cost()"], UsesOf(folder, "Tests.Use", "Project", "Plugin"));
            Assert.Equal(["Price.Cost()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>Each method is read while the one that calls it is. The thread of a test runner has little room for that.</summary>
    [Fact]
    public void An_object_can_come_through_thousands_of_methods()
        => TwinTypesTests.InAFolder(folder =>
        {
            const int Many = 3000;
            (Type item, Type gift, _) = SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                MethodBuilder next = Method(type, "Make", Hidden, item, [], (OpCodes.Newobj, gift.GetConstructor([])));
                for (int i = 0; i < Many; i++) next = Method(type, "Make" + i.ToString(CultureInfo.InvariantCulture), Hidden, item, [], (OpCodes.Call, next));
                Method(type, "Use", Shared, typeof(int), [], (OpCodes.Call, next), (OpCodes.Callvirt, item.GetMethod("Cost")));
                type.CreateType();
                return null;
            });
            string[] uses = [];
            var thread = new Thread(() => uses = UsesOf(folder, "Tests.Use", "Project"), maxStackSize: 512 << 10);
            thread.Start();
            thread.Join();
            Assert.Equal(["Gift.Cost()", "Gift.new()"], uses);
        });

    private static (Type Item, Type Gift, Type Price) SaveProject(string folder)
    {
        Type? item = null, gift = null, price = null;
        SaveProgram(folder, "Project", module =>
        {
            TypeBuilder type = module.DefineType("IItem", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            type.DefineMethod("Cost", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot | MethodAttributes.HideBySig, typeof(int), []);
            item = type.CreateType();
            gift = Made("Gift");
            price = Made("Price");
            return null;

            Type Made(string name)
            {
                TypeBuilder made = module.DefineType(name, TypeAttributes.Public);
                made.AddInterfaceImplementation(item);
                made.DefineDefaultConstructor(MethodAttributes.Public);
                Method(made, "Cost", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig, typeof(int), [], (OpCodes.Ldc_I4_5, null));
                return made.CreateType();
            }
        });
        return (item!, gift!, price!);
    }

    /// <summary>Saves a library with an attribute that has a text, and gives its constructor.</summary>
    private static ConstructorInfo SaveMark(string folder, string name)
    {
        Type? mark = null;
        SaveProgram(folder, "Framework", module =>
        {
            TypeBuilder type = module.DefineType(name, TypeAttributes.Public, typeof(Attribute));
            ILGenerator writer = type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(string)]).GetILGenerator();
            writer.Emit(OpCodes.Ldarg_0);
            writer.Emit(OpCodes.Call, typeof(Attribute).GetConstructor(BindingFlags.NonPublic | BindingFlags.Instance, [])!);
            writer.Emit(OpCodes.Ret);
            mark = type.CreateType();
            return null;
        });
        return mark!.GetConstructor([typeof(string)])!;
    }

    private static MethodBuilder Method(TypeBuilder type, string name, MethodAttributes attributes, Type result, Type[] parameters, params (OpCode Code, MemberInfo? Member)[] code)
    {
        MethodBuilder method = type.DefineMethod(name, attributes, result, parameters);
        ILGenerator writer = method.GetILGenerator();
        foreach ((OpCode operation, MemberInfo? member) in code)
        {
            switch (member)
            {
                case null:
                    writer.Emit(operation);
                    break;
                case FieldInfo field:
                    writer.Emit(operation, field);
                    break;
                case ConstructorInfo constructor:
                    writer.Emit(operation, constructor);
                    break;
                case Type named:
                    writer.Emit(operation, named);
                    break;
                default:
                    writer.Emit(operation, (MethodInfo)member);
                    break;
            }
        }
        writer.Emit(OpCodes.Ret);
        return method;
    }

    /// <param name="folder">Where the file gets.</param>
    /// <param name="name">The name of the assembly.</param>
    /// <param name="write">Writes the types, and gives the method with which the program begins. Null for a library.</param>
    private static void SaveProgram(string folder, string name, Func<ModuleBuilder, MethodBuilder?> write)
    {
        var assembly = new PersistedAssemblyBuilder(new AssemblyName(name), typeof(object).Assembly);
        MethodBuilder? main = write(assembly.DefineDynamicModule(name));
        MetadataBuilder metadata = assembly.GenerateMetadata(out BlobBuilder code, out BlobBuilder data);
        var file = new BlobBuilder();
        new ManagedPEBuilder(main is null ? PEHeaderBuilder.CreateLibraryHeader() : PEHeaderBuilder.CreateExecutableHeader(), new MetadataRootBuilder(metadata), code, data,
            entryPoint: main is null ? default : MetadataTokens.MethodDefinitionHandle(main.MetadataToken & 0xFFFFFF)).Serialize(file);
        File.WriteAllBytes(Path.Combine(folder, name + ".dll"), file.ToArray());
    }

    private static string[] UsesOf(string folder, string test, params string[] project)
    {
        using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
        CodeAssembly own = library.Open(Path.Combine(folder, "Written.dll"));
        return [.. ReplacedTest.Read(own, [Assert.Single(CodeModels.Find(own, test)).Handle], [], project.Contains, []).Select(static u => u.Text).Order(StringComparer.Ordinal)];
    }

    // ---- what .NET makes ----------------------------------------------------------------------------

    private sealed class OwnSequence<T> : IEnumerable<T>
    {
        public IEnumerator<T> GetEnumerator() => new OwnEnumerator<T>();

        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    }

    private sealed class OwnEnumerator<T> : IEnumerator<T>
    {
        private bool _isOver;

        public T Current => default!;

        object? IEnumerator.Current => Current;

        public bool MoveNext() => !_isOver && (_isOver = true);

        public void Reset() => _isOver = false;

        public void Dispose()
        {
        }
    }

    /// <summary>
    /// The list says of these methods that the object is one of .NET, or the one that the method gets. Then nobody looks for a class of the project there. Each is called here with a sequence of a class that .NET does not know.
    /// </summary>
    [Fact]
    public void Linq_gives_an_object_of_its_own_or_the_one_that_it_gets()
    {
        string[] names = [.. ObjectsOfDotnet.OfSequences, .. ObjectsOfDotnet.OfOrdered, .. ObjectsOfDotnet.OfLists];
        ILookup<string, MethodInfo> methods = typeof(Enumerable).GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly).ToLookup(static m => m.Name);
        int called = 0;
        foreach (MethodInfo open in names.SelectMany(n => methods[n]))
        {
            MethodInfo method = open.IsGenericMethodDefinition ? open.MakeGenericMethod([.. open.GetGenericArguments().Select(static _ => typeof(int))]) : open;
            object?[] given = [.. method.GetParameters().Select(static p => Given(p.ParameterType))];
            object result = method.Invoke(null, given)!;
            if (ObjectsOfDotnet.OfLists.Contains(open.Name)) Assert.Equal(method.ReturnType, result.GetType());
            else Assert.True(given.Any(g => ReferenceEquals(g, result)) || (IsOfDotnet(result) && IsOfDotnet(((IEnumerable)result).GetEnumerator())), method.ToString());
            called++;
        }
        // The names are those of .NET 11, and an older one does not have all of them.
        Assert.True(called >= names.Length, $"{called} of {names.Length}");

        static object? Given(Type type)
        {
            if (type == typeof(int)) return 1;
            if (type == typeof(int[])) return new[] { 1 };
            if (type == typeof(Range)) return ..1;
            if (type == typeof(IEnumerable)) return new OwnSequence<object>();
            if (type.IsSubclassOf(typeof(Delegate))) return Expression.Lambda(type, Expression.Default(type.GetMethod("Invoke")!.ReturnType), type.GetMethod("Invoke")!.GetParameters().Select(static p => Expression.Parameter(p.ParameterType))).Compile();
            Type made = type.IsGenericType ? type.GetGenericTypeDefinition() : throw new InvalidOperationException(type.ToString());
            if (made == typeof(IOrderedEnumerable<>)) return new[] { 1 }.Order();
            return made == typeof(IEnumerable<>) ? Activator.CreateInstance(typeof(OwnSequence<>).MakeGenericType(type.GetGenericArguments())) : null;
        }
    }

    /// <summary>Whoever goes through one of these asks a class of .NET, whatever is in it.</summary>
    [Fact]
    public void The_collections_of_dotnet_go_through_themselves()
    {
        foreach (string name in ObjectsOfDotnet.Collections)
        {
            Type type = new[] { typeof(object), typeof(Stack<>), typeof(HashSet<>), typeof(SortedList) }.Select(t => t.Assembly.GetType(name)).First(static t => t is not null)!;
            if (type.IsGenericTypeDefinition) type = type.MakeGenericType([.. type.GetGenericArguments().Select(static _ => typeof(string))]);
            object made = type == typeof(string) ? "text" : type == typeof(BitArray) ? new BitArray(1) : Activator.CreateInstance(type)!;
            Assert.True(IsOfDotnet(((IEnumerable)made).GetEnumerator()), name);
        }
    }

    private static bool IsOfDotnet(object one) => one.GetType().Assembly.Location.StartsWith(Path.GetDirectoryName(typeof(object).Assembly.Location)!, StringComparison.Ordinal);
}
