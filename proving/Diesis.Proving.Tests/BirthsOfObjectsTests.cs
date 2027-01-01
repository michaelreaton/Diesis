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
using System.Runtime.CompilerServices;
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
    [InlineData("OfASharedSetter", Cost, OfAGift, NewGift)]
    [InlineData("OfAFieldSetElsewhere", OfAGift, NewGift, OfAPrice)]
    [InlineData("OfAPublicField", "Best()", Cost)]
    [InlineData("OfAPropertyThatNobodyNames", OfAGift, NewGift, OfAPrice)]
    [InlineData("OfAClassOfTheTest", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Special()")]
    [InlineData("OfAnAdapter", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Special()")]
    [InlineData("OfAMethodOfNet", Cost, OfAGift, NewGift)]
    [InlineData("OfAGenericMethodOfNet", Cost, OfAGift, NewGift)]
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
    [InlineData("OfWhatARecordAsks", "Plus.Equals(Diesis.Samples.Births.Sign)", "Plus.new(int)", "Sign.op_Equality(Diesis.Samples.Births.Sign, Diesis.Samples.Births.Sign)")]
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
    [InlineData("OfAnInterfaceTwice", OfAGift, NewGift, "Repeated.Diesis.Samples.Births.IPair<System.Int32,System.String>.Pair()", "Repeated.new()")]
    // It shows the class, but the object goes through a field to which a method writes what it is given.
    [InlineData("OfABuilder", Cost, OfAGift, NewGift)]
    [InlineData("OfACapturedParameter", Cost, OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("OfTwoThatCallEachOther", Cost, OfAGift, NewGift, OfASale, NewSale)]
    // After a thousand ways nobody asks any more which objects these are.
    [InlineData("OfVeryManyWays", Cost, OfAGift, NewGift, OfAPrice, NewPrice, OfASale, NewSale)]
    // LINQ and an iterator hand an object on. They do not say so.
    [InlineData("OfACastOfAll", Cost, OfAGift, NewGift)]
    [InlineData("OfAnOwnIterator", Cost, OfAGift, NewGift, OfAPrice, NewPrice)]
    // A delegate runs what it was made of, wherever that was.
    [InlineData("OfAKeptDelegate", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("OfADelegateOfAnUnknownObject", OfAGift, NewGift, "a delegate that the test does not make, of the type System.Func<int>")]
    [InlineData("OfADelegateMadeElsewhere", OfAGift, NewGift, "a delegate that the test does not make, of the type System.Func<int>")]
    [InlineData("OfADelegateOfTheProject", "Rule()", "Special()")]
    [InlineData("OfADelegateOfTheProjectForAnObject", "RuleOf(Diesis.Samples.Births.IItem)", NewGift, "a delegate that the test does not make, of the type System.Func<int>")]
    [InlineData("OfADelegateThroughTheProject", "Same<System.Func<int>>(System.Func<int>)", OfAGift, NewGift)]
    [InlineData("OfAMethodAsADelegate", "Best()", OfASale)]
    [InlineData("OfAnExpression", OfAPrice, OfASale, NewSale, "typeof(Diesis.Samples.Births.Price)", "a delegate that the test does not make, of the type System.Func<Diesis.Samples.Births.Price, int>")]
    // No instruction names the method itself.
    [InlineData("OfAnObjectForATypeParameter", OfAPrice, NewPrice)]
    [InlineData("OfAnAccessor", "Safe.Open(int)", "Safe.new(int)")]
    [InlineData("ByReflection", NewPrice, "typeof(Diesis.Samples.Births.Price)", "System.Reflection.MethodBase.Invoke(object, object[]), which can run any method of the project")]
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
    [InlineData("OfNoObject", Cost)]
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
    // It hands over something that nobody sees, and the constructor says what it has to be.
    [InlineData("AsksAPrice.Length", "AsksAPrice", "Price.ToString()")]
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
        AssemblyLoadContext context = LoadedCopies.New("births");
        Assembly samples = CompiledCodeSupport.LoadCopy(context, CompiledCodeSupport.Samples(optimized));
        Type tests = CompiledCodeSupport.LoadCopy(context, CompiledCodeSupport.OldTests(optimized)).GetType(Samples, throwOnError: true)!;
        tests.GetMethod("Before" + name)?.Invoke(null, []);
        var ran = (List<string>)samples.GetType(Project, throwOnError: true)!.GetField("Ran")!.GetValue(null)!;
        ran.Clear();
        tests.GetMethod(name)!.Invoke(null, []);
        return [.. ran.Distinct().Select(static m => $"{Project}.{m}")];
    }

    // ---- assemblies that are written here ---------------------------------------------------------

    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static, Hidden = MethodAttributes.Private | MethodAttributes.Static;
    private const TypeAttributes OnlyShared = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract;

    private static readonly string[] OnlyAGift = ["Gift.Cost()", "Gift.new()"], AnyItem = [.. OnlyAGift, "IItem.Cost()"];

    /// <summary>The code of the test puts a gift into a field, and nothing else. That says what the field has only as long as nobody can write to it in another way.</summary>
    [Theory]
    [InlineData("only the code with its name", true)]
    [InlineData("readonly", true)]
    [InlineData("an attribute of a test framework on the class", true)]
    [InlineData("a library that finds fields", true)]
    [InlineData("another text", true)]
    [InlineData("the size of a struct with an object", true)]
    // No false name leads to a static field. But from a reference to one, code can go on to the next.
    [InlineData("code with pointers, and the field is static", true)]
    [InlineData("an object under a false name, and the field is static", true)]
    [InlineData("a library with pointers, and the field is static", true)]
    [InlineData("a library with pointers and a reference to another field, and the field is static", false)]
    [InlineData("a reference to another field", true)]
    // Whoever gets an object can write to its public fields.
    [InlineData("public", false)]
    [InlineData("a library that can name what is private", false)]
    [InlineData("a library with an accessor", false)]
    [InlineData("readonly, and a library that can name what is private", false)]
    [InlineData("readonly, and a library with an accessor", false)]
    [InlineData("a reference to it in the method that writes to it", false)]
    [InlineData("a second method that writes to it, and nobody can follow that", false)]
    [InlineData("an attribute", false)]
    [InlineData("an attribute on the class", false)]
    [InlineData("a class for a serializer", false)]
    // .NET copies such an object from native memory, with all its fields. A static one is not a part of it.
    [InlineData("a layout for native code", false)]
    [InlineData("a layout for native code, and the field is static", true)]
    // Reflection needs the name of a field, or looks through all of them.
    [InlineData("a text with its name", false)]
    [InlineData("a text with its name in capital letters", false)]
    [InlineData("an expression tree", false)]
    [InlineData("code that sets what it finds", false)]
    [InlineData("a library that sets what it finds", false)]
    [InlineData("a library that finds fields, and one that puts them into expressions", false)]
    [InlineData("a name that is put together in an expression", false)]
    // The code has another name for the field, or for the class that it is in.
    [InlineData("code with pointers", false)]
    [InlineData("an object under a false name", false)]
    [InlineData("a struct under a false name", false)]
    [InlineData("a span that goes beyond a field", false)]
    [InlineData("the name of its own assembly", false)]
    [InlineData("a library with pointers", false)]
    [InlineData("a library that takes any object for one of its own", false)]
    public void A_field_has_what_the_code_puts_there_only_if_nobody_else_can_write_to_it(string who, bool isKnown)
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, Type price) = SaveProject(folder);
            ConstructorInfo mark = SaveMark(folder, who.Contains("test framework", StringComparison.Ordinal) ? "Xunit.CollectionAttribute" : "RowsAttribute");
            bool isStatic = who.EndsWith("static", StringComparison.Ordinal), isReadOnly = who.StartsWith("readonly", StringComparison.Ordinal);
            if (isStatic) who = who[..who.IndexOf(',', StringComparison.Ordinal)];
            if (who.StartsWith("readonly, and ", StringComparison.Ordinal)) who = who["readonly, and ".Length..];
            FieldInfo? twin = null;
            if (who == "the name of its own assembly") TwinTypesTests.InAFolder(other => SaveProgram(other, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", TypeAttributes.Public);
                twin = type.DefineField("_item", item, FieldAttributes.Public);
                type.CreateType();
            }));
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", TypeAttributes.Public | TypeAttributes.Sealed | (who == "a class for a serializer" ? (TypeAttributes)0x2000 : who == "a layout for native code" ? TypeAttributes.SequentialLayout : 0));
                FieldBuilder kept = type.DefineField("_item", item, (who == "public" || isReadOnly ? FieldAttributes.Public : FieldAttributes.Private) | (isStatic ? FieldAttributes.Static : 0) | (isReadOnly ? FieldAttributes.InitOnly : 0));
                ILGenerator begin = type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator();
                begin.Emit(OpCodes.Ldarg_0);
                begin.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                if (!isStatic) begin.Emit(OpCodes.Ldarg_0);
                begin.Emit(OpCodes.Newobj, gift.GetConstructor([])!);
                begin.Emit(isStatic ? OpCodes.Stsfld : OpCodes.Stfld, kept);
                if (who == "a reference to it in the method that writes to it")
                {
                    begin.Emit(OpCodes.Ldarg_0);
                    begin.Emit(OpCodes.Ldflda, kept);
                    begin.Emit(OpCodes.Pop);
                }
                begin.Emit(OpCodes.Ret);
                (OpCode, MemberInfo?)[] read = isStatic ? [(OpCodes.Ldsfld, kept)] : [(OpCodes.Ldarg_0, null), (OpCodes.Ldfld, kept)];
                Method(type, "Use", MethodAttributes.Public, typeof(int), [], [.. read, (OpCodes.Callvirt, item.GetMethod("Cost"))]);
                if (who == "an attribute") kept.SetCustomAttribute(new CustomAttributeBuilder(mark, [""]));
                if (who.EndsWith("on the class", StringComparison.Ordinal)) type.SetCustomAttribute(new CustomAttributeBuilder(mark, [""]));
                if (who == "code with pointers") module.SetCustomAttribute(new CustomAttributeBuilder(typeof(System.Security.UnverifiableCodeAttribute).GetConstructor([])!, []));
                if (who.Contains("text", StringComparison.Ordinal))
                {
                    ILGenerator name = type.DefineMethod("Name", Shared, typeof(string), []).GetILGenerator();
                    name.Emit(OpCodes.Ldstr, who == "another text" ? "item" : who.Contains("capital", StringComparison.Ordinal) ? "_ITEM" : "_item");
                    name.Emit(OpCodes.Ret);
                }
                MethodInfo cast = typeof(Unsafe).GetMethods().Single(static m => m.Name == "As" && m.GetGenericArguments().Length == 1), ofPlaces = typeof(Unsafe).GetMethods().Single(static m => m.Name == "As" && m.GetGenericArguments().Length == 2);
                FieldBuilder next = type.DefineField("_next", item, FieldAttributes.Private | FieldAttributes.Static);
                (OpCode, MemberInfo?)[] other = who switch
                {
                    "a reference to another field" or "a library with pointers and a reference to another field" => [(OpCodes.Ldsflda, next), (OpCodes.Pop, null)],
                    "a second method that writes to it, and nobody can follow that" => [(OpCodes.Ldnull, null), (OpCodes.Newobj, price.GetConstructor([])), (OpCodes.Stfld, kept), (OpCodes.Arglist, null), (OpCodes.Pop, null)],
                    "an expression tree" => [(OpCodes.Ldtoken, kept), (OpCodes.Pop, null)],
                    "code that sets what it finds" => [(OpCodes.Ldftn, typeof(FieldInfo).GetMethod("SetValue", [typeof(object), typeof(object)])), (OpCodes.Pop, null)],
                    "a name that is put together in an expression" => [(OpCodes.Ldftn, typeof(Expression).GetMethod("Field", [typeof(Expression), typeof(string)])), (OpCodes.Pop, null)],
                    "an object under a false name" => [(OpCodes.Ldnull, null), (OpCodes.Call, cast.MakeGenericMethod(price)), (OpCodes.Pop, null)],
                    "the size of a struct with an object" => [(OpCodes.Call, typeof(Unsafe).GetMethod("SizeOf")!.MakeGenericMethod(typeof(KeyValuePair<int, object>))), (OpCodes.Pop, null)],
                    "a struct under a false name" => [(OpCodes.Ldftn, ofPlaces.MakeGenericMethod(typeof(KeyValuePair<int, object>), typeof(KeyValuePair<int, string>))), (OpCodes.Pop, null)],
                    "a span that goes beyond a field" => [(OpCodes.Ldftn, typeof(System.Runtime.InteropServices.MemoryMarshal).GetMethod("CreateSpan")!.MakeGenericMethod(item)), (OpCodes.Pop, null)],
                    "the name of its own assembly" => [(OpCodes.Ldnull, null), (OpCodes.Newobj, price.GetConstructor([])), (OpCodes.Stfld, twin)],
                    _ => [],
                };
                if (other.Length > 0) Method(type, "Others", Shared, typeof(void), [], other);
                type.CreateType();
            });
            if (who.StartsWith("a library", StringComparison.Ordinal)) SaveBeside(folder, "Beside", who switch
            {
                "a library that sets what it finds" => typeof(FieldInfo).GetMethod("SetValueDirect"),
                "a library that can name what is private" or "a library with an accessor" or "a library with pointers" or "a library with pointers and a reference to another field" => null,
                "a library that takes any object for one of its own" => typeof(Unsafe).GetMethods().Single(static m => m.Name == "As" && m.GetGenericArguments().Length == 1).MakeGenericMethod(typeof(Version)),
                _ => typeof(Type).GetMethod("GetFields", []),
            }, who);
            if (who.EndsWith("expressions", StringComparison.Ordinal)) SaveBeside(folder, "More", typeof(Expression).GetMethod("Field", [typeof(Expression), typeof(FieldInfo)]), who);
            Assert.Equal(isKnown ? OnlyAGift : AnyItem, UsesOf(folder, "Tests.Use", "Project", "Beside", "More"));
        });

    /// <summary>Saves a library of the project that names a method, or has an attribute by which it gets what is private in others.</summary>
    private static void SaveBeside(string folder, string name, MemberInfo? names, string who) => SaveProgram(folder, name, module =>
    {
        if (who == "a library that can name what is private") ((AssemblyBuilder)module.Assembly).SetCustomAttribute(SaveMark(folder, "System.Runtime.CompilerServices.IgnoresAccessChecksToAttribute"), [1, 0, 0, 0]);
        if (who.StartsWith("a library with pointers", StringComparison.Ordinal)) module.SetCustomAttribute(new CustomAttributeBuilder(typeof(System.Security.UnverifiableCodeAttribute).GetConstructor([])!, []));
        TypeBuilder type = module.DefineType(name + "s", OnlyShared);
        if (names is not null) Method(type, "Look", Shared, typeof(void), [], (OpCodes.Ldftn, names), (OpCodes.Pop, null));
        if (who == "a library with an accessor")
        {
            MethodBuilder reach = type.DefineMethod("Reach", Shared, typeof(object).MakeByRefType(), [typeof(object)]);
            reach.SetImplementationFlags(MethodImplAttributes.InternalCall);
            reach.SetCustomAttribute(new CustomAttributeBuilder(typeof(UnsafeAccessorAttribute).GetConstructor([typeof(UnsafeAccessorKind)])!, [UnsafeAccessorKind.Field], [typeof(UnsafeAccessorAttribute).GetProperty("Name")!], ["_item"]));
        }
        type.CreateType();
    });

    /// <summary>The fields of two assemblies have the same numbers. An object from a field of the test is not taken for one from that field of the project, which has another class.</summary>
    [Fact]
    public void The_project_does_not_know_what_is_in_a_field_of_the_test()
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, Type price) = SaveProject(folder);
            MethodInfo same = null!;
            SaveProgram(folder, "Beside", module => same = WithAField(module, gift, kept => (item, [(OpCodes.Ldarg_0, null)])));
            SaveProgram(folder, "Written", module => WithAField(module, price, kept => (typeof(int), [(OpCodes.Ldsfld, kept), (OpCodes.Call, same), (OpCodes.Callvirt, item.GetMethod("Cost"))])));
            Assert.Contains("IItem.Cost()", UsesOf(folder, "Tests.Use", "Project", "Beside"));

            MethodInfo WithAField(ModuleBuilder module, Type made, Func<FieldInfo, (Type Gives, (OpCode, MemberInfo?)[] Code)> write)
            {
                TypeBuilder type = module.DefineType(module.Assembly.GetName().Name == "Written" ? "Tests" : "Shelf", OnlyShared);
                FieldBuilder kept = type.DefineField("s_kept", item, FieldAttributes.Private | FieldAttributes.Static);
                Method(type, "Fill", Shared, typeof(void), [], (OpCodes.Newobj, made.GetConstructor([])), (OpCodes.Stsfld, kept));
                (Type gives, (OpCode, MemberInfo?)[] code) = write(kept);
                Method(type, "Use", Shared, gives, gives == item ? [item] : [], code);
                return type.CreateType().GetMethod("Use")!;
            }
        });

    /// <summary>The compiler puts the variables of a lambda into an object of a class with a name that nobody can write. Code without checks in the project gets to that one only from a delegate or an expression tree, and an iterator is handed out.</summary>
    [Theory]
    [InlineData("a library with pointers", false, true)]
    [InlineData("a library that asks for targets", false, true)]
    [InlineData("a library with pointers that asks for targets", false, false)]
    [InlineData("a library with pointers", true, false)]
    [InlineData("a library that asks for targets", true, true)]
    [InlineData("a library with pointers, and an expression tree with another variable", false, false)]
    [InlineData("a library with pointers, and a reference to another variable", false, false)]
    [InlineData("code with pointers", false, true)]
    public void A_variable_of_a_lambda_is_out_of_reach_as_long_as_nobody_asks_for_its_object(string who, bool isIterator, bool isKnown)
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, _) = SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                TypeBuilder around = type.DefineNestedType("<>c__DisplayClass0_0", TypeAttributes.NestedPrivate | TypeAttributes.Sealed, typeof(object), isIterator ? [typeof(IDisposable)] : []);
                around.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
                FieldBuilder kept = around.DefineField("item", item, FieldAttributes.Public), other = around.DefineField("other", typeof(int), FieldAttributes.Public);
                if (isIterator) Method(around, "Dispose", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot, typeof(void), []);
                MethodBuilder fill = Method(type, "Fill", Hidden, typeof(void), [around], (OpCodes.Ldarg_0, null), (OpCodes.Newobj, gift.GetConstructor([])), (OpCodes.Stfld, kept));
                Method(type, "Use", Shared, typeof(int), [around], (OpCodes.Ldarg_0, null), (OpCodes.Call, fill), (OpCodes.Ldarg_0, null), (OpCodes.Ldfld, kept), (OpCodes.Callvirt, item.GetMethod("Cost")));
                if (who.Contains("expression", StringComparison.Ordinal)) Method(type, "Others", Shared, typeof(void), [], (OpCodes.Ldtoken, other), (OpCodes.Pop, null));
                if (who.Contains("reference", StringComparison.Ordinal)) Method(type, "Others", Shared, typeof(void), [around], (OpCodes.Ldarg_0, null), (OpCodes.Ldflda, other), (OpCodes.Pop, null));
                if (who == "code with pointers") module.SetCustomAttribute(new CustomAttributeBuilder(typeof(System.Security.UnverifiableCodeAttribute).GetConstructor([])!, []));
                type.CreateType();
                around.CreateType();
            });
            SaveBeside(folder, "Beside", who.EndsWith("targets", StringComparison.Ordinal) ? typeof(Delegate).GetProperty("Target")!.GetMethod : null, who);
            Assert.Equal(isKnown ? OnlyAGift : AnyItem, UsesOf(folder, "Tests.Use", "Project", "Beside"));
        });

    /// <summary>Each of these methods is one of .NET, and a field does not count any more when the code names it. One that finds a field and one that puts it into an expression do that only together.</summary>
    [Fact]
    public void Nothing_is_known_of_a_field_when_the_code_names_a_method_that_sets_fields()
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, _) = SaveProject(folder);
            string[] inExpressions = [.. CodeAssembly.FieldsInExpressions], finders = [.. CodeAssembly.FindersOfFields];
            Assert.All(CodeAssembly.SettersOfFields, name => Assert.Equal(AnyItem, UsesWith(name)));
            Assert.All(finders, name => Assert.Equal(AnyItem, UsesWith(name, "System.Linq.Expressions.Expression.Bind")));
            Assert.All(inExpressions, name => Assert.Equal(AnyItem, UsesWith(name, "System.Type.GetFields")));
            // The two lists have one method in common.
            Assert.All(inExpressions.Except(finders), name => Assert.Equal(OnlyAGift, UsesWith(name)));
            Assert.All(finders.Except(inExpressions), name => Assert.Equal(OnlyAGift, UsesWith(name)));

            string[] UsesWith(params string[] names)
            {
                SaveProgram(folder, "Written", module =>
                {
                    TypeBuilder type = module.DefineType("Tests", OnlyShared);
                    FieldBuilder kept = type.DefineField("s_item", item, FieldAttributes.Private | FieldAttributes.Static);
                    MethodBuilder keep = Method(type, "Keep", Shared, typeof(void), [], (OpCodes.Newobj, gift.GetConstructor([])), (OpCodes.Stsfld, kept));
                    Method(type, "Use", Shared, typeof(int), [], (OpCodes.Call, keep), (OpCodes.Ldsfld, kept), (OpCodes.Callvirt, item.GetMethod("Cost")));
                    Method(type, "Others", Shared, typeof(void), [], [.. names.Select(OfDotnet).SelectMany(static m => new (OpCode, MemberInfo?)[] { (m.IsConstructor ? OpCodes.Newobj : OpCodes.Ldftn, m), (OpCodes.Pop, null) })]);
                    type.CreateType();
                });
                return UsesOf(folder, "Tests.Use", "Project");
            }
        });

    /// <summary>Somebody has looked at each method of .NET that takes a field or gives one back: it is in a list, or it neither finds a field of an object nor writes to one. A new version of .NET can bring more.</summary>
    [Fact]
    public void Each_method_of_NET_that_takes_or_gives_a_field_is_known()
    {
        string[] harmless =
        [
            "System.Attribute.GetCustomAttribute", "System.Attribute.GetCustomAttributes", "System.Attribute.IsDefined", "System.ComponentModel.Design.Serialization.InstanceDescriptor..ctor",
            "System.ComponentModel.Design.Serialization.InstanceDescriptor.get_MemberInfo", "System.Linq.Expressions.Expression.ListBind", "System.Linq.Expressions.Expression.MemberBind", "System.Linq.Expressions.Expression.New",
            "System.Linq.Expressions.MemberBinding.get_Member", "System.Linq.Expressions.MemberExpression.get_Member", "System.Linq.Expressions.NewExpression.get_Members", "System.Reflection.Binder.BindToField",
            "System.Reflection.CustomAttributeData.GetCustomAttributes", "System.Reflection.CustomAttributeExtensions.GetCustomAttribute", "System.Reflection.CustomAttributeExtensions.GetCustomAttributes",
            "System.Reflection.CustomAttributeExtensions.IsDefined", "System.Reflection.CustomAttributeNamedArgument..ctor", "System.Reflection.CustomAttributeNamedArgument.get_MemberInfo",
            "System.Reflection.Emit.CustomAttributeBuilder..ctor", "System.Reflection.Emit.DynamicILInfo.GetTokenFor", "System.Reflection.Emit.ILGenerator.EmitWriteLine", "System.Reflection.Emit.ModuleBuilder.GetFieldMetadataToken",
            "System.Reflection.Emit.TypeBuilder.GetField", "System.Reflection.FieldInfo.GetFieldFromHandle", "System.Reflection.FieldInfo.get_FieldHandle", "System.Reflection.FieldInfo.op_Equality",
            "System.Reflection.FieldInfo.op_Inequality", "System.Reflection.MemberFilter.BeginInvoke", "System.Reflection.MemberFilter.Invoke", "System.Reflection.MemberInfo.HasSameMetadataDefinitionAs",
            "System.Reflection.MemberInfo.op_Equality", "System.Reflection.MemberInfo.op_Inequality", "System.Reflection.MemberInfoExtensions.GetMetadataToken", "System.Reflection.MemberInfoExtensions.HasMetadataToken",
            "System.Reflection.NullabilityInfoContext.Create", "System.Reflection.ParameterInfo.get_Member", "System.Reflection.TypeDelegator.GetMemberWithSameMetadataDefinitionAs",
            "System.Runtime.CompilerServices.RuntimeHelpers.CreateSpan", "System.Runtime.CompilerServices.RuntimeHelpers.InitializeArray", "System.Runtime.Serialization.FormatterServices.GetObjectData",
            "System.Runtime.Serialization.ISerializationSurrogateProvider2.GetCustomDataToExport", "System.Runtime.Serialization.ObjectManager.RegisterObject",
            "System.Runtime.Serialization.XPathQueryGenerator.CreateFromDataContractSerializer", "System.RuntimeFieldHandle.Equals", "System.RuntimeFieldHandle.FromIntPtr", "System.RuntimeFieldHandle.ToIntPtr",
            "System.RuntimeFieldHandle.op_Equality", "System.RuntimeFieldHandle.op_Inequality", "System.Type.GetMemberWithSameMetadataDefinitionAs",
        ];
        // These take the name of the field, or an expression with it, or they can run any code.
        string[] withoutAField =
        [
            "Microsoft.CSharp.RuntimeBinder.Binder.SetMember", "System.Linq.Expressions.Expression.Assign", "System.Linq.Expressions.Expression.MakeBinary", "System.Linq.Expressions.Expression.PropertyOrField",
            "System.Reflection.Emit.DynamicMethod..ctor", "System.Reflection.FieldInfo.SetValue", "System.Reflection.FieldInfo.SetValueDirect", "System.Reflection.IReflect.InvokeMember", "System.Reflection.TypeDelegator.InvokeMember",
            "System.Type.InvokeMember",
        ];
        string folder = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        IEnumerable<string> withAField = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!).Split(Path.PathSeparator).Where(f => Path.GetDirectoryName(f) == folder)
            .SelectMany(static f => Assembly.Load(Path.GetFileNameWithoutExtension(f)).GetExportedTypes()).SelectMany(static t => t.GetMembers(BindingFlags.Public | BindingFlags.Static | BindingFlags.Instance | BindingFlags.DeclaredOnly)).OfType<MethodBase>()
            .Where(static m => m.GetParameters().Any(static p => IsField(p.ParameterType)) || (m is MethodInfo method && IsField(method.ReturnType))).Select(static m => $"{m.DeclaringType!.FullName}.{m.Name}");
        string[] inLists = [.. CodeAssembly.SettersOfFields, .. CodeAssembly.FindersOfFields, .. CodeAssembly.FieldsInExpressions];
        Assert.Equal(withAField.Except(harmless).Union(withoutAField).Order(StringComparer.Ordinal), inLists.Distinct().Order(StringComparer.Ordinal));

        static bool IsField(Type type) => type.HasElementType ? IsField(type.GetElementType()!) : type.IsGenericType ? type.GetGenericArguments().Any(IsField) : type == typeof(FieldInfo) || type == typeof(MemberInfo) || type == typeof(RuntimeFieldHandle) || type == typeof(MemberFilter);
    }

    private static readonly string[] Libraries =
    [
        "System.Private.CoreLib", "System.Linq.Expressions", "Microsoft.CSharp", "Microsoft.VisualBasic.Core", "System.ComponentModel.TypeConverter", "System.Diagnostics.Process", "System.Runtime.InteropServices", "System.Reflection.TypeExtensions",
        "System.Runtime.Serialization.Formatters",
    ];

    /// <summary>A method of .NET by its full name.</summary>
    private static MethodBase OfDotnet(string name)
    {
        string type = name[..name.LastIndexOf('.')].TrimEnd('.');
        Type found = Libraries.Select(a => Type.GetType($"{type}, {a}")).First(static t => t is not null)!;
        // The one with an overload that takes a text is the other way to name a field in an expression.
        return found.GetMember(name[(type.Length + 1)..], BindingFlags.Public | BindingFlags.Static | BindingFlags.Instance).Cast<MethodBase>().First(static m => !m.IsGenericMethod && (m.GetParameters().All(static p => p.ParameterType != typeof(string)) || m.Name != "Field"));
    }

    /// <summary>The field of an inline array is its first element, and the code writes to all elements without naming it. The layout is one that native code cannot have.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_array_in_a_struct_has_more_than_the_code_puts_into_its_field(bool isArray)
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, _) = SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Row", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.AutoLayout, typeof(ValueType));
                if (isArray) type.SetCustomAttribute(new CustomAttributeBuilder(typeof(InlineArrayAttribute).GetConstructor([typeof(int)])!, [2]));
                FieldBuilder first = type.DefineField("_first", item, FieldAttributes.Private);
                MethodBuilder fill = Method(type, "Fill", MethodAttributes.Public, typeof(void), [], (OpCodes.Ldarg_0, null), (OpCodes.Newobj, gift.GetConstructor([])), (OpCodes.Stfld, first));
                Method(type, "Use", MethodAttributes.Public, typeof(int), [], (OpCodes.Ldarg_0, null), (OpCodes.Call, fill), (OpCodes.Ldarg_0, null), (OpCodes.Ldfld, first), (OpCodes.Callvirt, item.GetMethod("Cost")));
                type.CreateType();
            });
            Assert.Equal(isArray ? AnyItem : OnlyAGift, UsesOf(folder, "Row.Use", "Project"));
        });

    /// <summary>Code that says of an object that it is of a class, where nobody checks it. Then nothing that stands in the test can be believed.</summary>
    [Theory]
    [InlineData("of an object")]
    [InlineData("of a struct")]
    [InlineData("at the address of an object")]
    [InlineData("at the address of a struct")]
    public void An_old_test_with_an_unchecked_cast_cannot_be_read(string what)
        => TwinTypesTests.InAFolder(folder =>
        {
            (_, Type gift, Type price) = SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                FieldInfo ofGifts = OnlyOne("OfGift", gift), ofPrices = OnlyOne("OfPrice", price);
                MethodInfo cast = typeof(Unsafe).GetMethods().Single(m => m.Name == "As" && m.GetGenericArguments().Length == (what == "of a struct" ? 2 : 1));
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                MethodBuilder use = type.DefineMethod("Use", Shared, typeof(int), []);
                ILGenerator writer = use.GetILGenerator();
                LocalBuilder one = writer.DeclareLocal(what.EndsWith("struct", StringComparison.Ordinal) ? ofGifts.DeclaringType! : gift);
                if (what == "of an object") writer.Emit(OpCodes.Ldloc, one);
                else writer.Emit(OpCodes.Ldloca, one);
                if (what.StartsWith("at", StringComparison.Ordinal)) writer.Emit(OpCodes.Conv_U);
                else writer.Emit(OpCodes.Call, what == "of a struct" ? cast.MakeGenericMethod(ofGifts.DeclaringType!, ofPrices.DeclaringType!) : cast.MakeGenericMethod(price));
                if (what == "at the address of an object") writer.Emit(OpCodes.Ldind_Ref);
                if (what.EndsWith("struct", StringComparison.Ordinal))
                {
                    writer.Emit(OpCodes.Ldobj, ofPrices.DeclaringType!);
                    writer.Emit(OpCodes.Ldfld, ofPrices);
                }
                writer.Emit(OpCodes.Callvirt, price.GetMethod("Cost")!);
                writer.Emit(OpCodes.Ret);
                type.CreateType();

                FieldInfo OnlyOne(string name, Type of)
                {
                    TypeBuilder around = module.DefineType(name, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
                    FieldBuilder only = around.DefineField("Only", of, FieldAttributes.Public);
                    around.CreateType();
                    return only;
                }
            });
            Assert.Throws<NotModeledException>(() => UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>.NET runs the method with the same name on what it is given. When nobody knows what that is, it can be each one of the project, and one line stands for more than twelve.</summary>
    [Theory]
    [InlineData("System.Object.Equals", "object, object", 2)]
    [InlineData("System.Convert.ToString", "object", 2)]
    [InlineData("System.Convert.ToString", "object", 13)]
    public void What_NET_runs_with_the_same_name_on_an_unknown_object_can_be_any_of_the_project(string name, string parameters, int classes)
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo called = Type.GetType(name[..name.LastIndexOf('.')])!.GetMethod(name.Split('.')[^1], [.. parameters.Split(", ").Select(static _ => typeof(object))])!, runs = typeof(object).GetMethod(called.Name, BindingFlags.Public | BindingFlags.Instance)!;
            MethodInfo any = null!;
            SaveProgram(folder, "Project", module =>
            {
                for (int i = 0; i < classes; i++)
                {
                    TypeBuilder word = module.DefineType($"Word{i}", TypeAttributes.Public);
                    word.DefineDefaultConstructor(MethodAttributes.Public);
                    Method(word, runs.Name, MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, runs.ReturnType, [.. runs.GetParameters().Select(static p => p.ParameterType)], (OpCodes.Ldnull, null));
                    word.CreateType();
                }
                TypeBuilder type = module.DefineType("Words", OnlyShared);
                FieldBuilder kept = type.DefineField("Kept", typeof(object), FieldAttributes.Public | FieldAttributes.Static);
                Method(type, "Any", Shared, typeof(object), [], (OpCodes.Ldsfld, kept));
                any = type.CreateType().GetMethod("Any")!;
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, called.ReturnType, [], [(OpCodes.Call, any), .. called.GetParameters().Skip(1).Select(static _ => (OpCodes.Ldnull, (MemberInfo?)null)), (OpCodes.Call, called)]);
                Method(type, "Hand", Shared, typeof(nint), [], (OpCodes.Ldftn, called));
                Method(type, "Say", Shared, called.ReturnType, [], [.. called.GetParameters().Select(static _ => (OpCodes.Ldnull, (MemberInfo?)null)), (OpCodes.Call, called)]);
                type.CreateType();
            });
            string[] all = classes > 12 ? [$"{name}({parameters}) for an object that the test does not make, and {classes} methods of the project can run there"]
                : [.. Enumerable.Range(0, classes).Select(i => $"Word{i}.{runs.Name}({(runs.GetParameters().Length > 0 ? "object" : "")})")];
            Assert.Equal([.. all, "Words.Any()"], UsesOf(folder, "Tests.Use", "Project"));
            // A delegate gets its object from others.
            Assert.Equal(all, UsesOf(folder, "Tests.Hand", "Project"));
            // There is no method of null.
            Assert.Empty(UsesOf(folder, "Tests.Say", "Project"));
        });

    /// <summary>
    /// A comparer of .NET asks the first of its two objects, and no other comparer. The text of a number has nothing to do with a class of the project, and that of a <c>new object()</c> has not either. With a culture, <c>Convert</c> asks the
    /// object for a text with a format, and gives null for the format.
    /// </summary>
    [Fact]
    public void What_NET_runs_with_the_same_name_is_not_every_method_that_looks_like_it()
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo any = null!;
            ConstructorInfo made = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder word = module.DefineType("Word", TypeAttributes.Public, typeof(object), [typeof(IFormattable)]);
                MethodAttributes open = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot | MethodAttributes.HideBySig;
                word.DefineDefaultConstructor(MethodAttributes.Public);
                Method(word, "Equals", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(bool), [typeof(object)], (OpCodes.Ldc_I4_0, null));
                Method(word, "ToString", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(string), [], (OpCodes.Ldnull, null));
                Method(word, "ToString", open, typeof(string), [typeof(string), typeof(IFormatProvider)], (OpCodes.Ldnull, null));
                made = word.CreateType().GetConstructor([])!;
                TypeBuilder rule = module.DefineType("Rule", TypeAttributes.Public, typeof(object), [typeof(IEqualityComparer)]);
                Method(rule, "Equals", open, typeof(bool), [typeof(object), typeof(object)], (OpCodes.Ldc_I4_0, null));
                Method(rule, "GetHashCode", open, typeof(int), [typeof(object)], (OpCodes.Ldc_I4_0, null));
                rule.CreateType();
                TypeBuilder type = module.DefineType("Words", OnlyShared);
                FieldBuilder kept = type.DefineField("Kept", typeof(object), FieldAttributes.Public | FieldAttributes.Static);
                Method(type, "Any", Shared, typeof(object), [], (OpCodes.Ldsfld, kept));
                any = type.CreateType().GetMethod("Any")!;
            });
            Type comparer = typeof(EqualityComparer<object>);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Compare", Shared, typeof(bool), [], (OpCodes.Call, comparer.GetProperty("Default")!.GetMethod), (OpCodes.Call, any), (OpCodes.Ldnull, null), (OpCodes.Callvirt, comparer.GetMethod("Equals", [typeof(object), typeof(object)])));
                Method(type, "Say", Shared, typeof(string), [], (OpCodes.Newobj, made), (OpCodes.Pop, null), (OpCodes.Ldc_I4_5, null), (OpCodes.Call, typeof(Convert).GetMethod("ToString", [typeof(int)])));
                Method(type, "SayNothing", Shared, typeof(string), [], (OpCodes.Newobj, typeof(object).GetConstructor([])), (OpCodes.Call, typeof(Convert).GetMethod("ToString", [typeof(object)])));
                Method(type, "SayInAWay", Shared, typeof(string), [], (OpCodes.Call, any), (OpCodes.Ldnull, null), (OpCodes.Call, typeof(Convert).GetMethod("ToString", [typeof(object), typeof(IFormatProvider)])));
                type.CreateType();
            });
            Assert.Equal(["Word.Equals(object)", "Words.Any()"], UsesOf(folder, "Tests.Compare", "Project"));
            Assert.Equal(["Word.new()"], UsesOf(folder, "Tests.Say", "Project"));
            Assert.Empty(UsesOf(folder, "Tests.SayNothing", "Project"));
            Assert.Contains("Word.ToString(string, System.IFormatProvider)", UsesOf(folder, "Tests.SayInAWay", "Project"));
        });

    /// <summary>These run a method, an accessor or a constructor that they find by its name or by its type. Nobody reads off the code which one that is.</summary>
    [Fact]
    public void An_old_test_that_gets_to_a_method_by_reflection_can_run_any_method()
        => TwinTypesTests.InAFolder(folder =>
        {
            SaveProject(folder);
            string[] names =
            [
                "Microsoft.CSharp.RuntimeBinder.Binder.BinaryOperation", "Microsoft.CSharp.RuntimeBinder.Binder.Convert", "Microsoft.CSharp.RuntimeBinder.Binder.GetIndex", "Microsoft.CSharp.RuntimeBinder.Binder.GetMember",
                "Microsoft.CSharp.RuntimeBinder.Binder.Invoke", "Microsoft.CSharp.RuntimeBinder.Binder.InvokeConstructor", "Microsoft.CSharp.RuntimeBinder.Binder.InvokeMember", "Microsoft.CSharp.RuntimeBinder.Binder.IsEvent",
                "Microsoft.CSharp.RuntimeBinder.Binder.SetIndex", "Microsoft.CSharp.RuntimeBinder.Binder.SetMember", "Microsoft.CSharp.RuntimeBinder.Binder.UnaryOperation", "Microsoft.VisualBasic.CompilerServices.LateBinding.LateGet",
                "Microsoft.VisualBasic.CompilerServices.NewLateBinding.LateCall", "Microsoft.VisualBasic.CompilerServices.NewLateBinding.LateGet", "Microsoft.VisualBasic.CompilerServices.NewLateBinding.LateIndexSet",
                "Microsoft.VisualBasic.CompilerServices.NewLateBinding.LateSet", "Microsoft.VisualBasic.CompilerServices.Versioned.CallByName", "Microsoft.VisualBasic.Interaction.CallByName", "System.Activator.CreateInstance",
                "System.Activator.CreateInstanceFrom", "System.AppDomain.CreateInstance", "System.AppDomain.CreateInstanceAndUnwrap", "System.AppDomain.CreateInstanceFrom", "System.AppDomain.CreateInstanceFromAndUnwrap",
                "System.AppDomain.ExecuteAssembly", "System.AppDomain.ExecuteAssemblyByName", "System.ComponentModel.Design.Serialization.InstanceDescriptor.Invoke", "System.ComponentModel.EventDescriptor.AddEventHandler",
                "System.ComponentModel.EventDescriptor.RemoveEventHandler", "System.ComponentModel.PropertyDescriptor.CanResetValue", "System.ComponentModel.PropertyDescriptor.GetValue", "System.ComponentModel.PropertyDescriptor.ResetValue",
                "System.ComponentModel.PropertyDescriptor.SetValue", "System.ComponentModel.PropertyDescriptor.ShouldSerializeValue", "System.ComponentModel.TypeDescriptor.CreateInstance", "System.Delegate.DynamicInvoke",
                "System.Diagnostics.Process.Start", "System.Reflection.Assembly.CreateInstance", "System.Reflection.ConstructorInfo.Invoke", "System.Reflection.ConstructorInvoker.Invoke", "System.Reflection.EventInfo.AddEventHandler",
                "System.Reflection.EventInfo.RemoveEventHandler", "System.Reflection.IReflect.InvokeMember", "System.Reflection.MethodBase.Invoke", "System.Reflection.MethodInvoker.Invoke", "System.Reflection.PropertyInfo.GetValue",
                "System.Reflection.PropertyInfo.SetValue", "System.Reflection.TypeDelegator.InvokeMember", "System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor",
                "System.Runtime.CompilerServices.RuntimeHelpers.RunModuleConstructor", "System.Type.InvokeMember",
            ];
            Assert.All(names, name =>
            {
                var runs = (MethodInfo)OfDotnet(name);
                SaveProgram(folder, "Written", module =>
                {
                    TypeBuilder type = module.DefineType("Tests", OnlyShared);
                    (OpCode, MemberInfo?)[] given = [.. Enumerable.Repeat((OpCodes.Ldnull, (MemberInfo?)null), runs.GetParameters().Length + (runs.IsStatic ? 0 : 1))];
                    Method(type, "Use", Shared, runs.ReturnType, [], [.. given, (runs.IsVirtual ? OpCodes.Callvirt : OpCodes.Call, runs)]);
                    type.CreateType();
                });
                Assert.Contains(UsesOf(folder, "Tests.Use", "Project"), use => use.StartsWith(name + "(", StringComparison.Ordinal) && use.EndsWith("), which can run any method of the project", StringComparison.Ordinal));
            });
        });

    /// <summary>Such a test can read each field of the project, and no method of it runs then.</summary>
    [Theory]
    [InlineData("GetRawConstantValue")]
    [InlineData("GetValue")]
    [InlineData("GetValueDirect")]
    [InlineData("SetValue")]
    [InlineData("SetValueDirect")]
    public void An_old_test_that_gets_to_a_field_by_reflection_can_use_any_field(string name)
        => TwinTypesTests.InAFolder(folder =>
        {
            SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                MethodInfo reads = typeof(FieldInfo).GetMethods().First(m => m.Name == name);
                Method(type, "Use", Shared, reads.ReturnType, [typeof(FieldInfo)], [(OpCodes.Ldarg_0, null), .. reads.GetParameters().Select(static _ => (OpCodes.Ldnull, (MemberInfo?)null)), (OpCodes.Callvirt, reads)]);
                type.CreateType();
            });
            string use = Assert.Single(UsesOf(folder, "Tests.Use", "Project"));
            Assert.StartsWith($"System.Reflection.FieldInfo.{name}(", use, StringComparison.Ordinal);
            Assert.EndsWith("), which can find any field of the project", use, StringComparison.Ordinal);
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
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(int), [price], (OpCodes.Ldarg_0, null), (OpCodes.Callvirt, price.GetMethod("Cost")));
                type.CreateType();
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
    /// <param name="write">Writes the types.</param>
    private static void SaveProgram(string folder, string name, Action<ModuleBuilder> write)
    {
        var assembly = new PersistedAssemblyBuilder(new AssemblyName(name), typeof(object).Assembly);
        write(assembly.DefineDynamicModule(name));
        assembly.Save(Path.Combine(folder, name + ".dll"));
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
            if (made == typeof(IOrderedEnumerable<>)) return Enumerable.Repeat(1, 1).Order();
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
