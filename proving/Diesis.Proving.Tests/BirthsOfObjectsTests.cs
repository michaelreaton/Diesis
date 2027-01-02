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
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using System.Threading;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Which method a call runs depends on the class of the object. An old test says it only where its code shows how the object was made. Each sample is also run here, and what it runs has to be in its list.
/// </summary>
public class BirthsOfObjectsTests
{
    private const string Project = "Diesis.Samples.Births", Samples = "Diesis.Samples.OldTests.BirthsOfObjects";

    private const string OfAGift = "Gift.Cost()", OfAPrice = "Price.Cost()", OfASale = "Sale.Cost()", NewGift = "Gift.new()", NewPrice = "Price.new()", NewSale = "Sale.new()";

    /// <summary>Stands for what each item has for the method, and the method of the interface itself.</summary>
    private const string AnyItem = "every item";

    private static readonly string[] s_ofAnyItem = ["IItem.Cost()", OfAGift, OfAPrice, OfASale];

    private const string AnObject = "an object that the test does not make, of the type ", ADelegate = "a delegate that the test does not make, of the type ", Anything = " can run any method";

    /// <summary>
    /// The list for an old test, and what the test runs, also after another one. What nobody has looked at is in the list by its own name, and then no theorem takes the place of the test.
    /// </summary>
    [Theory]
    // The code names an interface, and the object comes from somewhere else. Each class that has the interface can be the one.
    [InlineData("OfASharedSetter", AnyItem, NewGift)]
    [InlineData("OfAFieldSetElsewhere", AnyItem, NewGift)]
    [InlineData("OfAPublicField", AnyItem, "Best()")]
    [InlineData("OfAPropertyThatNobodyNames", AnyItem, NewGift)]
    [InlineData("OfAClassOfTheTest", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Many.Count()", "Special()")]
    [InlineData("OfAnAdapter", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Many.Count()", "Special()")]
    [InlineData("OfWhatTheProjectMakes", AnyItem, "Best()")]
    [InlineData("OfAReadonlyField", AnyItem, "Best()")]
    [InlineData("OfALambda", AnyItem, "Best()")]
    [InlineData("AcrossAnAwait", AnyItem, "Best()")]
    [InlineData("OfABuilder", AnyItem, NewGift)]
    [InlineData("OfACapturedParameter", AnyItem, NewGift, NewPrice)]
    [InlineData("OfTwoThatCallEachOther", AnyItem, NewGift, NewSale)]
    [InlineData("OfVeryManyWays", AnyItem, NewGift, NewPrice, NewSale)]
    [InlineData("OfAnArrayOfItsOwn", AnyItem, NewGift, "Price.ToString()", NewSale)]
    [InlineData("OfACastOfAll", AnyItem, NewGift)]
    [InlineData("OfAnOwnIterator", AnyItem, NewGift, "Price.ToString()", NewPrice)]
    [InlineData("OfAMethodAsADelegate", AnyItem, "Best()")]
    // The project gets a list, and can put another object into it. What its parameter is called does not matter.
    [InlineData("OfAListOfItsOwnClass", AnyItem, NewGift, "Load<Shelf>(Shelf)")]
    [InlineData("OfAnArrayForATypeParameter", AnyItem, "Fill<!!0>(!!0)", NewGift, "Price.ToString()")]
    [InlineData("OfAListGivenAsSomethingToRead", AnyItem, NewGift, "Price.ToString()", "Reset(System.Collections.Generic.IEnumerable<IItem>)")]
    [InlineData("OfAListOfAnything", "Put(System.Collections.IList)", AnObject + "object")]
    [InlineData("OfASwappedVariable", AnyItem, "Best()", "Swap(System.Func<int>)")]
    [InlineData("OfAFieldSetByReflection", AnyItem, NewGift)]
    // The place says nothing of what is in it. So the object is asked for everything when it gets there.
    [InlineData("OfAPlaceForAnything", "Price.ToString()", NewPrice)]
    [InlineData("OfAPlaceBehindAReference", "Price.ToString()", NewPrice)]
    [InlineData("OfAFieldOfNet", "Price.ToString()", NewPrice)]
    [InlineData("OfATable", "Price.ToString()", NewPrice)]
    [InlineData("OfAnArgumentForAnything", "Price.ToString()", NewPrice)]
    // .NET asks the fields of a struct that has no method of its own.
    [InlineData("OfAStructWithNothingOfItsOwn", "Amount.CompareTo(Amount)", "Amount.Equals(Amount)", "Amount.Equals(object)", "Amount.GetHashCode()", "Amount.new(int)", "Ticket.new(Amount)")]
    // The type says something about the object, and it can be of a class below.
    [InlineData("OfAListOfItself", "Leaf.Size()", "Node.Size()", "Node.new()")]
    [InlineData("OfAListOfItselfForAnotherType", "Branch.Size()", "Root()", "Tree<IItem>.Size()")]
    [InlineData("OfAReaderOfEverything", "IReads<string>.Read(string)", "ReadsAll.Read(object)", "ReadsWords.Read(string)", "ReadsWords.new()")]
    [InlineData("OfATypeParameter", "Price.ToString()", NewPrice)]
    [InlineData("OfAnInterfaceTwice", OfAGift, NewGift, "IPair<int, string>.Pair()", "Repeated.IPair<System.Int32,System.String>.Pair()", "Repeated.new()")]
    // .NET asks what it is given in each way that it knows.
    [InlineData("OfWhatAPairAsks", "Amount.CompareTo(Amount)", "Amount.Equals(Amount)", "Amount.Equals(object)", "Amount.GetHashCode()", "Amount.new(int)")]
    [InlineData("OfWhatARecordAsks", "Minus.Equals(Minus)", "Minus.Equals(Sign)", "Minus.Equals(object)", "Plus.Equals(Plus)", "Plus.Equals(Sign)", "Plus.Equals(object)", "Plus.new(int)", "Sign.Equals(Sign)", "Sign.op_Equality(Sign, Sign)")]
    [InlineData("OfWhatAListAsks", "Amount.CompareTo(Amount)", "Amount.Equals(Amount)", "Amount.Equals(object)", "Amount.GetHashCode()", "Amount.new(int)")]
    [InlineData("OfWhatASequenceAsks", "Amount.CompareTo(Amount)", "Amount.Equals(Amount)", "Amount.Equals(object)", "Amount.GetHashCode()", "Amount.new(int)", AnObject + "!0", AnObject + "System.Array", AnObject + "System.Collections.Generic.EqualityComparer<!0>")]
    [InlineData("OfAWriter", "Letters.Write(char)", "Letters.get_Encoding()", "Letters.new()", AnObject + "System.Text.Encoding")]
    // The class has the method of the interface from .NET, and that one calls the class.
    [InlineData("OfALine", "ILine.WriteLine" + Anything, "ILine.WriteLine(char)", "Letters.Write(char)", "Letters.get_Encoding()", "Line()", AnObject + "System.Text.Encoding")]
    [InlineData("OfWhatALambdaGives", "Week.GetEnumerator()", "Week.System.Collections.IEnumerable.GetEnumerator()", "Week.new()", AnObject + "System.Collections.Generic.IEnumerator<int>", AnObject + "System.Collections.IEnumerator")]
    // What goes on when somebody walks through a sequence, or ends it, is not seen where that is done.
    [InlineData("OfAnIterator", "Stock.Read()", "Stock.new()", "Week.GetEnumerator()", AnObject + "!0", AnObject + "System.Collections.Generic.IEnumerable<int>")]
    [InlineData("OfAnyNumbers", "Stock.get_Numbers()", "Stock.new()", AnObject + "System.Collections.Generic.IEnumerable<int>")]
    [InlineData("OfALocalIterator", "Stock.Inside()", "Week.GetEnumerator()", AnObject + "!0", AnObject + "System.Collections.Generic.IEnumerable<int>")]
    [InlineData("OfAnAsyncIterator", "Lost.get_Message()", "Stock.get_Later()", "System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture" + Anything, "System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw" + Anything, AnObject + "System.Collections.Generic.IAsyncEnumerable<int>", AnObject + "System.Collections.Generic.IAsyncEnumerator<int>", AnObject + "System.Runtime.ExceptionServices.ExceptionDispatchInfo")]
    [InlineData("OfSomethingToClose", "Open()", OfAPrice, NewPrice, "Special()", AnObject + "System.IDisposable")]
    // A delegate runs what it was made of, wherever that was.
    [InlineData("OfAKeptDelegate", OfAGift, NewGift, ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateOfAnUnknownObject", OfAGift, NewGift, ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateMadeElsewhere", OfAGift, NewGift, ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateOfTheProject", "Rule()", ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateOfTheProjectForAnObject", NewGift, "RuleOf(IItem)", ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateThroughTheProject", OfAGift, NewGift, "Same<System.Func<int>>(System.Func<int>)", ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateOfADelegate", "Rule()", ADelegate + "System.Func<int>")]
    [InlineData("OfTheInvokeOfADelegate", "Rule()", ADelegate + "System.Func<int>")]
    [InlineData("OfAnArrayOfDelegates", "Rule()", ADelegate + "System.Func<int>")]
    [InlineData("OfADelegateForTheProject", "Ask(System.Delegate)", "Rule()", ADelegate + "System.Func<int>")]
    [InlineData("OfAnActionForNet", "Bell()", ADelegate + "System.Action")]
    [InlineData("OfALambdaForEachType", OfAGift, NewGift, NewPrice, "System.Activator.CreateInstance<Gift>" + Anything, ADelegate + "System.Func<int>")]
    [InlineData("OfALambdaInALoop", OfAGift, NewGift)]
    [InlineData("OfLambdasInTwoLoops", OfAGift, NewGift)]
    [InlineData("OfALambdaInALambda", OfAGift, NewGift)]
    [InlineData("OfALambdaInAnAsyncLoop", OfAGift, NewGift)]
    [InlineData("OfALambdaInAGenericLoop", OfAGift, NewGift)]
    [InlineData("OfAnExpression", OfAPrice, OfASale, NewSale, "typeof(Price)", "System.Linq.Expressions.Expression.Call" + Anything, "System.Linq.Expressions.Expression.Lambda<System.Func<Price, int>>" + Anything, "System.Linq.Expressions.Expression.Parameter" + Anything, "System.Linq.Expressions.Expression<System.Func<Price, int>>.Compile" + Anything, "System.Reflection.MethodBase.GetMethodFromHandle" + Anything, ADelegate + "System.Func<Price, int>", "an object that the test does not make", AnObject + "System.Linq.Expressions.Expression", AnObject + "System.Linq.Expressions.Expression<System.Func<Price, int>>", AnObject + "System.Linq.Expressions.MethodCallExpression", AnObject + "System.Linq.Expressions.ParameterExpression", AnObject + "System.Reflection.MethodInfo")]
    // No instruction names the method itself.
    [InlineData("OfAnObjectForATypeParameter", OfAPrice, NewPrice, OfASale, "System.Activator.CreateInstance<Price>" + Anything)]
    [InlineData("OfAnAccessor", "Safe.Open(int)", "Safe.new(int)")]
    // Nobody has made these structs, and no call is given one.
    [InlineData("OfAnArrayOfEmptyStructs", "Amount.CompareTo(Amount)", "Amount.Equals(Amount)", "Amount.Equals(object)", "Amount.GetHashCode()")]
    [InlineData("OfAStructThatNetMakes", "Amount.CompareTo(Amount)", "Amount.Equals(Amount)", "Amount.Equals(object)", "Amount.GetHashCode()")]
    // .NET calls what it asks of a type argument.
    [InlineData("OfWhatATypeArgumentMustHave", "Step.get_Size()", "Step.new(int)", "Step.op_Addition(Step, Step)")]
    // The class has the method of the interface, and gives something of its own.
    [InlineData("OfWhatAnInterfaceOfNetGives", "Week.GetEnumerator()", "Week.new()", AnObject + "System.Collections.Generic.IEnumerator<int>")]
    // What the project gives has the name of a class of .NET, and can be of one below it.
    [InlineData("OfAClassBelowOneOfNet", "Chance()", "Dice.Next(int)")]
    // .NET asks the object that is behind the memory.
    [InlineData("OfMemoryOfTheProject", "Part()", "Room.Dispose(bool)", "Room.GetSpan()", "Room.Pin(int)", "Room.Unpin()", AnObject + "System.Buffers.MemoryHandle")]
    // An exception of .NET asks the one that is in it.
    [InlineData("OfAnExceptionInAnother", "Lose()", "Lost.get_Message()")]
    [InlineData("OfWhatAnAccessorGives", "Safe.Hidden()", AnObject + "object")]
    [InlineData("OfAnAccessorToAVirtualMethod", OfAPrice, OfASale, NewSale)]
    [InlineData("OfAStructWithABeginning", "Limit..cctor()", "Limit.get_Most()")]
    // These find a method, and the code does not say which.
    [InlineData("OfAMethodOfNet", AnyItem, NewGift, "Price.ToString()", "System.WeakReference<IItem>.TryGetTarget" + Anything, "System.WeakReference<IItem>.new" + Anything)]
    [InlineData("OfAGenericMethodOfNet", AnyItem, NewGift, "Price.ToString()", "System.Text.Json.Nodes.JsonValue.Create<IItem>" + Anything, "System.Text.Json.Nodes.JsonValue.TryGetValue<IItem>" + Anything, AnObject + "System.Text.Json.Nodes.JsonValue")]
    [InlineData("OfAMethodWithMoreParameters", "Reader()", "System.ComponentModel.TypeConverter.ConvertFrom" + Anything, AnObject + "System.ComponentModel.TypeConverter", AnObject + "object")]
    [InlineData("ByReflection", "Price.ToString()", NewPrice, "typeof(Price)", "System.Reflection.MethodBase.Invoke" + Anything, "System.Type.GetMethod" + Anything, AnObject + "System.Reflection.MethodInfo", AnObject + "object")]
    [InlineData("ByAnInterfaceOfReflection", "Price.ToString()", NewPrice, "typeof(Price)", "System.Reflection.IReflect.InvokeMember" + Anything, AnObject + "object")]
    [InlineData("ByADynamicCall", NewPrice, "Microsoft.CSharp.RuntimeBinder.Binder.InvokeMember" + Anything, "Microsoft.CSharp.RuntimeBinder.CSharpArgumentInfo.Create" + Anything, "System.Runtime.CompilerServices.CallSite<System.Func<System.Runtime.CompilerServices.CallSite, object, object>>.Create" + Anything, ADelegate + "System.Func<System.Runtime.CompilerServices.CallSite, object, object>", AnObject + "System.Runtime.CompilerServices.CallSiteBinder", AnObject + "object")]
    [InlineData("ByADescription", "Sized.new()", "typeof(Sized)", "System.ComponentModel.PropertyDescriptor.GetValue" + Anything, "System.ComponentModel.PropertyDescriptorCollection.get_Item" + Anything, "System.ComponentModel.TypeDescriptor.GetProperties" + Anything, AnObject + "System.ComponentModel.PropertyDescriptor", AnObject + "System.ComponentModel.PropertyDescriptorCollection", AnObject + "object")]
    [InlineData("ByADescriptionOfItsType", "typeof(Sized)", "System.ComponentModel.TypeDescriptor.CreateInstance" + Anything, AnObject + "object")]
    [InlineData("ByTheNameOfAnEvent", "typeof(Diesis.Samples.Births)", "System.Reflection.EventInfo.AddEventHandler" + Anything, "System.Type.GetEvent" + Anything, AnObject + "System.Reflection.EventInfo")]
    [InlineData("ByTheHandleOfAClass", "typeof(Started)", "System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor" + Anything, "System.Type.get_TypeHandle" + Anything)]
    [InlineData("ByTheMarksOfAClass", "typeof(Marked)", "System.Reflection.MemberInfo.GetCustomAttributes" + Anything)]
    // Two objects lie in one place, and each has the type of the other.
    [InlineData("OfTwoFieldsInOnePlace", OfAPrice, NewSale, "OfTwoFieldsInOnePlace(), which cannot be followed, since it has Both, in which objects lie in one place")]
    [InlineData("OfTwoStructsInOnePlace", OfAGift, NewGift, NewPrice, "OfTwoStructsInOnePlace(), which cannot be followed, since it has BothInside, in which objects lie in one place")]
    public void What_an_old_test_runs_is_in_its_list(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] uses = ListOf(optimized, [name], null), ran = Run(optimized, name);
            Assert.Equal(InFull(used), uses);
            Assert.NotEmpty(ran);
            Assert.All(ran, method => Assert.True(uses.Contains(method) || uses.Any(static u => u.EndsWith(Anything, StringComparison.Ordinal) || u.Contains(" that the test does not make", StringComparison.Ordinal) || u.Contains("cannot be followed", StringComparison.Ordinal)), method));
        }
    }

    /// <summary>The same for old tests that do not run here.</summary>
    [Theory]
    // Who runs the test gives it the pair.
    [InlineData("OfAnyPair", "IPair<int, string>.Pair()", "Repeated.IPair<System.Int32,System.String>.Pair()")]
    // The list ends, and where it does, nobody can tell the type any more.
    [InlineData("OfRowsWithoutAnEnd", "Row<!!0>.Count()", "Row<!!0>.Rows()", "Row<int>.new()", "Row`1.Count()", "Row`1.Rows()")]
    // The framework makes the object of such a class, too, and nobody sees with what.
    [InlineData("AsksOne.AskTwice", AnyItem)]
    // There is no object, and then the type still says what there could be.
    [InlineData("OfNoObject", AnyItem)]
    // The cast says that a gift is a price. .NET does not check it, and promises nothing about what runs.
    [InlineData("OfAnUncheckedCast", NewGift, OfAPrice, OfASale, "System.Runtime.CompilerServices.Unsafe.As<Price>" + Anything, AnObject + "object")]
    // The code is for every type.
    [InlineData("OfAnyNew", "System.Activator.CreateInstance<!!0>" + Anything, AnObject + "!!0", "new !!0" + Anything)]
    [InlineData("OfANewObjectOfNet", "System.Activator.CreateInstance<System.ComponentModel.Container>" + Anything, AnObject + "System.ComponentModel.Container", AnObject + "object", "new System.ComponentModel.Container" + Anything)]
    // The name of the field is a text, and nobody has looked at what .NET keeps there.
    [InlineData("OfAnAccessorToNet", "MajorOf" + Anything)]
    // What .NET gets by way of an `out` is as unknown as what the method gives back.
    [InlineData("OfWhatTheProjectWritesForNet", "Anything.TryGetMember(System.Dynamic.GetMemberBinder, object&)", "Anything.new()", AnObject + "object")]
    [InlineData("OfAStaticMethod", "System.Numerics.IAdditionOperators<!!0, !!0, !!0>.op_Addition" + Anything, AnObject + "!!0")]
    // .NET runs the finalizer later, or not at all.
    [InlineData("OfAnObjectWithAnEnd", "Held.Finalize()", "Held.new()")]
    // .NET does not do this any more. But the code says it.
    [InlineData("OfADelegateForLater", "Rule()", "System.Func<int>.BeginInvoke" + Anything)]
    public void A_list_has_what_the_code_of_an_old_test_says(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Equal(InFull(used), ListOf(optimized, [name], null));
    }

    private static string[] InFull(string[] used) => [.. used.SelectMany(static u => u == AnyItem ? s_ofAnyItem : [u]).Order(StringComparer.Ordinal)];

    /// <summary>Most of them are methods of the samples, and stand here without the type around them. Of a method that can run any other, the parameters are left out.</summary>
    private static string Short(string use)
    {
        const string Whole = ", which can run any method of the project";
        use = use.Replace(Project + ".", "", StringComparison.Ordinal).Replace(Samples + ".", "", StringComparison.Ordinal);
        return use.EndsWith(Whole, StringComparison.Ordinal) ? use[..use.IndexOf('(', StringComparison.Ordinal)] + Anything : use;
    }

    /// <summary>When very many methods can run, the list has one line for them. It names none that could be mistaken for the one that runs.</summary>
    [Fact]
    public void A_list_has_one_line_for_every_text_of_a_project()
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] uses = ListOf(optimized, ["OfAConstraint"], null);
            Assert.Equal(AnObject + "!!0", uses[1]);
            Assert.StartsWith("System.Object.ToString() of an object that the test does not make, and ", uses[0], StringComparison.Ordinal);
            Assert.Equal(2, uses.Length);
        }
    }

    /// <summary>A framework calls a test with what it wants, also when nothing but the code of the test can call the method.</summary>
    [Theory]
    [InlineData("Text")]
    [InlineData("TextOfAReference")]
    [InlineData("TextOfAPair")]
    public void Nobody_knows_what_a_framework_hands_to_a_test(string name)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Contains(AnObject + "object", ListOf(optimized, [$"Repeats.{name}"], ["RepeatsOnce"]));
    }

    /// <summary>The code of the test does not call these methods itself, or not alone. Whoever else does, hands over what they want.</summary>
    [Theory]
    [InlineData("OfAComparerOfTheTest")]
    [InlineData("OfAVirtualMethodForOthers")]
    public void Nobody_knows_what_others_hand_to_a_method_of_the_test(string name)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Contains(AnObject + "object", ListOf(optimized, [name], null));
    }

    /// <summary>Who runs the test alone does not see what it does after another one has put something else there. Who reads the code sees each object that can be there, and needs no such entry.</summary>
    [Theory]
    [InlineData("OfAnItem", "Item")]
    [InlineData("OfAList", "s_items")]
    [InlineData("OfAnArray", "s_array")]
    [InlineData("OfARule", "s_rule")]
    [InlineData("OfOtherNumbers", "s_otherNumbers")]
    [InlineData("OfAPair", "s_pair")]
    [InlineData("OfAnotherPrice", "s_otherPrice")]
    // Nobody knows which type it is, or a class that has the interface.
    [InlineData("OfATypeParameter", "Place`1.One")]
    [InlineData("OfNobody", "s_nobody")]
    // The project has a class that can be behind it.
    [InlineData("OfAMemory", "s_memory")]
    [InlineData("OfAnotherList", "s_list")]
    // There is always the same object, and something else can be in it.
    [InlineData("OfAnObjectOfTheProject", "s_stock")]
    [InlineData("OfAnObjectOfTheTest", "s_shelf")]
    [InlineData("OfABag", "s_bag")]
    [InlineData("OfAnOldList", "s_oldList")]
    // The code at the field does not say which object it is, or what the object has been given.
    [InlineData("OfAReadonlyItem", "s_best")]
    [InlineData("OfAnything", "s_anything")]
    [InlineData("OfAChosenPrice", "s_chosen")]
    [InlineData("OfAComparer", "s_compared")]
    [InlineData("OfALazyNumber", "s_lazy")]
    [InlineData("OfAChangedPrice", "Changed.Price")]
    [InlineData("OfARuleOfAnObject", "s_ruleOfAPrice")]
    [InlineData("OfAMethodOfAnObject", "s_ruleOfAStock")]
    [InlineData("OfAMethodOfAChosenObject", "s_chosenRule")]
    [InlineData("OfARuleOfSomebody", "s_givenRule")]
    // Here it does, and nobody can put anything into that one.
    [InlineData("OfANewPrice", null)]
    [InlineData("OfAGate", null)]
    [InlineData("OfATag", null)]
    [InlineData("OfNumbersByName", null)]
    [InlineData("OfAReadonlyRule", null)]
    // Another one runs the same.
    [InlineData("OfAListOfOneClass", null)]
    [InlineData("OfAnObjectOfOneClass", null)]
    [InlineData("OfNumbersAndTexts", null)]
    // The compiler keeps something there, and no other test can put anything else into it.
    [InlineData("OfALambda", null)]
    [InlineData("OfADynamicCall", null)]
    public void What_another_test_can_have_left_is_named_when_the_test_runs_alone(string name, string? left)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string tests = CompiledCodeSupport.OldTests(optimized);
            using CodeLibrary library = CodeLibrary.Beside(tests);
            CodeAssembly own = library.Open(tests);
            MethodDefinitionHandle test = Assert.Single(CodeModels.Find(own, $"Diesis.Samples.OldTests.LeftBehind.{name}")).Handle;
            Assert.Equal(left ?? "", string.Join(", ", Left(true).Select(static t => t.Replace("what another test has left in Diesis.Samples.OldTests.LeftBehind.", "", StringComparison.Ordinal))));
            Assert.Empty(Left(false));

            string[] Left(bool runsAlone) => [.. ReplacedTest.Read(own, [test], [], static n => n == "Diesis.Samples", [], null, runsAlone).Select(static u => u.Text).Where(static t => t.Contains("has left", StringComparison.Ordinal))];
        }
    }

    /// <summary>A test can stand in a class above the one whose object runs it. What another class below has in place of a method counts, too, though it does not run then: the code of the test does not say which class it is.</summary>
    [Theory]
    [InlineData("Suite.Test", "OfPrices", OfAGift, NewGift, OfAPrice, NewPrice, "Special()")]
    [InlineData("Suite.Test", "OfSpecials", OfAGift, NewGift, OfAPrice, NewPrice, "Special()")]
    [InlineData("Suite.Test", "OfPrices OfSpecials", OfAGift, NewGift, OfAPrice, NewPrice, "Special()")]
    // The framework makes the fixture as well, and hands it over.
    [InlineData("WithAFixture.Cost", "WithAFixture", AnyItem, "Best()")]
    // It hands over something that nobody sees, and the constructor says what it has to be.
    [InlineData("AsksAPrice.Length", "AsksAPrice", "Price.ToString()")]
    public void The_object_of_a_test_is_of_the_class_that_the_framework_names(string name, string classes, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] of = classes.Split(' ');
            Assert.Equal(InFull(used), ListOf(optimized, [.. of.Select(_ => name)], of));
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
        return [.. ReplacedTest.Read(own, found, objects, static n => n == "Diesis.Samples", []).Where(static u => u.IsUnread || !u.Text.StartsWith("Diesis.Samples.", StringComparison.Ordinal) || u.Text.StartsWith(Project + ".", StringComparison.Ordinal)).Select(static u => Short(u.Text)).Order(StringComparer.Ordinal)];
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
        return [.. ran.Distinct().Select(Short)];
    }

    // ---- assemblies that are written here ---------------------------------------------------------

    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static, Hidden = MethodAttributes.Private | MethodAttributes.Static;
    private const TypeAttributes OnlyShared = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract;

    /// <summary>The code puts a gift into a field, and nothing else. But reflection can write to each one, and so can another assembly to one that is `readonly`. So a field has what its type allows, whatever the code of the test says.</summary>
    [Theory]
    [InlineData(FieldAttributes.Private)]
    [InlineData(FieldAttributes.Private | FieldAttributes.InitOnly)]
    [InlineData(FieldAttributes.Private | FieldAttributes.Static)]
    [InlineData(FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly)]
    public void A_field_has_what_its_type_allows(FieldAttributes attributes)
        => TwinTypesTests.InAFolder(folder =>
        {
            (Type item, Type gift, _) = SaveProject(folder);
            bool isStatic = (attributes & FieldAttributes.Static) != 0;
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", TypeAttributes.Public | TypeAttributes.Sealed);
                FieldBuilder kept = type.DefineField("_item", item, attributes);
                ILGenerator begin = (isStatic ? type.DefineTypeInitializer() : type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [])).GetILGenerator();
                if (!isStatic)
                {
                    begin.Emit(OpCodes.Ldarg_0);
                    begin.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                    begin.Emit(OpCodes.Ldarg_0);
                }
                begin.Emit(OpCodes.Newobj, gift.GetConstructor([])!);
                begin.Emit(isStatic ? OpCodes.Stsfld : OpCodes.Stfld, kept);
                begin.Emit(OpCodes.Ret);
                (OpCode, MemberInfo?)[] read = isStatic ? [(OpCodes.Ldsfld, kept)] : [(OpCodes.Ldarg_0, null), (OpCodes.Ldfld, kept)];
                Method(type, "Use", MethodAttributes.Public, typeof(int), [], [.. read, (OpCodes.Callvirt, item.GetMethod("Cost"))]);
                type.CreateType();
            });
            // The type initializer runs before the test. The object of the test is not made here.
            Assert.Equal([OfAGift, .. isStatic ? [NewGift] : Array.Empty<string>(), "IItem.Cost()", OfAPrice], UsesOf(folder, "Tests.Use", "Project"));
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

    /// <summary>C# writes none of these. Each puts an object under the name of another class, where the code says nothing about it, so nothing that stands in the method can be believed.</summary>
    [Theory]
    [InlineData("a reference written through a pointer", "an address as a number")]
    [InlineData("a struct written through a pointer", "an address as a number")]
    [InlineData("an object read through a pointer", "an address as a number")]
    [InlineData("a struct written to the place of another one", "what is at the address in a pointer")]
    [InlineData("a field of another struct", "a field of OfGift in an object of another type")]
    [InlineData("a price called as a gift", "an object of another type in place of Gift")]
    [InlineData("a delegate of a number", "a delegate for an unknown address")]
    [InlineData("memory of its own for another method", "an address as a number")]
    [InlineData("a jump to another method", "the instruction Jmp")]
    public void Code_that_no_compiler_writes_cannot_be_followed(string what, string reason)
        => TwinTypesTests.InAFolder(folder =>
        {
            (_, Type gift, Type price) = SaveProject(folder);
            SaveProgram(folder, "Written", module =>
            {
                FieldInfo ofGifts = OnlyOne("OfGift", gift), ofPrices = OnlyOne("OfPrice", price);
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                MethodBuilder other = Method(type, "Other", Hidden, gift, [], (OpCodes.Ldnull, null));
                ILGenerator writer = type.DefineMethod("Use", Shared, what.StartsWith("a jump", StringComparison.Ordinal) ? gift : typeof(int), []).GetILGenerator();
                switch (what)
                {
                    case "a reference written through a pointer":
                        LocalBuilder one = writer.DeclareLocal(gift);
                        writer.Emit(OpCodes.Ldloca, one);
                        writer.Emit(OpCodes.Conv_U);
                        writer.Emit(OpCodes.Newobj, price.GetConstructor([])!);
                        writer.Emit(OpCodes.Stind_Ref);
                        writer.Emit(OpCodes.Ldloc, one);
                        break;
                    case "a struct written through a pointer" or "a struct written to the place of another one":
                        LocalBuilder of = writer.DeclareLocal(ofGifts.DeclaringType!), from = writer.DeclareLocal(ofPrices.DeclaringType!);
                        writer.Emit(OpCodes.Ldloca, of);
                        if (what == "a struct written through a pointer") writer.Emit(OpCodes.Conv_U);
                        writer.Emit(OpCodes.Ldloc, from);
                        writer.Emit(OpCodes.Stobj, ofPrices.DeclaringType!);
                        writer.Emit(OpCodes.Ldloc, of);
                        writer.Emit(OpCodes.Ldfld, ofGifts);
                        break;
                    case "an object read through a pointer":
                        writer.Emit(OpCodes.Ldloca, writer.DeclareLocal(price));
                        writer.Emit(OpCodes.Conv_U);
                        writer.Emit(OpCodes.Ldind_Ref);
                        break;
                    case "a field of another struct":
                        writer.Emit(OpCodes.Ldloca, writer.DeclareLocal(ofPrices.DeclaringType!));
                        writer.Emit(OpCodes.Ldfld, ofGifts);
                        break;
                    case "a price called as a gift":
                        writer.Emit(OpCodes.Newobj, price.GetConstructor([])!);
                        break;
                    case "memory of its own for another method":
                        writer.Emit(OpCodes.Ldc_I4_8);
                        writer.Emit(OpCodes.Conv_U);
                        writer.Emit(OpCodes.Localloc);
                        writer.Emit(OpCodes.Call, typeof(Marshal).GetMethod("ReadIntPtr", [typeof(nint)])!);
                        writer.Emit(OpCodes.Pop);
                        writer.Emit(OpCodes.Ldnull);
                        break;
                    case "a delegate of a number":
                        writer.Emit(OpCodes.Ldnull);
                        writer.Emit(OpCodes.Ldc_I4_0);
                        writer.Emit(OpCodes.Conv_I);
                        writer.Emit(OpCodes.Newobj, typeof(Action).GetConstructors()[0]);
                        writer.Emit(OpCodes.Pop);
                        writer.Emit(OpCodes.Ldnull);
                        break;
                    default:
                        writer.Emit(OpCodes.Jmp, other);
                        break;
                }
                if (!what.StartsWith("a jump", StringComparison.Ordinal)) writer.Emit(OpCodes.Callvirt, gift.GetMethod("Cost")!);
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
            Assert.Contains($"Tests.Use(), which cannot be followed, since it has {reason}", UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>The project gives a list, and the assertion gives it back with the type that it has. Nobody has looked at what is in it.</summary>
    [Fact]
    public void What_an_assertion_gives_back_is_what_it_was_given()
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo stock = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Shop", OnlyShared);
                Method(type, "Stock", Shared, typeof(object), [], (OpCodes.Ldnull, null));
                stock = type.CreateType().GetMethod("Stock")!;
            });
            File.Copy(typeof(Assert).Assembly.Location, Path.Combine(folder, Path.GetFileName(typeof(Assert).Assembly.Location)));
            MethodInfo isType = typeof(Assert).GetMethods().Single(static m => m.Name == "IsType" && m.IsGenericMethod && m.GetParameters().Length == 1);
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(string), [], (OpCodes.Call, stock), (OpCodes.Call, isType.MakeGenericMethod(typeof(List<object>))), (OpCodes.Ldc_I4_0, null),
                    (OpCodes.Callvirt, typeof(List<object>).GetMethod("get_Item")), (OpCodes.Callvirt, typeof(object).GetMethod("ToString")));
                type.CreateType();
            });
            Assert.Equal(["Shop.Stock()", AnObject + "object"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>No code of the test says that it runs, as with <c>[ModuleInitializer]</c>.</summary>
    [Fact]
    public void What_runs_when_the_test_is_loaded_is_in_its_list()
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo stock = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Shop", OnlyShared);
                Method(type, "Stock", Shared, typeof(void), []);
                stock = type.CreateType().GetMethod("Stock")!;
            });
            SaveProgram(folder, "Written", module =>
            {
                ILGenerator writer = module.DefineGlobalMethod(".cctor", Hidden | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, typeof(void), []).GetILGenerator();
                writer.Emit(OpCodes.Call, stock);
                writer.Emit(OpCodes.Ret);
                module.CreateGlobalFunctions();
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(void), []);
                type.CreateType();
            });
            Assert.Equal(["Shop.Stock()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>It is in a library of another language, and nobody reads that one.</summary>
    [Fact]
    public void A_method_of_the_test_without_code_can_do_anything()
        => TwinTypesTests.InAFolder(folder =>
        {
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                MethodBuilder other = type.DefinePInvokeMethod("Other", "other", Hidden | MethodAttributes.PinvokeImpl, CallingConventions.Standard, typeof(void), [], CallingConvention.Winapi, CharSet.Ansi);
                Method(type, "Use", Shared, typeof(void), [], (OpCodes.Call, other));
                type.CreateType();
            });
            Assert.Equal(["Tests.Other(), which has no code here"], UsesOf(folder, "Tests.Use"));
        });

    /// <summary>No call hands the list over. But the project can put something into it as soon as it has it in a field.</summary>
    [Fact]
    public void What_gets_into_a_field_of_the_project_is_handed_to_it()
        => TwinTypesTests.InAFolder(folder =>
        {
            FieldInfo things = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Shop", OnlyShared);
                type.DefineField("Things", typeof(List<object>), FieldAttributes.Public | FieldAttributes.Static);
                things = type.CreateType().GetField("Things")!;
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(string), [], (OpCodes.Newobj, typeof(List<object>).GetConstructor([])), (OpCodes.Dup, null), (OpCodes.Stsfld, things), (OpCodes.Ldc_I4_0, null),
                    (OpCodes.Callvirt, typeof(List<object>).GetMethod("get_Item")), (OpCodes.Callvirt, typeof(object).GetMethod("ToString")));
                type.CreateType();
            });
            Assert.Equal([AnObject + "object", "the field Shop.Things"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>.NET calls the method of the package, which has code that nobody reads here. That code can call the one that the class of the project has in place of another.</summary>
    [Fact]
    public void Code_of_a_package_calls_the_methods_that_a_class_has_from_there()
        => TwinTypesTests.InAFolder(folder =>
        {
            const MethodAttributes InPlace = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig;
            Type above = null!, mine = null!;
            SaveProgram(folder, "Package", module =>
            {
                TypeBuilder type = module.DefineType("Above", TypeAttributes.Public);
                type.DefineDefaultConstructor(MethodAttributes.Public);
                MethodBuilder hook = Method(type, "Hook", InPlace | MethodAttributes.NewSlot, typeof(string), [], (OpCodes.Ldnull, null));
                Method(type, "ToString", InPlace, typeof(string), [], (OpCodes.Ldarg_0, null), (OpCodes.Callvirt, hook));
                above = type.CreateType();
            });
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Mine", TypeAttributes.Public, above);
                type.DefineDefaultConstructor(MethodAttributes.Public);
                Method(type, "Hook", InPlace, typeof(string), [], (OpCodes.Ldnull, null));
                mine = type.CreateType();
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(string), [], (OpCodes.Newobj, mine.GetConstructor([])), (OpCodes.Call, typeof(string).GetMethod("Concat", [typeof(object)])));
                type.CreateType();
            });
            Assert.Equal(["Mine.Hook()", "Mine.new()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>An assembly can name code in a mark of its own, which FluentAssertions runs as soon as somebody asks it for the first time.</summary>
    [Theory]
    [InlineData("")]
    [InlineData("Written")]
    [InlineData("Project")]
    public void A_mark_of_an_assembly_can_name_code_for_the_assertions(string marked)
        => TwinTypesTests.InAFolder(folder =>
        {
            const string Key = "00240000048000009400000006020000002400005253413100040000010001002d25ff515c85b13ba08f61d466cff5d80a7f28ba197bbf8796085213e7a3406f970d2a4874932fed35db546e89af2da88c194bf1b7f7ac70de7988c78406f7629c547283061282a825616eb7eb48a9514a7570942936020a9bb37dca9ff60b778309900851575614491c6d25018fadb75828f4c7a17bf2d7dc86e7b6eafc5d8f";
            MethodInfo should = null!;
            ConstructorInfo mark = null!;
            TwinTypesTests.Save(folder, WithKey("FluentAssertions", Key), module =>
            {
                TypeBuilder type = module.DefineType("FluentAssertions.Extensibility.AssertionEngineInitializerAttribute", TypeAttributes.Public, typeof(Attribute));
                type.DefineDefaultConstructor(MethodAttributes.Public);
                mark = type.CreateType().GetConstructor([])!;
                type = module.DefineType("FluentAssertions.AssertionExtensions", OnlyShared);
                Method(type, "Should", Shared, typeof(void), []);
                should = type.CreateType().GetMethod("Should")!;
            });
            SaveProgram(folder, "Project", module => Mark(module, "Project"));
            SaveProgram(folder, "Written", module =>
            {
                Mark(module, "Written");
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(void), [], (OpCodes.Call, should));
                type.CreateType();
            });
            Assert.Equal(marked.Length == 0 ? [] : ["FluentAssertions.AssertionExtensions.Should(), which can run any method of the project"], UsesOf(folder, "Tests.Use", "Project"));

            void Mark(ModuleBuilder module, string name)
            {
                if (name == marked) ((AssemblyBuilder)module.Assembly).SetCustomAttribute(mark, [1, 0, 0, 0]);
            }
        });

    /// <summary>To compare two types, TUnit looks for a conversion that one of them has.</summary>
    [Theory]
    [InlineData("IsEqualTo", 1)]
    [InlineData("IsEqualTo", 2)]
    [InlineData("IsNotEqualTo", 2)]
    public void An_assertion_about_two_types_finds_code_by_itself(string name, int types)
        => TwinTypesTests.InAFolder(folder =>
        {
            const string Key = "0024000004800000940000000602000000240000525341310004000001000100698a70398fa0b2230c5a72e3bd9d56b48f809f6173e49a19fbb942d621be93ad48c5566b47b28faabc359b9ad3ff4e00bbdea88f5bdfa250f391fedd28182b2e37b55d429c0151a42a98ea7a5821818cd15a79fef9903e8607a88304cf3e0317bf86ec96e32e1381535a6582251e5a6eed40b5a3ed82bc444598b1269cce57a7";
            MethodInfo compare = null!;
            TwinTypesTests.Save(folder, WithKey("TUnit.Assertions", Key), module =>
            {
                TypeBuilder type = module.DefineType("TUnit.Assertions.Extensions.Comparing", OnlyShared);
                MethodBuilder method = Method(type, name, Shared, typeof(void), []);
                method.DefineGenericParameters([.. Enumerable.Range(0, types).Select(static i => $"T{i}")]);
                compare = type.CreateType().GetMethod(name)!;
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(void), [], (OpCodes.Call, compare.MakeGenericMethod([.. Enumerable.Repeat(typeof(int), types)])));
                type.CreateType();
            });
            Assert.Equal(types == 1 ? [] : [$"TUnit.Assertions.Extensions.Comparing.{name}<int, int>(), which can run any method of the project"], UsesOf(folder, "Tests.Use"));
        });

    private static AssemblyName WithKey(string name, string key)
    {
        var whole = new AssemblyName(name);
        whole.SetPublicKey(Convert.FromHexString(key));
        return whole;
    }

    /// <summary>No method names what an object of such a class runs, since a cast asks the object itself. So it can be in the place of every object.</summary>
    [Theory]
    [InlineData("IDynamicInterfaceCastable")]
    [InlineData("DynamicInterfaceCastableImplementation")]
    [InlineData("ComImport")]
    public void An_object_can_say_when_it_runs_which_interfaces_it_has(string how)
        => TwinTypesTests.InAFolder(folder =>
        {
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Changing", how switch
                {
                    "ComImport" => TypeAttributes.Public | TypeAttributes.Import,
                    "IDynamicInterfaceCastable" => TypeAttributes.Public,
                    _ => TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract,
                });
                if (how == "DynamicInterfaceCastableImplementation") type.SetCustomAttribute(new CustomAttributeBuilder(typeof(DynamicInterfaceCastableImplementationAttribute).GetConstructor([])!, []));
                if (how == "IDynamicInterfaceCastable")
                {
                    type.AddInterfaceImplementation(typeof(IDynamicInterfaceCastable));
                    foreach (MethodInfo asked in typeof(IDynamicInterfaceCastable).GetMethods().Where(static m => m.IsAbstract))
                        Method(type, asked.Name, MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig, asked.ReturnType, [.. asked.GetParameters().Select(static p => p.ParameterType)], (OpCodes.Ldnull, null), (OpCodes.Throw, null));
                }
                type.CreateType();
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(void), []);
                type.CreateType();
            });
            Assert.Equal(["an object of Changing, which says at run time what it is"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>The project throws the exception, and no code hands it over. But whoever catches it can ask it: here xUnit wants to know the name of the parameter.</summary>
    [Fact]
    public void Whoever_catches_an_exception_can_ask_it()
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo sell = null!;
            Type wrong = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Wrong", TypeAttributes.Public, typeof(ArgumentException));
                type.DefineDefaultConstructor(MethodAttributes.Public);
                Method(type, "get_ParamName", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(string), [], (OpCodes.Ldnull, null));
                wrong = type.CreateType();
                type = module.DefineType("Shop", OnlyShared);
                Method(type, "Sell", Shared, typeof(void), [], (OpCodes.Newobj, wrong.GetConstructor([])), (OpCodes.Throw, null));
                sell = type.CreateType().GetMethod("Sell")!;
            });
            File.Copy(typeof(Assert).Assembly.Location, Path.Combine(folder, Path.GetFileName(typeof(Assert).Assembly.Location)));
            MethodInfo throws = typeof(Assert).GetMethods().Single(static m => m.Name == "Throws" && m.IsGenericMethod && m.GetParameters() is [{ } name, { } code] && name.ParameterType == typeof(string) && code.ParameterType == typeof(Action));
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(void), [], (OpCodes.Ldnull, null), (OpCodes.Ldnull, null), (OpCodes.Ldftn, sell), (OpCodes.Newobj, typeof(Action).GetConstructors()[0]), (OpCodes.Call, throws.MakeGenericMethod(wrong)), (OpCodes.Pop, null));
                type.CreateType();
            });
            Assert.Equal(["Shop.Sell()", "Wrong.get_ParamName()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>A task of the project says itself in which context it goes on, and nothing in the test names that.</summary>
    [Fact]
    public void A_task_of_the_project_can_go_on_in_a_context_of_the_project()
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo later = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Desk", TypeAttributes.Public, typeof(SynchronizationContext));
                type.DefineDefaultConstructor(MethodAttributes.Public);
                Method(type, "Post", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(void), [typeof(SendOrPostCallback), typeof(object)]);
                type.CreateType();
                type = module.DefineType("Shop", OnlyShared);
                Method(type, "Later", Shared, typeof(Task), [], (OpCodes.Ldnull, null));
                later = type.CreateType().GetMethod("Later")!;
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(void), [], (OpCodes.Call, later), (OpCodes.Callvirt, typeof(Task).GetMethod("Wait", [])!));
                type.CreateType();
            });
            Assert.Equal(["Desk.Post(System.Threading.SendOrPostCallback, object)", "Shop.Later()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>A class of the project can have the name of a number, and an interface for the one is not the interface for the other.</summary>
    [Fact]
    public void An_object_with_an_interface_for_two_types_of_one_name_has_it_twice()
        => TwinTypesTests.InAFolder(folder =>
        {
            Type choice = null!, twin = null!, both = null!;
            SaveProgram(folder, "Project", module =>
            {
                twin = module.DefineType("int", TypeAttributes.Public).CreateType();
                TypeBuilder open = module.DefineType("IChoice`1", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
                open.DefineGenericParameters("T");
                open.DefineMethod("Value", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot | MethodAttributes.HideBySig, typeof(int), []);
                choice = open.CreateType();
                TypeBuilder type = module.DefineType("Both", TypeAttributes.Public);
                type.DefineDefaultConstructor(MethodAttributes.Public);
                foreach ((string name, Type of) in new[] { ("OfANumber", typeof(int)), ("OfATwin", twin) })
                {
                    Type filled = choice.MakeGenericType(of);
                    type.AddInterfaceImplementation(filled);
                    type.DefineMethodOverride(Method(type, name, MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot | MethodAttributes.HideBySig, typeof(int), [], (OpCodes.Ldc_I4_1, null)),
                        TypeBuilder.GetMethod(filled, choice.GetMethod("Value")!));
                }
                both = type.CreateType();
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                foreach ((string name, Type of) in new[] { ("UseANumber", typeof(int)), ("UseATwin", twin) })
                    Method(type, name, Shared, typeof(int), [], (OpCodes.Newobj, both.GetConstructor([])), (OpCodes.Callvirt, TypeBuilder.GetMethod(choice.MakeGenericType(of), choice.GetMethod("Value")!)));
                type.CreateType();
            });
            Assert.Contains("Both.OfANumber()", UsesOf(folder, "Tests.UseANumber", "Project"));
            Assert.Contains("Both.OfATwin()", UsesOf(folder, "Tests.UseATwin", "Project"));
        });

    /// <summary>A class can stand as far below another one as somebody wants.</summary>
    [Fact]
    public void A_class_far_below_has_its_own_method()
        => TwinTypesTests.InAFolder(folder =>
        {
            const int Many = 120;
            Type top = null!;
            SaveProgram(folder, "Project", module =>
            {
                Type above = typeof(object);
                for (int i = 0; i <= Many; i++)
                {
                    TypeBuilder type = module.DefineType($"Level{i}", TypeAttributes.Public, above);
                    type.DefineDefaultConstructor(MethodAttributes.Public);
                    if (i is 0 or Many) Method(type, "Cost", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig | (i == 0 ? MethodAttributes.NewSlot : 0), typeof(int), [], (OpCodes.Ldc_I4_1, null));
                    above = type.CreateType();
                    if (i == 0) top = above;
                }
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(int), [top], (OpCodes.Ldarg_0, null), (OpCodes.Callvirt, top.GetMethod("Cost")));
                type.CreateType();
            });
            Assert.Equal(["Level0.Cost()", $"Level{Many}.Cost()"], UsesOf(folder, "Tests.Use", "Project"));
        });

    /// <summary>More than thirty are one line. Nobody proves something about each.</summary>
    [Theory]
    [InlineData(30, false)]
    [InlineData(31, false)]
    [InlineData(30, true)]
    [InlineData(31, true)]
    public void A_list_names_what_can_run_as_long_as_it_is_short(int classes, bool isForNet)
        => TwinTypesTests.InAFolder(folder =>
        {
            Type first = typeof(object);
            SaveProgram(folder, "Project", module =>
            {
                for (int i = 0; i < classes; i++)
                {
                    TypeBuilder word = module.DefineType($"Word{i}", TypeAttributes.Public, first);
                    word.DefineDefaultConstructor(MethodAttributes.Public);
                    Method(word, "ToString", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.HideBySig, typeof(string), [], (OpCodes.Ldnull, null));
                    Type made = word.CreateType();
                    if (i == 0 && isForNet) first = made;
                }
            });
            SaveProgram(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Tests", OnlyShared);
                Method(type, "Use", Shared, typeof(string), [first], (OpCodes.Ldarg_0, null), isForNet ? (OpCodes.Call, typeof(string).GetMethod("Concat", [typeof(object)])) : (OpCodes.Callvirt, typeof(object).GetMethod("ToString")));
                type.CreateType();
            });
            string[] uses = UsesOf(folder, "Tests.Use", "Project");
            string inOneLine = $"{(isForNet ? "Word0 for .NET or a package" : "System.Object.ToString() of an object that the test does not make")}, and {classes} methods of the project can run there";
            Assert.Equal(classes > 30 ? [inOneLine] : [.. Enumerable.Range(0, classes).Select(static i => $"Word{i}.ToString()").Order(StringComparer.Ordinal)], uses.Where(static u => u.Contains("ToString", StringComparison.Ordinal) || u.Contains(" and ", StringComparison.Ordinal)));
            Assert.Equal(!isForNet, uses.Contains(AnObject + "object"));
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

    /// <summary>
    /// The compiler lets the object that has the variables of a lambda keep the delegate, too, when the method makes it again and again. What is there is known when it can only be the lambda of this object. Code of a person can look
    /// almost the same.
    /// </summary>
    [Theory]
    [InlineData("the compiler's", true)]
    [InlineData("the same in another method", true)]
    [InlineData("another method of the object", false)]
    [InlineData("read by somebody else", false)]
    [InlineData("through a reference", false)]
    [InlineData("a class of a person", false)]
    [InlineData("a field for everybody", false)]
    [InlineData("a static field", false)]
    [InlineData("kept in another field", false)]
    [InlineData("asked the other way round", false)]
    [InlineData("for another object", false)]
    [InlineData("another object is asked", false)]
    [InlineData("an object that a method gives", false)]
    [InlineData("a method of the class above", false)]
    [InlineData("a method for another type", false)]
    [InlineData("made after a jump", false)]
    [InlineData("a jump into the question", false)]
    [InlineData("more behind the new one", false)]
    [InlineData("another variable is read", false)]
    public void A_lambda_that_its_object_keeps_is_known_when_nobody_can_put_another_one_there(string way, bool isKnown)
        => TwinTypesTests.InAFolder(folder =>
        {
            MethodInfo price = null!;
            SaveProgram(folder, "Project", module =>
            {
                TypeBuilder type = module.DefineType("Shop", OnlyShared);
                Method(type, "Price", Shared, typeof(int), [], (OpCodes.Ldc_I4_5, null));
                price = type.CreateType().GetMethod("Price")!;
            });
            SaveProgram(folder, "Written", module => WriteKept(module, way, price));
            Assert.Equal(["Shop.Price()", .. isKnown ? Array.Empty<string>() : [ADelegate + "System.Func<int>"]], UsesOf(folder, "Tests.Use", "Project"));
        });

    private static void WriteKept(ModuleBuilder module, string way, MethodInfo price)
    {
        const MethodAttributes OfObject = MethodAttributes.Assembly | MethodAttributes.HideBySig;
        ConstructorInfo make = typeof(Func<int>).GetConstructors()[0];
        bool isGeneric = way == "a method for another type";
        TypeBuilder above = module.DefineType("Above", TypeAttributes.Public);
        above.DefineDefaultConstructor(MethodAttributes.Public);
        MethodInfo ofAbove = Method(above, "Lambda", OfObject, typeof(int), [], (OpCodes.Call, price));
        above.CreateType();
        TypeBuilder type = module.DefineType("Variables", TypeAttributes.Public, above), tests = module.DefineType("Tests", OnlyShared);
        if (isGeneric) type.DefineGenericParameters("T");
        if (way != "a class of a person") type.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
        ConstructorInfo begin = type.DefineDefaultConstructor(MethodAttributes.Public);
        FieldInfo kept = type.DefineField("Kept", typeof(Func<int>), way switch { "a field for everybody" => FieldAttributes.Public, "a static field" => FieldAttributes.Assembly | FieldAttributes.Static, _ => FieldAttributes.Assembly }),
            alsoKept = type.DefineField("AlsoKept", typeof(Func<int>), FieldAttributes.Assembly);
        MethodInfo lambda = way == "a method of the class above" ? ofAbove : Method(type, "Lambda", OfObject, typeof(int), [], (OpCodes.Call, price)), another = Method(type, "Another", OfObject, typeof(int), [], (OpCodes.Call, price));
        Type exactly = type;
        if (isGeneric)
        {
            exactly = type.MakeGenericType(typeof(int));
            (begin, kept, lambda) = (TypeBuilder.GetConstructor(exactly, begin), TypeBuilder.GetField(exactly, kept), TypeBuilder.GetMethod(type.MakeGenericType(typeof(string)), lambda));
        }
        MethodBuilder gives = Method(tests, "Give", Shared, exactly, [], (OpCodes.Newobj, begin));
        ILGenerator code = tests.DefineMethod("Use", Shared, typeof(int), [typeof(int)]).GetILGenerator();
        LocalBuilder one = code.DeclareLocal(exactly), two = code.DeclareLocal(exactly), made = code.DeclareLocal(typeof(Func<int>)), other = code.DeclareLocal(typeof(Func<int>));
        code.Emit(OpCodes.Newobj, begin);
        code.Emit(OpCodes.Stloc, one);
        code.Emit(OpCodes.Newobj, begin);
        code.Emit(OpCodes.Stloc, two);
        Ask(code, lambda, one, made, way == "kept in another field" ? alsoKept : kept);
        code.Emit(OpCodes.Callvirt, typeof(Func<int>).GetMethod("Invoke")!);
        code.Emit(OpCodes.Ret);
        switch (way)
        {
            case "the same in another method" or "another method of the object" or "kept in another field":
                code = tests.DefineMethod("Again", Shared, typeof(Delegate), [exactly]).GetILGenerator();
                (one, made) = (code.DeclareLocal(exactly), code.DeclareLocal(typeof(Func<int>)));
                Ask(code, way == "another method of the object" ? another : lambda, one, made, kept);
                code.Emit(OpCodes.Ret);
                break;
            case "read by somebody else" or "through a reference":
                Method(tests, "Read", Shared, typeof(void), [exactly], (OpCodes.Ldarg_0, null), (way == "through a reference" ? OpCodes.Ldflda : OpCodes.Ldfld, kept), (OpCodes.Pop, null));
                break;
            case "made after a jump":
                code = tests.DefineMethod("Jump", Shared, typeof(void), [exactly, typeof(Func<int>)]).GetILGenerator();
                made = code.DeclareLocal(typeof(Func<int>));
                Label isMade = code.DefineLabel();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldarg_1);
                code.Emit(OpCodes.Ldarg_1);
                code.Emit(OpCodes.Brtrue_S, isMade);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldftn, lambda);
                code.Emit(OpCodes.Newobj, make);
                code.MarkLabel(isMade);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stloc, made);
                code.Emit(OpCodes.Stfld, kept);
                code.Emit(OpCodes.Ret);
                break;
        }
        type.CreateType();
        tests.CreateType();

        void Ask(ILGenerator code, MethodInfo method, LocalBuilder one, LocalBuilder made, FieldInfo into)
        {
            Label isThere = code.DefineLabel(), isAsked = code.DefineLabel();
            if (way == "a jump into the question")
            {
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Brtrue_S, isAsked);
                code.Emit(OpCodes.Pop);
            }
            Object(way == "another object is asked" ? two : one);
            code.Emit(OpCodes.Ldfld, kept);
            code.Emit(OpCodes.Dup);
            code.Emit(way == "asked the other way round" ? OpCodes.Brfalse_S : OpCodes.Brtrue_S, isThere);
            code.MarkLabel(isAsked);
            code.Emit(OpCodes.Pop);
            Object(one);
            Object(way == "for another object" ? two : one);
            code.Emit(OpCodes.Ldftn, method);
            code.Emit(OpCodes.Newobj, make);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Stloc, made);
            code.Emit(OpCodes.Stfld, into);
            code.Emit(OpCodes.Ldloc, way == "another variable is read" ? other : made);
            if (way == "more behind the new one") code.Emit(OpCodes.Nop);
            code.MarkLabel(isThere);

            void Object(LocalBuilder variable)
            {
                if (way == "an object that a method gives") code.Emit(OpCodes.Call, gives);
                else code.Emit(OpCodes.Ldloc, variable);
            }
        }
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
}
