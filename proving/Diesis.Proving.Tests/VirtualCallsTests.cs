// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An invoice that a class below may calculate in its own way.</summary>
internal class Invoice
{
    public long Net;
    public long Paid;

    public virtual long Tax() => Net / 5;

    public virtual void Pay(long amount) => Paid += amount;
}

internal sealed class ForeignInvoice : Invoice
{
    public override long Tax() => 0;
}

/// <summary>Only this assembly can name it. Its methods have code, which a class that has the interface replaces.</summary>
internal interface IDiscount
{
    int Rate { get; }

    int Off(int price) => price - 1;

    InvalidOperationException Refuses() => new();
}

internal sealed class HalfPrice : IDiscount
{
    public int Rate => 2;

    public int Off(int price) => price / Rate;

    InvalidOperationException IDiscount.Refuses() => new ObjectDisposedException("shop");
}

internal static class Discounts
{
    public static int Off(IDiscount discount, int price) => discount.Off(price);

    public static int OffOrPrice(IDiscount? discount, int price) => discount is null ? price : discount.Off(price);

    public static int Half(HalfPrice discount, int price) => discount.Off(price);

    public static int Refuse(IDiscount discount) => throw discount.Refuses();
}

/// <summary>Old tests, which are read and not run. In the first two the test itself makes the object that the call is made on.</summary>
internal static class OldInvoiceTests
{
    public static void AbroadThereIsNoTax(long net) { Invoice invoice = new ForeignInvoice { Net = net }; Assert.Equal(0, invoice.Tax()); }

    public static void AFifthIsTax(long net) { var invoice = new Invoice { Net = net }; invoice.Pay(3); Assert.Equal((net / 5) + 3, invoice.Tax() + invoice.Paid); }

    /// <summary>The object is given, and nothing in a test says of which class.</summary>
    public static void OfAnyInvoice(Invoice invoice) => Assert.Equal(invoice.Net / 5, invoice.Tax());

    /// <summary>What the method is given is right, but its model speaks only with the condition.</summary>
    public static void OverAMethod(long net) => Assert.Equal(net + (net / 5), ProposedInvoices.Open(new Invoice { Net = net }));

    public static readonly Func<Invoice, long> TaxOf = static invoice => invoice.Tax();
}

/// <summary>Claims about methods that call a virtual method. They are read in their compiled form.</summary>
internal static class ProposedInvoices
{
    public static long Open(Invoice invoice) => invoice.Net + invoice.Tax() - invoice.Paid;

    /// <summary>The same as long as the invoice has no other tax.</summary>
    public static long OpenWrittenOut(Invoice invoice) => invoice.Net - invoice.Paid + invoice.Net / 5;

    /// <summary>Wrong: that is the tax of another class.</summary>
    public static long OpenWithoutTax(Invoice invoice) => invoice.Net - invoice.Paid;

    /// <summary>For an object of a sealed class nothing has to be said.</summary>
    public static long AbroadWrittenOut(ForeignInvoice invoice) => invoice.Net + invoice.Tax() - invoice.Paid;

    public static long AbroadWithoutTax(ForeignInvoice invoice) => invoice.Net - invoice.Paid;
}

/// <summary>
/// A call of a virtual method runs what the class of the object has. The model has the method of one class, and says of which. Where the class is not known from the code, every theorem has to say it.
/// </summary>
public class VirtualCallsTests
{
    private const string Samples = "Diesis.Samples.Overridden";
    private const string Another = "a call that may be of another method";

    [Theory]
    [InlineData("OfGiven", "Tariff")]
    [InlineData("FeeOf", "Tariff")]
    [InlineData("Changes", "Tariff")]
    [InlineData("InBetween", "LocalTariff")]
    [InlineData("ByTheNameAbove", "LocalTariff")]
    [InlineData("OverACall", "Tariff")]
    [InlineData("OverAMethod", "Tariff")]
    [InlineData("OfAll", "Tariff")]
    [InlineData("OfAnArray", "Tariff")]
    [InlineData("OfTwo", "LocalTariff; Tariff")]
    [InlineData("OfGenericMethod", "Tariff")]
    [InlineData("OfCoin", "Medal")]
    [InlineData("NewOrGiven", "Medal")]
    [InlineData("InheritedOnGiven", "LocalTariff")]
    [InlineData("OfOpenRecords", "Open")]
    [InlineData("OfARecordInARecord", "Open; Parcelled")]
    [InlineData("OfTwoPennies", "Penny")]
    [InlineData("WithAnOpenRecord", "Open")]
    [InlineData("Throws", "Tariff")]
    [InlineData("ThrowsOverACall", "Tariff")]
    [InlineData("OfAField", "Tariff")]
    [InlineData("AfterItIsChanged", "Tariff")]
    [InlineData("OfAFieldThatMayBeEmpty", "Tariff")]
    [InlineData("OfAFieldWithoutAsking", "Tariff")]
    [InlineData("WhatIsGivenComesFirst", "Tariff")]
    [InlineData("InheritedOnAFieldThatMayBeEmpty", "Tariff")]
    [InlineData("OfAFieldThatIsFilled", "Tariff")]
    [InlineData("OnlyRead", "Tariff")]
    [InlineData("FeeBeforeAText", "Tariff")]
    [InlineData("OrderedWhileItIsAsked", "Tariff")]
    [InlineData("AnyThatIsAsked", "Tariff")]
    public void The_condition_names_the_class_of_every_object_that_is_given(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.{method}");
            using (library)
            {
                (MethodModel model, string name) = models.Methods[^1];
                Assert.Equal(expected, string.Join("; ", model.ExactClasses.Select(static c => MethodTranslator.NameOf(c)["Diesis.Samples.".Length..])));
                LeanDefinition asking = models.Definitions[^1];
                Assert.Equal(name + ".when", asking.Name);
                Assert.Equal(string.Join("; ", model.ExactClasses.Select(static _ => "exact")), string.Join("; ", model.Conditions().Select(static c => c.Name == "exact" ? c.Name : c.InWords())));
                foreach (ModelRecord one in model.ExactClasses) Assert.Contains($"Dotnet.ExactClass \"{MethodTranslator.NameOf(one)}\"", asking.Write(), StringComparison.Ordinal);
                Assert.Equal(Another, Assert.Throws<NotModeledException>(() => new CodeModels().Add(model.Method)).Construct);
            }
        }
    }

    [Theory]
    [InlineData("OfNew")]
    [InlineData("OfNewBelow")]
    [InlineData("BothHidden")]
    [InlineData("OfSealed")]
    [InlineData("OfSealedBySecondName")]
    [InlineData("OfSealedMethod")]
    [InlineData("OfHalfDone")]
    [InlineData("OfGenericClass")]
    [InlineData("OfGenericMethodBelow")]
    [InlineData("OfGenericMethodOfNumbers")]
    [InlineData("MoreExactResult")]
    [InlineData("OwnMethods")]
    [InlineData("ThrowsAtNight")]
    [InlineData("ThrowsOverACallAtNight")]
    [InlineData("InheritedThatCalls")]
    [InlineData("InheritedTwice")]
    [InlineData("InheritedOnNew")]
    [InlineData("ByTheNearerName")]
    [InlineData("OfOneThatIsOpenAbove")]
    [InlineData("OfOneThatEndsWell")]
    [InlineData("MoreAndMoreExact")]
    [InlineData("NewByHelper")]
    [InlineData("OfNewPrepared")]
    [InlineData("OfNewCoin")]
    [InlineData("OfNewCoinByAnotherName")]
    [InlineData("OfNewCoinOnTwoWays")]
    [InlineData("HashOf")]
    [InlineData("OfFieldThatIsNew")]
    [InlineData("OfANumberInGenericCode")]
    [InlineData("OfAStructInGenericCode")]
    [InlineData("OfAStruct")]
    [InlineData("OfNothing")]
    [InlineData("OfAnEmptyField")]
    [InlineData("OfASealedResultOrNothing")]
    public void Where_the_code_says_the_class_there_is_no_condition(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.{method}");
            using (library)
            {
                Assert.Empty(models.Methods[^1].Model.Conditions());
                Assert.NotEmpty(new CodeModels().Add(models.Methods[^1].Model.Method));
            }
        }
    }

    [Theory]
    [InlineData("OfAbstract", Another)]
    [InlineData("OfOpen", Another)]
    [InlineData("GivenAsAbove", Another)]
    [InlineData("NewAsAbove", Another)]
    [InlineData("OpenAndGiven", Another)]
    [InlineData("OfAResult", Another)]
    [InlineData("OfAResultAndGiven", Another)]
    [InlineData("OfAChangedName", Another)]
    [InlineData("OfAStaticField", Another)]
    [InlineData("OfAPlainStaticField", Another)]
    [InlineData("NewOrGivenOfOnePlace", "a reference that is changed")]
    [InlineData("OfARecordBelow", Another)]
    [InlineData("ThrowsWithoutSaying", "the type object")]
    [InlineData("SaysLess", "an exception from a method that says less")]
    [InlineData("OfAResultOrNothing", Another)]
    [InlineData("CaughtAfterAWrite", "a call that can fail in a try block")]
    [InlineData("ShareBeforeAText", "string.Equals with a constant text after an operand that has an effect")]
    [InlineData("RateOrNothing", "Math.Min or Math.Max with NaN and an operand that has an effect")]
    [InlineData("PeekAtItself", "two references that may be to one place")]
    [InlineData("BelowInAnEmptyField", "a value of another type than its place")]
    [InlineData("BelowInAField", "a value of another type than its place")]
    [InlineData("PreparedBelow", Another)]
    [InlineData("OfNewCoinAfterwards", Another)]
    [InlineData("NewCoinOverALoop", Another)]
    [InlineData("IntoAnArray", "a new array of objects")]
    [InlineData("IntoAList", Another)]
    [InlineData("Text", "the type object")]
    [InlineData("Hash", "the type object")]
    [InlineData("ByAFunction", "the instruction ldvirtftn")]
    public void What_a_model_cannot_know_of_the_class_is_refused(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string construct = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedOverridden." + method)).Construct;
            Assert.Equal(expected, construct);
        }
    }

    [Theory]
    [InlineData(Samples, 5000, true)]
    [InlineData(Samples, 5000, false)]
    [InlineData("Diesis.Samples.AlikeOverrides", 1000, true)]
    [InlineData("Diesis.Samples.AlikeOverrides", 1000, false)]
    public void For_objects_of_exactly_that_class_the_model_gives_what_the_compiled_method_gives(string of, int atLeast, bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        (CodeModels models, CodeLibrary library) = ModelsOf(path, of);
        using CodeLibrary _ = library;
        var runner = new ModelRunner(models);
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(7);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, string _) in models.Methods.Where(m => m.Model.Method.Assembly.Name == loaded.GetName().Name))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            // There is no object to call these on, and those that run by themselves are called by others here.
            if (compiled.DeclaringType!.IsAbstract && !compiled.IsStatic) continue;
            IReadOnlyList<Type> leaves = CompiledCodeSupport.LeavesOf(model, compiled);
            // Neither is there one of the abstract class between.
            if (compiled.Name == "OfHalfDone") continue;
            foreach (object?[] input in CompiledCodeSupport.Inputs(leaves, random, 300))
            {
                runs++;
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
            }
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > atLeast, $"only {runs} runs");
    }

    /// <summary>The method that a virtual call runs may write to an object that is given under two names, also when nothing is left of it.</summary>
    [Theory]
    [InlineData("PutBack", "Tariff")]
    [InlineData("PutBackInside", "Tariff")]
    [InlineData("PutBackByAnInherited", "LocalTariff")]
    [InlineData("BeforeAnException", "Tariff")]
    [InlineData("WrittenAndGiven", "Tariff")]
    [InlineData("PutBackOverTwoCalls", "Tariff")]
    [InlineData("PutBackOverAnInherited", "LocalTariff")]
    [InlineData("PutBackInAProperty", "Tariff")]
    [InlineData("PutBackByAFunctionOfTheOther", "Tariff")]
    [InlineData("WrittenBeforeItThrows", "Tariff")]
    [InlineData("PutBackAtNight", "")]
    public void What_an_overridden_method_writes_asks_for_two_objects(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.{method}");
            using (library)
            {
                MethodModel model = models.Methods[^1].Model;
                (string first, string second) = Assert.Single(model.DifferentPlaces());
                Assert.Equal(["one", "other"], new[] { first, second }.Order(StringComparer.Ordinal));
                Assert.Equal(expected, string.Join("; ", model.ExactClasses.Select(static c => MethodTranslator.NameOf(c)["Diesis.Samples.".Length..])));
            }
        }
    }

    /// <summary>What an overridden method takes out of a field and gives back may be in a second field, too.</summary>
    [Theory]
    [InlineData("TakenAndWritten", "OpenRows")]
    [InlineData("TakenAndWrittenBelow", "")]
    public void What_an_overridden_method_takes_out_asks_for_two_fields(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.{method}");
            using (library)
            {
                MethodModel model = models.Methods[^1].Model;
                Assert.Equal("rows.Upper and rows.Lower", string.Join("; ", model.DifferentPlaces().Select(static p => $"{p.First} and {p.Second}")));
                Assert.Equal(expected, string.Join("; ", model.ExactClasses.Select(static c => MethodTranslator.NameOf(c)["Diesis.Samples.".Length..])));
            }
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Without_a_condition_of_two_places_the_model_is_right_for_one_object_under_two_names(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        (CodeModels models, CodeLibrary library) = ModelsOf(path, Samples);
        using CodeLibrary _ = library;
        var runner = new ModelRunner(models);
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(11);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, string _) in models.Methods.Where(m => m.Model.Apart.Count == 0 && m.Model.Method.Assembly.Name == loaded.GetName().Name))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            if ((compiled.DeclaringType!.IsAbstract && !compiled.IsStatic) || compiled.Name == "OfHalfDone") continue;
            CodeAssembly samples = model.Method.Assembly;
            // Never two places for what an object made for itself: no call has that twice, and a model does not ask for it.
            var sharing = new SameObjects(random, f => !f.IsInitOnly || (f.Module.Assembly == loaded && CompiledCodeSupport.MayBeWrittenByReference(samples, (FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken))),
                f => f.Module.Assembly == loaded && samples.OwnFields.IsOwn((FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken))) { OnlyOfTheVeryType = true };
            int tried = 0, shared = 0;
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 300))
            {
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"), sharing);
                if (!sharing.HasShared && ++tried == 50 && shared == 0) break;
                if (!sharing.HasShared) continue;
                shared++;
                if (sharing.FieldIsAlso(model) is { } two) wrong.Add($"{call} leaves one object in {two}, and the model says nothing about it");
                if (sharing.ResultIsAlso is { } also && !model.GivesOwn) wrong.Add($"{call} gives back what is in {also}, and the model says nothing about it");
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
            }
            runs += shared;
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 500, $"only {runs} runs");
    }

    /// <summary>Of an interface there is no object, so the class is always another one, also when no other assembly can name the interface.</summary>
    [Fact]
    public void The_code_that_an_interface_has_for_a_method_is_not_what_an_object_runs()
    {
        IDiscount half = new HalfPrice();
        Assert.Equal((5, 10), (Discounts.Off(half, 10), Discounts.OffOrPrice(null, 10)));
        Assert.Throws<ObjectDisposedException>(() => Discounts.Refuse(half));
        foreach (string method in (string[])[nameof(Discounts.Off), nameof(Discounts.OffOrPrice), nameof(Discounts.Refuse)])
            Assert.Equal(Another, Assert.Throws<NotModeledException>(() => OwnModelsOf($"{typeof(Discounts).FullName}.{method}")).Construct);
        // Here the class is known.
        Assert.Contains(OwnModelsOf($"{typeof(Discounts).FullName}.{nameof(Discounts.Half)}").Methods, static m => m.Model.Method.TypeName.EndsWith(nameof(HalfPrice), StringComparison.Ordinal));
    }

    private static CodeModels OwnModelsOf(string method) => CompiledCodeTests.ModelsOf(typeof(Discounts).Assembly.Location, method);

    /// <summary>Why the condition has to be there: for an object of a class below, two methods with one model differ.</summary>
    [Fact]
    public void An_object_of_a_derived_class_is_not_what_a_theorem_speaks_about()
        => Assert.NotEqual(ProposedInvoices.Open(new ForeignInvoice { Net = 100 }), ProposedInvoices.OpenWrittenOut(new ForeignInvoice { Net = 100 }));

    [Theory]
    [InlineData("Open", "OpenWrittenOut", CheckExport.ExitAccepted, "(exact1 : ExactClass \"Diesis.Proving.Tests.Invoice\")")]
    [InlineData("Open", "OpenWrittenOut", CheckExport.ExitAccepted, ", where every Diesis.Proving.Tests.Invoice is of exactly this class and not of one derived from it: ")]
    [InlineData("Open", "OpenWithoutTax", CheckExport.ExitRejected, "NO: ProposedInvoices.Open(new Diesis.Proving.Tests.Invoice { Net = ")]
    [InlineData("AbroadWrittenOut", "AbroadWithoutTax", CheckExport.ExitAccepted, "theorem AbroadWrittenOut_same_as_AbroadWithoutTax (invoice : Compiled.Diesis.Proving.Tests.ForeignInvoice) :")]
    public void A_proposed_claim_says_of_which_class_the_objects_are(string first, string second, int expected, string says)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedInvoices).FullName}.{first}", $"{typeof(ProposedInvoices).FullName}.{second}", "--claim", "same");
        Assert.Contains(says, text, StringComparison.Ordinal);
        Assert.Equal(expected, exit);
    }

    /// <summary>The statement of an old test, and that of a lambda, is written out. The condition has no place there, so there is no model.</summary>
    [Fact]
    public void Where_a_condition_has_no_place_there_is_no_model()
    {
        string path = typeof(OldInvoiceTests).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        foreach (string right in (string[])["AbroadThereIsNoTax", "AFifthIsTax"]) Assert.DoesNotContain("ExactClass", Assert.Single(Read(right)).InLean().Before, StringComparison.Ordinal);
        foreach (string open in (string[])["OfAnyInvoice", "OverAMethod"]) Assert.Equal(Another, Assert.Throws<NotModeledException>(() => Read(open)).Construct);

        // By their names first: there are methods in this assembly that nobody can read.
        CilMethod lambda = Assert.Single(assembly.Metadata.MethodDefinitions
            .Where(m => assembly.Metadata.GetString(assembly.Metadata.GetMethodDefinition(m).Name).Contains("<.cctor>", StringComparison.Ordinal)).Select(m => new CilMethod(assembly, m)),
            static m => m.TypeName.StartsWith("Diesis.Proving.Tests.OldInvoiceTests", StringComparison.Ordinal));
        Assert.Equal(Another, Assert.Throws<NotModeledException>(() => MethodClaim.Of(ClaimKind.Same, lambda, lambda, null)).Construct);

        List<MethodClaim> Read(string test) => MethodClaim.InTest(Assert.Single(CodeModels.Find(assembly, $"{typeof(OldInvoiceTests).FullName}.{test}")), null);
    }

    [Fact]
    public void The_start_of_a_proof_has_the_condition()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-virtual-").FullName;
        try
        {
            Assert.Equal(CheckExport.ExitAccepted, ModelCommand.Run([CompiledCodeSupport.Samples(true), $"{Samples}.FeeOf", "--out", folder, "--start", "Start.lean"], static (_, run) => run()));
            string text = File.ReadAllText(Path.Combine(folder, "Start.lean")), models = File.ReadAllText(Path.Combine(folder, "Compiled.lean"));
            Assert.Contains("FeeOf_is_right (_tariff : Compiled.Diesis.Samples.Tariff) (_exact : Dotnet.ExactClass \"Diesis.Samples.Tariff\") :\n    (Compiled.Diesis.Samples.Overridden.FeeOf.when _tariff _exact).returns fun r => sorry", text, StringComparison.Ordinal);
            Assert.Contains("for calls in which every `Diesis.Samples.Tariff` is of exactly this class and not of one derived from it", models, StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>
    /// Asks the runtime itself: for an object of each class and each virtual method that it has, the instruction <c>ldvirtftn</c> gives the code that a call would run.
    /// </summary>
    [Theory]
    [InlineData("System.Private.CoreLib")]
    [InlineData("System.Private.Xml")]
    [InlineData("System.Linq.Expressions")]
    [InlineData("System.ComponentModel.TypeConverter")]
    [InlineData("Diesis.Samples")]
    public void The_method_that_is_found_is_the_one_that_the_runtime_takes(string name)
    {
        bool isSample = name == "Diesis.Samples";
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = isSample ? context.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true)) : Assembly.Load(name);
        using CodeLibrary library = CodeLibrary.Beside(loaded.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));
        var types = new RuntimeTypes(library, library.Open(loaded.Location), loaded);
        var asks = new Dictionary<MethodBase, Func<object, nint>>();
        var wrong = new List<string>();
        int compared = 0, others = 0, refused = 0;
        foreach (Type type in types.All())
        {
            if (!type.IsClass || type.IsAbstract || type == typeof(string) || typeof(Delegate).IsAssignableFrom(type) || type.IsCOMObject) continue;
            // Objects with a class for a type argument share their code, and the runtime then gives another address each time.
            if (type.GetGenericArguments().Any(static a => !a.IsValueType)) continue;
            // An object without a constructor call has nothing in it that could be cleaned up.
            if (type.GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic, [])!.DeclaringType != typeof(object)) continue;
            object made;
            try
            {
                made = RuntimeHelpers.GetUninitializedObject(type);
            }
            catch (Exception problem) when (problem is NotSupportedException or TypeInitializationException or TypeLoadException or ArgumentException)
            {
                continue;
            }
            (CodeAssembly assembly, TypeDefinitionHandle handle, IReadOnlyList<CilType> given) = types.Read(type);
            foreach ((CodeAssembly home, TypeDefinitionHandle of, IReadOnlyList<CilType> arguments) in VirtualMethods.FromTheRoot(assembly, handle, given))
            {
                foreach (MethodDefinitionHandle method in home.Metadata.GetTypeDefinition(of).GetMethods())
                {
                    var called = new CilMethod(home, method, new CilContext(arguments, []));
                    if (called.IsStatic || !called.IsVirtual || called.Signature.GenericParameterCount > 0) continue;
                    CilMethod? found;
                    try
                    {
                        found = VirtualMethods.On(assembly, handle, given, called);
                    }
                    catch (NotModeledException)
                    {
                        refused++;
                        continue;
                    }
                    MethodBase asked = InRuntime(type, called);
                    if (!asks.TryGetValue(asked, out Func<object, nint>? ask)) asks.Add(asked, ask = Asking((MethodInfo)asked));
                    compared++;
                    if (found is null || InRuntime(type, found) is not { } expected || expected.IsAbstract || ask(made) != expected.MethodHandle.GetFunctionPointer()) wrong.Add($"{type}: {called.Display} runs {found?.Display}");
                    else if (!found.Equals(called)) others++;
                }
            }
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {compared}: {string.Join("\n", wrong.Take(20))}");
        Assert.True(others > 30 && refused * 1000 <= compared, $"{compared} compared, {others} of them taken by others, {refused} refused");

        static MethodBase InRuntime(Type type, CilMethod method)
        {
            Type? of = type;
            while (of is not null && (of.MetadataToken != MetadataTokens.GetToken(method.DeclaringType) || of.Assembly.GetName().Name != method.Assembly.Name)) of = of.BaseType;
            return MethodBase.GetMethodFromHandle(of!.Module.ResolveMethod(MetadataTokens.GetToken(method.Handle))!.MethodHandle, of.TypeHandle)!;
        }

        static Func<object, nint> Asking(MethodInfo method)
        {
            var asking = new DynamicMethod("ask", typeof(nint), [typeof(object)], typeof(VirtualCallsTests).Module, skipVisibility: true);
            ILGenerator code = asking.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Castclass, method.DeclaringType!);
            code.Emit(OpCodes.Ldvirtftn, method);
            code.Emit(OpCodes.Ret);
            return asking.CreateDelegate<Func<object, nint>>();
        }
    }

    private static (CodeModels Models, CodeLibrary Library) ModelsOf(string path, string name)
    {
        CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        var models = new CodeModels();
        foreach (string part in name.Split(' '))
        {
            IReadOnlyList<CilMethod> methods = CodeModels.Find(assembly, part);
            Assert.NotEmpty(methods);
            foreach (CilMethod method in methods) models.AddWithCondition(method);
        }
        return (models, library);
    }
}
