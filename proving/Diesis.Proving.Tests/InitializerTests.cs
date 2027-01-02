// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Whatever a static constructor does beside the field that a method reads: when it fails, every use of the type fails. A model speaks only of what cannot fail, or the method is refused.
/// </summary>
public class InitializerTests
{
    /// <summary>The harmless ones. What stands beside the field in them does not fail, and is no reason to refuse the method.</summary>
    private static readonly string[] Modeled =
    [
        "AsksForAFailingType.Of", "AsksWithAs.Of", "Boxed.Of", "CastsNull.Of", "Collections.Of", "DelegateOfAGenericMethod.Of", "DelegateOfAMethodOfAFailingType.Of", "DelegateOfANewObject.Of",
        "DelegateOfAStaticMethod.Of", "DelegateOfAStruct.Of", "DelegateOfAText.Of", "DelegateOfAnExtension.Of", "DelegateOfAnExtensionOfNull.Of", "DelegatesInMethods.OfAConstantText",
        "DelegatesInMethods.OfATextInALoop", "DelegatesInMethods.OfAnObject", "DelegatesInMethods.OfWhatIsAskedFor", "DelegatesInMethods.OfWhatIsNotNull", "DelegatesInMethods.OfWhatMayBeNull",
        "DoesNothing.Of", "DoesNothing.Pure", "FailsOnlyInAField.Pure", "GivesOneArrayTwice.Of", "GivesOneArrayTwice.Other", "KeysWritten.Of", "Lambda.Of", "LambdaInAConstructor.Of",
        "LambdaThatWouldFail.Of", "NoTexts.Of", "NullComparers.Of", "NullsTogether.Is", "NullsTogether.Of", "Objects.Of", "ReadsAConstantOfAFailingType.Of", "TextAsAnObject.Is", "TextAsAnObject.Of",
        "Texts.Of", "Texts.Other", "TextsOfAnotherString.Of", "TwoLambdas.Of", "UsesOthers.OfAConstant", "UsesOthers.OfAStaticMethodBesideAFailingBase", "UsesOthers.OfAStructThatIsNotAsked",
        "UsesOthers.OfAnInterfaceThatIsFine", "UsesOthers.OfTheType", "Wraps.Of", "Wraps.Other", "WritesAHarmlessType.Pure", "WritesATypeWithoutAConstructor.Pure", "WritesTwoOwnFields.Of",
    ];

    /// <summary>Of <c>WholeConstructors</c>, those with a model.</summary>
    private static readonly string[] Whole =
    [
        "ASetThatAsksNobody.Of", "ATable.Of", "Again.Of", "AnObjectThatStays.Of", "Asks.Of", "AsksForTypes.Of", "ByPlace.Of", "CallsThroughAnInterface.Of", "CallsVirtually.Of", "Checksums.At", "Checksums.Next",
        "ComparesTexts.Of", "CountsAnOwnList.Of", "Doubles.At", "Doubles.Is", "Doubles.Of", "Early.Of", "EmptyTextByPlace.Of", "FilledAfterwards.At", "FilledByAMethod.At", "HandedOut.Of", "HandedOutBig.Of", "IsPerhapsANumber.Of", "Jumps.Of", "KeysInTwoCases.Of",
        "KeysOfADictionary.Of", "LambdaWithAVariable.Of", "LeastAndMost.Of", "LeavesATry.Of", "LeavesATryInALoop.Of", "LongNumbers.At", "MakesObjects.Of", "Nine.Given", "OfAStruct.Of", "OfThoseOfTheRuntime.Of",
        "OfTwoTypeArguments.Of", "OneEmptyArray.Of", "OneEmptyArrayOfAll.Of", "ReadTooEarly.Of", "ReadsAnother.Of", "ReadsNumbersInObjects.Of", "SetsOfDotnet.Of", "SetsWithRoom.Of", "SmallNumbers.At", "StructsInAnArray.At", "Variable.Of", "WithARoot.Of", "WrittenByPlace.Of", "WrittenByPlace.Other",
        "WrittenInALoop.Of", "WrittenTwice.Of",
    ];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_thing_that_a_static_constructor_does_is_as_in_NET(bool optimized) => Compare("Initializers", Modeled, 100, optimized);

    /// <summary>A constructor with loops, objects and calls is followed as a whole. What it leaves behind has to be what .NET has, and whatever depends on more than its code has to be refused.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_a_whole_static_constructor_leaves_behind_is_as_in_NET(bool optimized) => Compare("WholeConstructors", Whole, 10, optimized);

    /// <summary>
    /// Why a constructor is not followed. Often a later step would refuse it as well, for a reason that says less, or only by chance: a method that the runtime replaces may have code that says something else.
    /// </summary>
    [Theory]
    [InlineData("RefusedMemory", "without code of its own")]
    [InlineData("RefusedLock", "a method that takes a lock")]
    [InlineData("RefusedEstimate", "the method System.Math.ReciprocalEstimate(double) that the runtime replaces")]
    [InlineData("RefusedDeep", "many calls in each other")]
    [InlineData("RefusedNoEnd", "a static constructor with more than a million steps")]
    [InlineData("RefusedSetsAnother", "a write to a field of another type")]
    [InlineData("RefusedTellsAnother", "a static field that can change")]
    [InlineData("RefusedStaticOfAnInterface", "a static method of an interface")]
    [InlineData("RefusedCallOnNull", "a call on null")]
    [InlineData("RefusedOverlay", "a type with a layout of its own")]
    [InlineData("RefusedOverlayBelow", "a type with a layout of its own")]
    [InlineData("RefusedSpan", "a span")]
    [InlineData("RefusedFinalizer", "an object with a finalizer")]
    [InlineData("RefusedKeyInOtherLetters", "a key that may be there already")]
    [InlineData("RefusedNoKey", "a key that is not known")]
    public void A_static_constructor_that_is_not_followed_has_a_reason(string name, string reason)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly samples = library.Open(path);
            Assert.True(samples.TryFindType("Diesis.Samples.WholeConstructors." + name, out TypeDefinitionHandle type));
            Assert.EndsWith(reason, Assert.Throws<NotModeledException>(() => library.StaticFields.RunOf(samples, type, [])).Construct, StringComparison.Ordinal);
        }
    }

    /// <summary>In CIL a method with any name can be the finalizer, which the runtime calls at a time of its own. And a new method with that name is a method like any other.</summary>
    [Theory]
    [InlineData("End", false)]
    [InlineData("End", true)]
    [InlineData("Finalize", false)]
    public void A_finalizer_is_known_by_its_place_and_not_by_its_name(string name, bool isFinalizer)
    {
        var written = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
        ModuleBuilder module = written.DefineDynamicModule("Written");
        TypeBuilder part = module.DefineType("Part", TypeAttributes.Public | TypeAttributes.Sealed);
        ConstructorBuilder made = part.DefineDefaultConstructor(MethodAttributes.Public);
        FieldBuilder ended = part.DefineField("Ended", typeof(int), FieldAttributes.Public | FieldAttributes.Static);
        MethodBuilder end = part.DefineMethod(name, MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig, typeof(void), []);
        ILGenerator code = end.GetILGenerator();
        code.Emit(OpCodes.Ldc_I4_1);
        code.Emit(OpCodes.Stsfld, ended);
        code.Emit(OpCodes.Ret);
        if (isFinalizer) part.DefineMethodOverride(end, typeof(object).GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic)!);
        part.CreateType();

        TypeBuilder owner = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        FieldBuilder numbers = owner.DefineField("Numbers", typeof(int[]), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
        code = owner.DefineTypeInitializer().GetILGenerator();
        LocalBuilder left = code.DeclareLocal(typeof(int));
        Label again = code.DefineLabel();
        code.Emit(OpCodes.Ldc_I4_2);
        code.Emit(OpCodes.Stloc, left);
        code.MarkLabel(again);
        code.Emit(OpCodes.Newobj, made);
        code.Emit(OpCodes.Pop);
        code.Emit(OpCodes.Ldloc, left);
        code.Emit(OpCodes.Ldc_I4_1);
        code.Emit(OpCodes.Sub);
        code.Emit(OpCodes.Stloc, left);
        code.Emit(OpCodes.Ldloc, left);
        code.Emit(OpCodes.Brtrue, again);
        code.Emit(OpCodes.Ldc_I4_2);
        code.Emit(OpCodes.Newarr, typeof(int));
        code.Emit(OpCodes.Stsfld, numbers);
        code.Emit(OpCodes.Ret);
        owner.CreateType();

        string path = Path.Combine(Directory.CreateTempSubdirectory().FullName, "Written.dll");
        var context = LoadedCopies.New("Written");
        try
        {
            written.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly read = library.Open(path);
            Assert.True(read.TryFindType("Owner", out TypeDefinitionHandle type));
            if (isFinalizer) Assert.EndsWith("an object with a finalizer", Assert.Throws<NotModeledException>(() => library.StaticFields.RunOf(read, type, [])).Construct, StringComparison.Ordinal);
            else Assert.NotNull(library.StaticFields.RunOf(read, type, []));
            Assembly loaded = CompiledCodeSupport.LoadCopy(context, path);
            System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(loaded.GetType("Owner")!.TypeHandle);
            GC.Collect();
            GC.WaitForPendingFinalizers();
            Assert.Equal(isFinalizer ? 1 : 0, loaded.GetType("Part")!.GetField("Ended")!.GetValue(null));
        }
        finally
        {
            Directory.Delete(Path.GetDirectoryName(path)!, recursive: true);
        }
    }

    /// <summary>A method of a struct can write to it where it stands, and in an object that is what all others see. When .NET has asked it first, the static constructor of another type finds something else there.</summary>
    [Theory]
    [InlineData("Asked", "a struct in an object of another type, which can change")]
    [InlineData("SoughtInASpan", "an array of another type that can change")]
    [InlineData("Sought", "an array of another type that can change")]
    [InlineData("Alone", "a struct in an object of another type, which can change")]
    [InlineData("InAPair", "an array of another type that can change")]
    [InlineData("RowByAHelper", "an array of another type that can change")]
    public void What_can_change_in_an_object_or_array_of_another_type_is_refused(string name, string reason)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly samples = library.Open(path);
            Assert.True(samples.TryFindType("Diesis.Samples.WholeConstructors.Refused" + name, out TypeDefinitionHandle type));
            Assert.Equal(reason, Assert.Throws<NotModeledException>(() => library.StaticFields.RunOf(samples, type, [])).Construct);
            Assert.Equal(3, Read(path, writes: false));
            Assert.Equal(99, Read(path, writes: true));
        }

        object? Read(string path, bool writes)
        {
            var context = LoadedCopies.New("objects");
            Assembly loaded = context.LoadFromAssemblyPath(path);
            if (writes) loaded.GetType("Diesis.Samples.WholeConstructors+HasObjects")!.GetMethod("Write" + name)!.Invoke(null, null);
            object? read = loaded.GetType("Diesis.Samples.WholeConstructors+Refused" + name)!.GetMethod("Of")!.Invoke(null, null);
            return read;
        }
    }

    /// <summary>Whoever asks for the constructor of a generic type has to say for which type arguments. Each choice has its own fields.</summary>
    [Fact]
    public void The_constructor_of_a_generic_type_is_followed_only_with_its_type_arguments()
    {
        string path = CompiledCodeSupport.Samples(true);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        Assert.True(samples.TryFindType("Diesis.Samples.WholeConstructors.SizeOf`1", out TypeDefinitionHandle type));
        Assert.Equal("a static field of a generic type", Assert.Throws<NotModeledException>(() => library.StaticFields.RunOf(samples, type, [])).Construct);
    }

    private static void Compare(string within, string[] expected, int leastFailing, bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("initializers");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        List<string> wrong = [], modeled = [], refused = [], failing = [];
        MetadataReader metadata = samples.Metadata;
        TypeDefinitionHandle all = metadata.TypeDefinitions.Single(t => metadata.GetString(metadata.GetTypeDefinition(t).Name) == within);
        foreach (TypeDefinitionHandle type in metadata.GetTypeDefinition(all).GetNestedTypes().Where(t => IsAsked(metadata.GetTypeDefinition(t))))
            foreach (CilMethod method in CilMethod.OfType(samples, type).Where(static m => m.IsStatic && !m.IsConstructor && m.Name != ".cctor"))
            {
                if ((metadata.GetMethodDefinition(method.Handle).Attributes & MethodAttributes.Public) != MethodAttributes.Public) continue;
                string name = $"{metadata.GetString(metadata.GetTypeDefinition(type).Name)}.{method.Name}";
                var models = new CodeModels();
                try
                {
                    models.AddWithCondition(method);
                }
                catch (NotModeledException problem)
                {
                    refused.Add($"{name}: {problem.Construct}");
                    // One that is refused has to be asked, too, or this test would say nothing about what fails.
                    if (method.Signature.ParameterTypes.Length == 0 && !method.Name.StartsWith("Never", StringComparison.Ordinal) && Fails(CompiledCodeSupport.Loaded(loaded, method))) failing.Add($"{name}: {problem.Construct}");
                    continue;
                }
                modeled.Add(name);
                MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
                var runner = new ModelRunner(models);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 60))
                {
                    string call = $"{name} on ({string.Join(", ", input)})";
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                }
            }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong)}");
        string[] missing = [.. expected.Except(modeled).Order(StringComparer.Ordinal)], more = [.. modeled.Except(expected).Order(StringComparer.Ordinal)];
        Assert.True(missing.Length == 0 && more.Length == 0, $"no model any more: {string.Join(" ", missing)}\na model now: {string.Join(" ", more)}\n{string.Join("\n", refused.Where(r => missing.Any(m => r.StartsWith(m + ":", StringComparison.Ordinal))))}");
        Assert.True(failing.Count >= leastFailing, $"only {failing.Count} fail in .NET: {string.Join("\n", failing)}");

        // Those behind them are only used by the others.
        bool IsAsked(TypeDefinition type) => type.GetGenericParameters().Count == 0 && metadata.GetString(type.Name) is not ("DerivedOfFailing" or "IFine" or "IFailing" or "Boxes" or "Failing");

        static bool Fails(MethodBase compiled)
        {
            try
            {
                compiled.Invoke(null, null);
                return false;
            }
            catch (TargetInvocationException problem)
            {
                return problem.InnerException is TypeInitializationException;
            }
        }
    }

    /// <summary>
    /// The code of a static constructor is damaged: it makes an object with <c>List&lt;string&gt;.Add</c>, which is no constructor. In the second case a call of a constructor without a new object stands before it, and the two take
    /// away from the stack what the other one leaves there.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_static_constructor_that_makes_an_object_with_a_plain_method_is_refused(bool isBalanced)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("User", TypeAttributes.Public | TypeAttributes.Sealed);
                const FieldAttributes Fixed = FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly;
                FieldBuilder kept = type.DefineField("s_kept", typeof(object), Fixed), number = type.DefineField("s_number", typeof(int), Fixed);
                ILGenerator code = type.DefineTypeInitializer().GetILGenerator();
                if (isBalanced)
                {
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Newobj, typeof(List<string>).GetConstructor([])!);
                }
                code.Emit(OpCodes.Ldstr, "a");
                if (isBalanced)
                {
                    code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                    code.Emit(OpCodes.Pop);
                }
                // The writer of the file has no such instruction for a method. So it is put there afterwards, behind this mark.
                code.Emit(OpCodes.Ldc_I4, Mark);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Call, typeof(List<string>).GetMethod("Add")!);
                code.Emit(OpCodes.Stsfld, kept);
                code.Emit(OpCodes.Ldc_I4, 42);
                code.Emit(OpCodes.Stsfld, number);
                code.Emit(OpCodes.Ret);
                code = type.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), []).GetILGenerator();
                code.Emit(OpCodes.Ldsfld, number);
                code.Emit(OpCodes.Ret);
                type.CreateType();
            });
            string path = Path.Combine(folder, "Written.dll");
            byte[] file = File.ReadAllBytes(path), mark = [0x20, .. BitConverter.GetBytes(Mark), 0x26, 0x28];
            int at = file.AsSpan().IndexOf(mark);
            Assert.True(at > 0 && file.AsSpan(at + 1).IndexOf(mark) < 0);
            file[at + mark.Length - 1] = 0x73;
            File.WriteAllBytes(path, file);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Use"));
            var context = LoadedCopies.New("damaged");
            MethodInfo use = CompiledCodeSupport.LoadCopy(context, path).GetType("User")!.GetMethod("Use")!;
            Assert.IsType<TypeInitializationException>(Assert.Throws<TargetInvocationException>(() => use.Invoke(null, null)).InnerException);
        });

    /// <summary>In CIL a static constructor can write 2 into a <c>bool</c>. .NET keeps the 2, so there is no model that says <c>true</c> of it.</summary>
    [Theory]
    [InlineData(1, "FlagIsOne")]
    [InlineData(1, "ElementAsNumber")]
    [InlineData(2, "FlagIsOne")]
    [InlineData(2, "ElementAsNumber")]
    [InlineData(256, "FlagIsOne")]
    [InlineData(-1, "ElementAsNumber")]
    public void A_bool_that_is_not_0_or_1_has_no_model(int number, string name)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("User", TypeAttributes.Public | TypeAttributes.Sealed);
                const FieldAttributes Fixed = FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly;
                FieldBuilder flag = type.DefineField("s_flag", typeof(bool), Fixed), flags = type.DefineField("s_flags", typeof(bool[]), Fixed);
                ILGenerator code = type.DefineTypeInitializer().GetILGenerator();
                code.Emit(OpCodes.Ldc_I4, number);
                code.Emit(OpCodes.Stsfld, flag);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Newarr, typeof(bool));
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldc_I4, number);
                code.Emit(OpCodes.Stelem_I1);
                code.Emit(OpCodes.Stsfld, flags);
                code.Emit(OpCodes.Ret);
                code = type.DefineMethod("FlagIsOne", MethodAttributes.Public | MethodAttributes.Static, typeof(int), []).GetILGenerator();
                code.Emit(OpCodes.Ldsfld, flag);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Ceq);
                code.Emit(OpCodes.Ret);
                code = type.DefineMethod("ElementAsNumber", MethodAttributes.Public | MethodAttributes.Static, typeof(int), []).GetILGenerator();
                code.Emit(OpCodes.Ldsfld, flags);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldelem_U1);
                code.Emit(OpCodes.Ret);
                type.CreateType();
            });
            string path = Path.Combine(folder, "Written.dll");
            byte kept = unchecked((byte)number);
            Assembly loaded = CompiledCodeSupport.LoadCopy(LoadedCopies.New("bools"), path);
            Assert.Equal(name == "FlagIsOne" ? kept == 1 ? 1 : 0 : kept, loaded.GetType("User")!.GetMethod(name)!.Invoke(null, null));
            if (kept > 1) Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User." + name));
            else Assert.NotNull(CompiledCodeTests.ModelsOf(path, "User." + name));
        });

    private const int Mark = 0x1E5D0CC5;
}
