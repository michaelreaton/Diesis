// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using Xunit;

namespace Diesis.Proving.Tests;

internal interface IStep
{
    static virtual int Next(int x) => x + x;

    static virtual int Take(int[] row) => row[0];

    static abstract int Back(int x);

    static virtual void Check(int x) => throw new ArgumentOutOfRangeException(nameof(x));

    static virtual void Stop(string why) { }
}

/// <summary>What stands for a type parameter. Each of its methods does something else than the one that the interface has for all types.</summary>
internal readonly struct TripleStep : IStep
{
    public static int Next(int x) => x * 3;

    public static int Take(int[] row) => row[0]++;

    public static int Back(int x) => x - 1;

    public static void Check(int x) { }

    public static void Stop(string why) => throw new InvalidOperationException(why);
}

internal static class Steps
{
    private static readonly int[] Handed = [3, 1, 2];
    private static readonly int[] Kept = [3, 1, 2];
    private static readonly int[] Computed = Three<TripleStep>();
    private static readonly int[] Left = Two<TripleStep>();

    public static int Called(int x) => Next<TripleStep>(x);
    private static int Next<T>(int x) where T : IStep => T.Next(x);

    public static int ByADelegate(int x) => Late<TripleStep>(x);
    private static int Late<T>(int x) where T : IStep
    {
        var next = new Func<int, int>(T.Next);
        int back = T.Back(x);
        return next(back);
    }

    public static int ByADelegateAtOnce(int x) => AtOnce<TripleStep>(x);
    private static int AtOnce<T>(int x) where T : IStep => new Func<int, int>(T.Next)(x);

    public static int OfAll(int[] all) => Sum<TripleStep>(all);
    private static int Sum<T>(int[] all) where T : IStep
    {
        var next = new Func<int, int>(T.Next);
        int sum = T.Back(all.Length);
        foreach (int one in all) sum += next(one);
        return sum;
    }

    public static int OfComputed(int i) => Computed[i];
    private static int[] Three<T>() where T : IStep
    {
        var next = new Func<int, int>(T.Next);
        var all = new int[3];
        for (int i = 0; i < all.Length; i++) all[i] = next(i + 1);
        return all;
    }

    public static int OfWhatACallLeaves(int i) => Left[i & 1];
    private static int[] Two<T>() where T : IStep
    {
        var all = new int[2];
        for (int i = 0; i < all.Length; i++)
        {
            var next = new Func<int, int>(T.Next);
            // Neither the call after it nor the one below, which changes a struct in its place, is one for the type parameter.
            var sum = new Total { All = Plain(5) };
            sum.Add(i);
            all[i] = next(sum.All);
        }
        return all;
    }

    private static int Plain(int x) => x + 10;

    private struct Total
    {
        public int All;

        public void Add(int x) => All += x;
    }

    public static int WithAText(int x) => Stopped<TripleStep>(x);
    private static int Stopped<T>(int x) where T : IStep
    {
        if (x < 0) T.Stop(string.Format(CultureInfo.InvariantCulture, "{0}", (object)x));
        return x;
    }

    public static int TextAndCheck(int x) => Checked<TripleStep>(x);
    private static int Checked<T>(int x) where T : IStep
    {
        string text = string.Format(CultureInfo.InvariantCulture, "{0}", (object)x);
        T.Check(x);
        return text is null ? 0 : x;
    }

    public static int OfHanded(int i) => Handed[i];
    public static int Hand() => Take<TripleStep>(Handed);
    private static int Take<T>(int[] row) where T : IStep => T.Take(row);

    public static int OfKept(int i) => Kept[i];
}

/// <summary>A static method of an interface that is called for a type parameter runs that of the type which stands for it.</summary>
public sealed class StaticInterfaceMethodsTests
{
    [Theory]
    [InlineData(nameof(Steps.Called))]
    [InlineData(nameof(Steps.ByADelegate))]
    [InlineData(nameof(Steps.ByADelegateAtOnce))]
    [InlineData(nameof(Steps.OfAll))]
    [InlineData(nameof(Steps.OfComputed))]
    [InlineData(nameof(Steps.OfWhatACallLeaves))]
    [InlineData(nameof(Steps.WithAText))]
    public void The_model_has_the_method_of_the_type(string name)
    {
        CodeModels models = ModelsOf(name);
        MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Name == name);
        MethodInfo compiled = typeof(Steps).GetMethod(name)!;
        var runner = new ModelRunner(models);
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(4), 100))
        {
            string? changed = null;
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => changed = place);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{name}({string.Join(", ", input)}): the model {ends}, the method {exception ?? result?.ToString()}");
            Assert.Null(changed);
        }
    }

    /// <summary>A text for an exception is not followed. This one is there also when nothing is thrown.</summary>
    [Fact]
    public void A_text_before_a_method_that_only_the_interface_lets_fail_is_no_message()
    {
        Assert.Equal(3, Steps.TextAndCheck(3));
        Assert.Equal("a reference that is not known", Assert.Throws<NotModeledException>(() => ModelsOf(nameof(Steps.TextAndCheck))).Construct);
    }

    [Fact]
    public void An_array_that_the_method_of_the_type_changes_has_no_fixed_values()
    {
        Assert.Equal("a static field for an array that other code can change", Assert.Throws<NotModeledException>(() => ModelsOf(nameof(Steps.OfHanded))).Construct);
        int before = Steps.OfHanded(0);
        Steps.Hand();
        Assert.NotEqual(before, Steps.OfHanded(0));
        // Nobody is handed this one.
        Assert.Single(ModelsOf(nameof(Steps.OfKept)).Methods);
    }

    /// <summary>
    /// In CIL the call can name the type itself. That this is a struct whose own methods only look says nothing about a method that is handed an element. And a field of the same assembly can have the
    /// long name that is meant for others.
    /// </summary>
    [Theory]
    [InlineData("nobody writes")]
    [InlineData("a static method writes")]
    [InlineData("by the long name")]
    [InlineData("as a field of an object")]
    [InlineData("at the place of a field of an object")]
    public void An_element_that_other_code_writes_has_no_fixed_value(string who)
    {
        const TypeAttributes OnlyStatic = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract;
        const MethodAttributes Static = MethodAttributes.Public | MethodAttributes.Static;
        const FieldAttributes Fixed = FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly;
        // It has the same name, so what the other one says about it is said about that one.
        TypeBuilder second = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly).DefineDynamicModule("Written").DefineType("User", OnlyStatic);
        FieldBuilder sameNumbers = second.DefineField("Numbers", typeof(int[]), Fixed);

        var written = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
        ModuleBuilder module = written.DefineDynamicModule("Written");
        TypeBuilder changes = module.DefineType("IChange", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        MethodBuilder change = changes.DefineMethod("Change", Static | MethodAttributes.Abstract | MethodAttributes.Virtual, typeof(void), [typeof(int).MakeByRefType()]);
        changes.CreateType();

        TypeBuilder nine = module.DefineType("Nine", TypeAttributes.Public | TypeAttributes.Sealed, typeof(ValueType));
        nine.AddInterfaceImplementation(changes);
        MethodBuilder sets = nine.DefineMethod("Change", Static, typeof(void), [typeof(int).MakeByRefType()]);
        ILGenerator code = sets.GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldc_I4, 9);
        code.Emit(OpCodes.Stind_I4);
        code.Emit(OpCodes.Ret);
        nine.DefineMethodOverride(sets, change);
        nine.CreateType();

        TypeBuilder user = module.DefineType("User", OnlyStatic);
        FieldBuilder numbers = user.DefineField("Numbers", typeof(int[]), Fixed);
        code = user.DefineTypeInitializer().GetILGenerator();
        code.Emit(OpCodes.Ldc_I4_2);
        code.Emit(OpCodes.Newarr, typeof(int));
        code.Emit(OpCodes.Stsfld, numbers);
        code.Emit(OpCodes.Ret);
        code = user.DefineMethod("Hand", Static, typeof(void), []).GetILGenerator();
        if (who != "nobody writes")
        {
            // .NET does not look at the object when an instruction for the fields of one names a static field.
            bool isOfAnObject = who.EndsWith("of an object", StringComparison.Ordinal), isAPlace = who.StartsWith("at the place", StringComparison.Ordinal);
            if (isOfAnObject) code.Emit(OpCodes.Ldnull);
            code.Emit(!isOfAnObject ? OpCodes.Ldsfld : isAPlace ? OpCodes.Ldflda : OpCodes.Ldfld, who == "by the long name" ? sameNumbers : numbers);
            if (isAPlace) code.Emit(OpCodes.Ldind_Ref);
            code.Emit(OpCodes.Ldc_I4_0);
        }
        if (who == "a static method writes")
        {
            code.Emit(OpCodes.Ldelema, typeof(int));
            code.Emit(OpCodes.Constrained, nine);
            code.Emit(OpCodes.Call, change);
        }
        else if (who != "nobody writes")
        {
            code.Emit(OpCodes.Ldc_I4, 9);
            code.Emit(OpCodes.Stelem_I4);
        }
        code.Emit(OpCodes.Ret);
        code = user.DefineMethod("Use", Static, typeof(int), []).GetILGenerator();
        code.Emit(OpCodes.Ldsfld, numbers);
        code.Emit(OpCodes.Ldc_I4_0);
        code.Emit(OpCodes.Ldelem_I4);
        code.Emit(OpCodes.Ret);
        user.CreateType();

        string path = Path.Combine(Directory.CreateTempSubdirectory().FullName, "Written.dll");
        var context = LoadedCopies.New(who);
        try
        {
            written.Save(path);
            if (who == "nobody writes") Assert.Single(CompiledCodeTests.ModelsOf(path, "User.Use").Methods);
            else Assert.Equal("a static field for an array that other code can change", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Use")).Construct);
            Type loaded = CompiledCodeSupport.LoadCopy(context, path).GetType("User", throwOnError: true)!;
            loaded.GetMethod("Hand")!.Invoke(null, []);
            Assert.Equal(who == "nobody writes" ? 0 : 9, loaded.GetMethod("Use")!.Invoke(null, []));
        }
        finally
        {
            Directory.Delete(Path.GetDirectoryName(path)!, recursive: true);
        }
    }

    private static CodeModels ModelsOf(string method, string type = nameof(Steps)) => CompiledCodeTests.ModelsOf(typeof(Steps).Assembly.Location, $"{typeof(Steps).Namespace}.{type}.{method}");
}
