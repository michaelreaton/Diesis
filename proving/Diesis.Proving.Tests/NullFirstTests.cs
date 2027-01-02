// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An object is null, and something behind it can fail in another way. That the models of <c>OneFailure</c> say what .NET does, <see cref="CompiledCodeTests"/> tests.</summary>
public class NullFirstTests
{
    private const string NotCertain = "an object that is null where something else can fail, too";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Where_either_exception_may_come_there_is_no_model(bool optimized)
    {
        string[] methods = MethodsOf("Diesis.Samples.TwoFailures", optimized);
        Assert.Equal(59, methods.Length);
        Assert.All(methods, method => Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method)).Construct));
    }

    [Theory]
    [InlineData("OneFailure", true, 40)]
    [InlineData("OneFailure", false, 40)]
    [InlineData("OneFailureOfReals", true, 6)]
    [InlineData("OneFailureOfReals", false, 6)]
    public void Where_it_is_certain_which_exception_comes_there_is_a_model(string type, bool optimized, int count)
    {
        string[] methods = MethodsOf("Diesis.Samples." + type, optimized);
        Assert.Equal(count, methods.Length);
        Assert.All(methods, method => Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method).Methods));
    }

    /// <summary>Methods where only the <c>NullReferenceException</c> can come, and that have no model all the same. When one of them gets a model, it belongs to <c>OneFailure</c>.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Some_methods_are_refused_although_it_is_certain(bool optimized)
    {
        string[] methods = MethodsOf("Diesis.Samples.RefusedAllTheSame", optimized);
        Assert.Equal(4, methods.Length);
        Assert.All(methods, method => Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method)).Construct));
    }

    /// <summary>The rule by itself: it has to understand what a question whether something is null says on each way, and what it does not say.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Behind_a_question_it_is_known_what_the_answer_was(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilMethod[] methods = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == "Diesis.Samples.Questions").SelectMany(t => CilMethod.OfType(samples, t)).Where(static m => !m.IsPrivate)];
        Assert.Equal(26, methods.Length);
        Assert.Equal(methods.Where(static m => m.Name.StartsWith("Certain", StringComparison.Ordinal)).Select(static m => m.Name), methods.Where(IsCertain).Select(static m => m.Name));

        static bool IsCertain(CilMethod method)
        {
            List<CilInstruction> code = CilCode.Read(method.BodyToFollow().GetILReader(), method.Display);
            int call = code.FindIndex(static i => i.Operation == ILOpCode.Call);
            // The names of the parameters say which one is null.
            bool?[] given = [.. method.Parameters.Select(static p => p.Name switch { "none" => true, "any" => false, _ => (bool?)null })];
            IEnumerable<bool?> stack = code.Take(call).Select(i => CilStack.ArgumentOf(i)).OfType<int>().Select(i => given[i]);
            return NullBesideOthers.IsCertain(method, code, [], code[call].Offset, stack, given, isFromWithin: false, callee: null);
        }
    }

    /// <summary>What a call of .NET gets here has no way to an object that is null, or it may have one. Where it has none, such a call is one thing that can fail, and its code does not matter.</summary>
    [Theory]
    [InlineData(nameof(NumbersOrNot.OnlyNumbers), true)]
    [InlineData(nameof(NumbersOrNot.WithObjects), false)]
    public void Only_numbers_and_texts_have_no_way_to_an_object(string method, bool expected)
    {
        string path = typeof(NumbersOrNot).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly tests = library.Open(path);
        TypeDefinitionHandle values = tests.Metadata.TypeDefinitions.Single(t => tests.Metadata.StringComparer.Equals(tests.Metadata.GetTypeDefinition(t).Name, nameof(NumbersOrNot)));
        CilMethod found = CilMethod.OfType(tests, values).Single(m => m.Name == method);
        Assert.All(found.Signature.ParameterTypes, type => Assert.Equal(expected, NullBesideOthers.IsOfNumbers(type)));
    }

    /// <summary>A division by zero throws for whole numbers only. That the numbers are <c>double</c> is known from a parameter, a variable, what a method gives, or a number in the code.</summary>
    [Theory]
    [InlineData(nameof(Divided.OfTwoGiven), true)]
    [InlineData(nameof(Divided.OfTwoKept), true)]
    [InlineData(nameof(Divided.OfTwoResults), true)]
    [InlineData(nameof(Divided.OfTwoHandedOn), true)]
    [InlineData(nameof(Divided.OfOne), true)]
    [InlineData(nameof(Divided.OfTwoNumbers), false)]
    public void A_division_with_a_point_does_not_fail(string method, bool hasModel)
    {
        string path = typeof(Divided).Assembly.Location, name = $"{typeof(Divided).FullName!.Replace('+', '.')}.{method}";
        if (hasModel) Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(path, name).Methods);
        else Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(path, name)).Construct);
    }

    /// <summary><c>HasFlag</c> throws for a value of another enum. With two values of one enum, as it has a model, it never does.</summary>
    [Theory]
    [InlineData(nameof(Flagged.BehindTheRead))]
    [InlineData(nameof(Flagged.BesideTheRead))]
    public void A_question_for_a_flag_does_not_fail(string method)
        => Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(typeof(Flagged).Assembly.Location, $"{typeof(Flagged).FullName!.Replace('+', '.')}.{method}").Methods);

    /// <summary>The analyzers of .NET find most of these in C#, so it is CIL. In the last one the value is a <c>DayOfWeek</c> on one of two ways to the question.</summary>
    [Theory]
    [InlineData("of one enum", true)]
    [InlineData("of another enum", false)]
    [InlineData("of either enum", false)]
    public void A_question_for_the_flag_of_another_enum_can_fail(string what, bool hasModel)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Flags", module =>
            {
                TypeBuilder row = module.DefineType("Row", TypeAttributes.Public);
                FieldBuilder has = row.DefineField("Has", typeof(bool), FieldAttributes.Public);
                row.DefineDefaultConstructor(MethodAttributes.Public);
                ILGenerator code = row.DefineMethod("Ask", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [row, typeof(DayOfWeek), typeof(StringComparison), typeof(bool)]).GetILGenerator();
                Label start = code.DefineLabel(), isDay = code.DefineLabel(), ask = code.DefineLabel();
                object[] day = [OpCodes.Ldarg_1, (OpCodes.Box, typeof(DayOfWeek))];
                // The question says that the object may be null.
                HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Brtrue, start), OpCodes.Nop, start, OpCodes.Ldarg_0, OpCodes.Ldarg_0, (OpCodes.Ldfld, has),
                    .. what == "of either enum" ? [OpCodes.Ldarg_3, (OpCodes.Brtrue, isDay), OpCodes.Ldarg_2, (OpCodes.Box, typeof(StringComparison)), (OpCodes.Br, ask), isDay, .. day, ask] : day,
                    OpCodes.Ldc_I4_1, (OpCodes.Box, what == "of another enum" ? typeof(StringComparison) : typeof(DayOfWeek)), (OpCodes.Call, typeof(Enum).GetMethod("HasFlag")!), OpCodes.And, (OpCodes.Stfld, has), OpCodes.Ret]);
                row.CreateType();
            });
            string path = Path.Combine(folder, "Flags.dll");
            if (hasModel) Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(path, "Row.Ask").Methods);
            else Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(path, "Row.Ask")).Construct);
            TwinTypesTests.InDotnet(folder, "Flags", assembly =>
            {
                Type row = assembly.GetType("Row")!;
                Exception? problem = Record.Exception(() => row.GetMethod("Ask")!.Invoke(null, [Activator.CreateInstance(row), DayOfWeek.Monday, StringComparison.Ordinal, false]));
                Assert.Equal(hasModel ? null : typeof(ArgumentException), problem?.InnerException?.GetType());
            });
        });

    /// <summary>The methods of <c>Math</c> with only numbers that have a point, which count as ones that never fail: .NET gives something for the strangest numbers, and there is no other such method but <c>Clamp</c>.</summary>
    [Fact]
    public void Calculating_gives_something_for_all_numbers()
    {
        double[] strange = [double.NaN, double.PositiveInfinity, double.NegativeInfinity, double.MaxValue, double.MinValue, double.Epsilon, 0.0, -0.0, 1.5, -2.0];
        var found = new HashSet<string>();
        var others = new HashSet<string>();
        foreach (MethodInfo method in ((Type[])[typeof(Math), typeof(MathF)]).SelectMany(static t => t.GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly)))
        {
            Type type = method.ReturnType;
            int count = method.GetParameters().Length;
            if (type != typeof(double) && type != typeof(float) || method.GetParameters().Any(p => p.ParameterType != type)) continue;
            if (!NullBesideOthers.Calculating.Contains(method.Name))
            {
                others.Add(method.Name);
                continue;
            }
            found.Add(method.Name);
            for (int i = 0; i < Math.Pow(strange.Length, count); i++)
            {
                object[] given = [.. Enumerable.Range(0, count).Select(n => strange[i / (int)Math.Pow(strange.Length, n) % strange.Length]).Select(v => type == typeof(float) ? (object)(float)v : v)];
                Assert.IsType(type, method.Invoke(null, given));
            }
        }
        Assert.Equal(NullBesideOthers.Calculating.Order(), found.Order());
        Assert.Equal(["Clamp"], others);
    }

    /// <summary>A static field is there, and .NET does nothing first, when its class has no static constructor, or one that has begun for certain: in a static method of a class with <c>static C()</c> that is not generic.</summary>
    [Theory]
    [InlineData(typeof(Tariff), nameof(Tariff.Adds), true)]
    [InlineData(typeof(Tariff), nameof(Tariff.AddsByAMethod), true)]
    [InlineData(typeof(Tariff), nameof(Tariff.AddsInAnObject), false)]
    [InlineData(typeof(Price), nameof(Price.Adds), false)]
    [InlineData(typeof(Price), nameof(Price.AddsATariff), false)]
    [InlineData(typeof(Price), nameof(Price.AddsInAGenericClass), false)]
    [InlineData(typeof(Price), nameof(Price.AddsTheLengthOfNothing), true)]
    public void A_static_field_can_fail_when_its_class_begins_there(Type type, string method, bool hasModel)
    {
        string path = type.Assembly.Location, name = $"{type.FullName!.Replace('+', '.')}.{method}";
        if (hasModel) Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(path, name).Methods);
        else Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(path, name)).Construct);
    }

    internal sealed class Tariff(int extra)
    {
        internal static readonly int Rate;
        static Tariff() { Rate = 3; }
        private static int Twice() => 2 * Rate;
        public static void Adds(Pan? pan) { pan!.Count += Rate; }
        public static void AddsByAMethod(Pan? pan) { pan!.Count += Twice(); }
        public void AddsInAnObject(Pan? pan) { pan!.Count += Rate + extra; }
    }

    internal static class Tariff<T>
    {
        private static readonly int s_rate;
        static Tariff() { s_rate = 3; }
        public static void Adds(Pan? pan) { pan!.Count += s_rate; }
    }

    internal static class Price
    {
        private static readonly int s_rate = 3;
        public static void Adds(Pan? pan) { pan!.Count += s_rate; }
        public static void AddsATariff(Pan? pan) { pan!.Count += Tariff.Rate; }
        public static void AddsInAGenericClass(Pan? pan) { Tariff<int>.Adds(pan); }
        public static void AddsTheLengthOfNothing(Pan? pan) { pan!.Count += string.Empty.Length; }
    }

    /// <summary>A list that is null: one method writes into it before anything can fail, and the other one only reads it.</summary>
    [Theory]
    [InlineData(nameof(Listed.Adds))]
    [InlineData(nameof(Listed.Copies))]
    public void A_list_that_is_null_is_found_first(string method)
        => Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(typeof(Listed).Assembly.Location, $"{typeof(Listed).FullName!.Replace('+', '.')}.{method}").Methods);

    internal static class Listed
    {
        public static void Adds(List<int>? items, int[] values, int i) => items!.Add(values[i]);

        public static int[] Copies(List<int>? items) => items!.ToArray();
    }

    [Flags]
    internal enum Uses
    {
        None,
        Fry,
        Bake
    }

    internal sealed class Pan
    {
        public double Weight;
        public int Count;
        public bool IsClean;
        public Uses Uses;
    }

    internal static class Flagged
    {
        public static bool BehindTheRead(Pan? pan) => pan!.IsClean && !pan.Uses.HasFlag(Uses.Bake);

        public static bool BesideTheRead(Pan? pan, Uses uses)
        {
            bool isClean = pan!.IsClean;
            return isClean & uses.HasFlag(Uses.Bake);
        }

        public static void Wash(Pan pan, Uses uses) { pan.IsClean = true; pan.Uses = uses; }
    }

    internal static class Divided
    {
        public static void OfTwoGiven(Pan? pan, double all, double by) { pan!.Weight += all / by; }

        public static void OfTwoKept(Pan? pan, double[] values)
        {
            double all = values[0], by = values[1];
            if (all > by) (all, by) = (by, all);
            pan!.Weight += all / by;
        }

        public static void OfTwoResults(Pan? pan, int all, int by) { pan!.Weight += Half(all) / Half(by); }

        public static void OfTwoHandedOn(Pan? pan, (double All, double By) values) { pan!.Weight += Same(values.All) / Same(values.By); }

        public static void OfOne(Pan? pan, bool isHalf, double by) { pan!.Weight += 1.0 / (isHalf ? by : 2.0); }

        public static void OfTwoNumbers(Pan? pan, int all, int by) { pan!.Count += all / by; }

        private static double Half(int value) => value * 0.5;

        private static T Same<T>(T value) => value;
    }

    private static class NumbersOrNot
    {
        public readonly record struct Pair(object? First, int Second);

        public static void OnlyNumbers(int a, string b, decimal c, BigInteger d, DateTime e, DayOfWeek f, int[] g, string[] h, int? i, (int, (string, decimal)) j, KeyValuePair<int, long> k, Guid l, int[][] m) { }

        public static void WithObjects(object a, object[] b, Pair c, (int, (string, object)) d, KeyValuePair<Version, int> e, Version f, List<int> g, ReadOnlySpan<int> h, ref int i, Pair? k, IComparable l, Action m, TypedReference n) { }
    }

    private static string[] MethodsOf(string type, bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        return [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == type).SelectMany(t => CilMethod.OfType(samples, t)).Where(static m => !m.IsPrivate).Select(m => $"{type}.{m.Name}")];
    }
}
