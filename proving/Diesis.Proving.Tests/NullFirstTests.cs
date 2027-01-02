// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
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
        Assert.Equal(49, methods.Length);
        Assert.All(methods, method => Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method)).Construct));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Where_it_is_certain_which_exception_comes_there_is_a_model(bool optimized)
    {
        string[] methods = MethodsOf("Diesis.Samples.OneFailure", optimized);
        Assert.Equal(45, methods.Length);
        Assert.All(methods, method => Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method).Methods));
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
        Assert.Equal(24, methods.Length);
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
