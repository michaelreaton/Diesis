// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal static class ProposedFloats
{
    public static float Length(float x, float y) => MathF.Sqrt(x * x + y * y);
    public static float LengthInSteps(float x, float y) { float sum = x * x; sum += y * y; return MathF.Sqrt(sum); }
    public static float LengthTurned(float x, float y) => MathF.Sqrt(y * y + x * x);
    public static float LengthByDouble(float x, float y) => (float)Math.Sqrt((double)x * x + (double)y * y);
    public static float Sum(float[] values) { float sum = 0; foreach (float value in values) sum += value; return sum; }
    public static float SumByNumber(float[] values) { float sum = 0; for (int i = 0; i < values.Length; i++) sum += values[i]; return sum; }
    public static float SumFromTheEnd(float[] values) { float sum = 0; for (int i = values.Length - 1; i >= 0; i--) sum += values[i]; return sum; }
    public static float SumInDoubles(float[] values) { double sum = 0; foreach (float value in values) sum += value; return (float)sum; }
    public static float Rounded(ulong x) => x;
    public static float RoundedTwice(ulong x) => (float)(double)x;
    public static float OfLong(long x) => x;
    public static float OfLongTwice(long x) => (float)(double)x;
    public static float Cut(double x) => (float)x;
    public static float CutTwice(double x) => (float)(double)(float)x;
    public static bool IsItself(float x) { float same = x; return x == same; }
    public static bool IsANumber(float x) => !float.IsNaN(x);
    public static bool Always(float x) => x == x + 0 || true;
}

/// <summary>A <c>float</c> in a model: which calculations are made, in which order, and in which size.</summary>
public class FloatTests
{
    /// <summary>With Lean, <c>scripts/propose.sh</c> proves the first two, and leaves the others open that have no example.</summary>
    [Theory]
    [InlineData("Length", "LengthInSteps", false)]
    [InlineData("Sum", "SumByNumber", false)]
    [InlineData("IsItself", "IsANumber", false)]
    [InlineData("IsItself", "Always", true)]
    [InlineData("Length", "LengthByDouble", true)]
    [InlineData("Sum", "SumFromTheEnd", true)]
    [InlineData("Sum", "SumInDoubles", true)]
    public void Another_order_or_size_of_the_calculations_gets_an_example(string method, string other, bool hasExample)
    {
        string type = typeof(ProposedFloats).FullName!;
        (int exit, string text) = ProposeTests.Propose($"{type}.{method}", $"{type}.{other}", "--claim", "same");
        Assert.True(exit == (hasExample ? CheckExport.ExitRejected : CheckExport.ExitAccepted), text);
        Assert.Equal(hasExample, text.Contains("NO:", StringComparison.Ordinal));
    }

    /// <summary>These are where rounding to a <c>double</c> first gives another <c>float</c>. The model has a function of its own for each way, and both give what .NET does.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_whole_number_is_rounded_once_or_twice_as_the_code_says(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("floats");
        Type loaded = context.LoadFromAssemblyPath(path).GetType("Diesis.Samples.Floats", throwOnError: true)!;
        const ulong Large = (1UL << 63) + (1UL << 39) + 1;
        const long Signed = (1L << 62) + (1L << 38) + 1;
        Assert.Equal((0x5f000001u, 0x5f000000u), (Bits("OfULong", Large), Bits("OfULongByDouble", Large)));
        Assert.Equal((0x5e800001u, 0x5e800000u), (Bits("OfLong", Signed), Bits("OfLongByDouble", Signed)));
        Assert.Equal((0xde800001u, 0xde800000u), (Bits("OfLong", -Signed), Bits("OfLongByDouble", -Signed)));
        Assert.Equal((0x4b800000u, 0x4b800001u), (Bits("OfUInt", (1u << 24) + 1), Bits("OfUInt", (1u << 24) + 2)));
        Assert.Equal(0x3f800001u, Bits("RoundedOnce", 1f, BitConverter.UInt32BitsToSingle(0x33800001)));

        uint Bits(string name, params object[] given)
        {
            CodeModels models = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.Floats." + name);
            MethodModel model = models.Methods.Single(m => m.Model.Method.Name == name).Model;
            (ModelValue[] input, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, CompiledCodeSupport.Loaded(loaded.Assembly, model.Method), given, static place => Assert.Fail(place));
            Assert.True(new ModelRunner(models).Agrees(model, input, result, exception, out string ends), $"{name}({string.Join(", ", given)}): the model gives {ends}, .NET {result}");
            return (uint)result!.Arguments[0].Literal;
        }
    }

    /// <summary>
    /// <c>conv.r.un</c> is a conversion to a <c>float</c> only when <c>conv.r4</c> comes next. No compiler for C# writes the others.
    /// </summary>
    [Fact]
    public void A_float_and_a_double_are_never_taken_for_each_other()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-floats-").FullName;
        try
        {
            string path = Path.Combine(folder, "FloatShapes.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("FloatShapes"), typeof(object).Assembly);
            TypeBuilder type = assembly.DefineDynamicModule("FloatShapes").DefineType("FloatShapes.Cases", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            Method("Once", typeof(float), [typeof(ulong)], static il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_R_Un); il.Emit(OpCodes.Conv_R4); });
            Method("NothingBetween", typeof(float), [typeof(ulong)], static il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_R_Un); il.Emit(OpCodes.Nop); il.Emit(OpCodes.Conv_R4); });
            Method("ByDouble", typeof(float), [typeof(ulong)], static il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_R_Un); il.Emit(OpCodes.Conv_R8); il.Emit(OpCodes.Conv_R4); });
            // Two ways lead to conv.r4. In the second method it comes next to conv.r.un all the same, and .NET takes the two as one.
            Method("FromTwoSides", typeof(float), [typeof(ulong), typeof(double), typeof(bool)], static il =>
            {
                Label other = il.DefineLabel(), end = il.DefineLabel();
                il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Brtrue, other);
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_R_Un); il.Emit(OpCodes.Br, end);
                il.MarkLabel(other); il.Emit(OpCodes.Ldarg_1);
                il.MarkLabel(end); il.Emit(OpCodes.Conv_R4);
            });
            Method("FallsIn", typeof(float), [typeof(ulong), typeof(double), typeof(bool)], static il =>
            {
                Label first = il.DefineLabel(), end = il.DefineLabel();
                il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Brfalse, first);
                il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Br, end);
                il.MarkLabel(first); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Conv_R_Un);
                il.MarkLabel(end); il.Emit(OpCodes.Conv_R4);
            });
            Method("OfOneSize", typeof(double), [typeof(float), typeof(double)], static il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Add); });
            Method("Compared", typeof(bool), [typeof(float), typeof(double)], static il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ceq); });
            Method("GivenBack", typeof(float), [typeof(double)], static il => il.Emit(OpCodes.Ldarg_0));
            Method("Kept", typeof(double), [typeof(double)], static il => { il.DeclareLocal(typeof(float)); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Stloc_0); il.Emit(OpCodes.Ldloc_0); il.Emit(OpCodes.Conv_R8); });
            Method("Handed", typeof(float), [typeof(double)], static il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, typeof(MathF).GetMethod("Sqrt")!); });
            Method("Chosen", typeof(double), [typeof(float), typeof(double), typeof(bool)], static il =>
            {
                Label other = il.DefineLabel(), end = il.DefineLabel();
                il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Brtrue, other);
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Br, end);
                il.MarkLabel(other); il.Emit(OpCodes.Ldarg_1);
                il.MarkLabel(end); il.Emit(OpCodes.Conv_R8);
            });
            type.CreateType();
            assembly.Save(path);

            var context = LoadedCopies.New("shapes");
            Assembly compiled = CompiledCodeSupport.LoadCopy(context, path);
            const ulong Large = (1UL << 63) + (1UL << 39) + 1;
            Assert.Equal(0x5f000001u, Agrees("Once", Large));
            foreach (string shape in new[] { "NothingBetween", "ByDouble" }) Assert.Equal(0x5f000000u, Agrees(shape, Large));
            Assert.Equal((0x5f000000u, 0x3dcccccdu), (Agrees("FromTwoSides", Large, 0.1, false), Agrees("FromTwoSides", Large, 0.1, true)));
            foreach (string shape in new[] { "FallsIn", "OfOneSize", "Compared", "GivenBack", "Kept", "Handed", "Chosen" })
                Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "FloatShapes.Cases." + shape));

            uint Agrees(string shape, params object[] given)
            {
                CodeModels models = CompiledCodeTests.ModelsOf(path, "FloatShapes.Cases." + shape);
                MethodModel model = models.Methods.Single().Model;
                (ModelValue[] input, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, CompiledCodeSupport.Loaded(compiled, model.Method), given, static place => Assert.Fail(place));
                Assert.True(new ModelRunner(models).Agrees(model, input, result, exception, out string ends), $"{shape}({string.Join(", ", given)}): the model gives {ends}, .NET {result}");
                return (uint)result!.Arguments[0].Literal;
            }

            void Method(string name, Type result, Type[] parameters, Action<ILGenerator> body)
            {
                ILGenerator il = type.DefineMethod(name, MethodAttributes.Public | MethodAttributes.Static, result, parameters).GetILGenerator();
                body(il);
                il.Emit(OpCodes.Ret);
            }
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }
}
