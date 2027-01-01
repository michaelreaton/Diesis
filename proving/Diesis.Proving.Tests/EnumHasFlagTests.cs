// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about <see cref="Enum.HasFlag"/> for <c>--propose</c>.</summary>
internal static class ProposedEnumFlags
{
    [Flags]
    public enum SmallMarks : sbyte
    {
        None = 0,
        First = 1,
        Second = 2,
        Sign = unchecked((sbyte)0x80),
    }

    [Flags]
    public enum SpanMarks
    {
        Default = 0,
        WithoutYears = 1,
        WithoutMonths = 2,
        MixedSigns = 4,
        DaysFirst = 8,
        DaysOnly = 3,
    }

    public static bool HasFlagItself(byte a, byte b)
        => ((SpanMarks)(a % 16)).HasFlag((SpanMarks)(b % 16)) == ((a % 16 & b % 16) == b % 16);

    public static bool SignedByteHasFlagMatchesMask(SmallMarks value, SmallMarks flag)
        => value.HasFlag(flag) == ((value & flag) == flag);

    /// <summary>Wrong for flag 0 and for multi-bit flags when only one bit matches.</summary>
    public static bool WrongHasFlagUsesNonZeroMask(SpanMarks value, SpanMarks flag)
        => value.HasFlag(flag) == ((value & flag) != 0);
}

/// <summary>
/// <see cref="Enum.HasFlag"/> has a model when both arguments come from the same concrete enum type, and stays refused
/// for different enum types, null, other boxed values, and type parameters not closed to one enum.
/// </summary>
public class EnumHasFlagTests
{
    private const string Samples = "Diesis.Samples.EnumFlags";
    private const string Refused = "Diesis.Samples.RefusedEnumFlags";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_enum_has_flag_model_agrees_with_dotnet(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("enum-flags");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        var random = new Random(7);
        int runs = 0, methods = 0;
        foreach ((MethodModel model, _) in models.Methods)
        {
            if (model.Method.TypeName != Samples) continue;
            methods++;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 200))
            {
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends))
                    wrong.Add($"{call}: the model {ends}, the method {exception ?? result?.Literal.ToString(System.Globalization.CultureInfo.InvariantCulture)}");
                runs++;
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.Equal(48, methods);
        Assert.True(runs > 1500, $"only {runs} runs");
    }

    [Fact]
    public void An_enum_has_flag_model_is_the_same_in_both_builds()
        => Assert.Equal(
            CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), Samples).Write(),
            CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(false), Samples).Write());

    [Theory]
    [InlineData("DifferentEnum")]
    [InlineData("DifferentWidthEnum")]
    [InlineData("NullFlag")]
    [InlineData("EnumParameterFlag")]
    [InlineData("EnumParameterReceiver")]
    [InlineData("BoxedReceiverLocal")]
    [InlineData("BoxedFlagLocal")]
    [InlineData("ConditionalBoxedSameEnum")]
    [InlineData("ConditionalBoxedMixedEnum")]
    [InlineData("ObjectCastFlag")]
    [InlineData("BoxedNullableReceiver")]
    [InlineData("OpenGeneric")]
    [InlineData("ClosedToSystemEnum")]
    [InlineData("ClosedGenericByte")]
    [InlineData("ClosedGenericSByte")]
    [InlineData("ClosedGenericShort")]
    [InlineData("ClosedGenericUShort")]
    [InlineData("BoxedFromHelper")]
    public void An_unsupported_enum_has_flag_is_refused_by_name(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            NotModeledException problem = Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, $"{Refused}.{method}"));
            Assert.False(string.IsNullOrWhiteSpace(problem.Construct), method);
        }
    }

    [Theory]
    [InlineData("TwoDifferentBoxed")]
    [InlineData("DifferentWidthBoxed")]
    [InlineData("NullBoxed")]
    [InlineData("BareCallvirtBoxed")]
    [InlineData("ConstrainedDifferentFlag")]
    [InlineData("ConstrainedNullFlag")]
    [InlineData("NonEnumBoxed")]
    public void Invalid_il_shapes_for_has_flag_are_refused(string method)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-hasflag-").FullName;
        try
        {
            string path = Path.Combine(folder, "HasFlagShapes.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("HasFlagShapes"), typeof(object).Assembly);
            ModuleBuilder module = assembly.DefineDynamicModule("HasFlagShapes");
            EnumBuilder first = module.DefineEnum("HasFlagShapes.First", TypeAttributes.Public, typeof(int));
            first.DefineLiteral("None", 0);
            first.DefineLiteral("One", 1);
            Type firstType = first.CreateType();
            EnumBuilder second = module.DefineEnum("HasFlagShapes.Second", TypeAttributes.Public, typeof(int));
            second.DefineLiteral("None", 0);
            second.DefineLiteral("One", 1);
            Type secondType = second.CreateType();
            EnumBuilder small = module.DefineEnum("HasFlagShapes.Small", TypeAttributes.Public, typeof(byte));
            small.DefineLiteral("None", (byte)0);
            small.DefineLiteral("One", (byte)1);
            Type smallType = small.CreateType();

            MethodInfo hasFlag = typeof(Enum).GetMethod(nameof(Enum.HasFlag))!;
            TypeBuilder holder = module.DefineType("HasFlagShapes.Cases", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);

            ILGenerator m1 = holder.DefineMethod("TwoDifferentBoxed", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [firstType, secondType]).GetILGenerator();
            m1.Emit(OpCodes.Ldarg_0); m1.Emit(OpCodes.Box, firstType);
            m1.Emit(OpCodes.Ldarg_1); m1.Emit(OpCodes.Box, secondType);
            m1.Emit(OpCodes.Call, hasFlag); m1.Emit(OpCodes.Ret);

            ILGenerator m1b = holder.DefineMethod("DifferentWidthBoxed", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [firstType, smallType]).GetILGenerator();
            m1b.Emit(OpCodes.Ldarg_0); m1b.Emit(OpCodes.Box, firstType);
            m1b.Emit(OpCodes.Ldarg_1); m1b.Emit(OpCodes.Box, smallType);
            m1b.Emit(OpCodes.Call, hasFlag); m1b.Emit(OpCodes.Ret);

            ILGenerator m2 = holder.DefineMethod("NullBoxed", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [firstType]).GetILGenerator();
            m2.Emit(OpCodes.Ldarg_0); m2.Emit(OpCodes.Box, firstType);
            m2.Emit(OpCodes.Ldnull);
            m2.Emit(OpCodes.Call, hasFlag); m2.Emit(OpCodes.Ret);

            ILGenerator m3 = holder.DefineMethod("BareCallvirtBoxed", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [firstType, firstType]).GetILGenerator();
            m3.Emit(OpCodes.Ldarg_0); m3.Emit(OpCodes.Box, firstType);
            m3.Emit(OpCodes.Ldarg_1); m3.Emit(OpCodes.Box, firstType);
            m3.Emit(OpCodes.Callvirt, hasFlag); m3.Emit(OpCodes.Ret);

            ILGenerator m4 = holder.DefineMethod("ConstrainedDifferentFlag", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [firstType, secondType]).GetILGenerator();
            m4.Emit(OpCodes.Ldarga_S, (byte)0);
            m4.Emit(OpCodes.Ldarg_1); m4.Emit(OpCodes.Box, secondType);
            m4.Emit(OpCodes.Constrained, firstType);
            m4.Emit(OpCodes.Callvirt, hasFlag); m4.Emit(OpCodes.Ret);

            ILGenerator m5 = holder.DefineMethod("ConstrainedNullFlag", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [firstType]).GetILGenerator();
            m5.Emit(OpCodes.Ldarga_S, (byte)0);
            m5.Emit(OpCodes.Ldnull);
            m5.Emit(OpCodes.Constrained, firstType);
            m5.Emit(OpCodes.Callvirt, hasFlag); m5.Emit(OpCodes.Ret);

            ILGenerator m6 = holder.DefineMethod("NonEnumBoxed", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [typeof(int), typeof(int)]).GetILGenerator();
            m6.Emit(OpCodes.Ldarg_0); m6.Emit(OpCodes.Box, typeof(int));
            m6.Emit(OpCodes.Ldarg_1); m6.Emit(OpCodes.Box, typeof(int));
            m6.Emit(OpCodes.Call, hasFlag); m6.Emit(OpCodes.Ret);

            holder.CreateType();
            assembly.Save(path);

            NotModeledException problem = Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, $"HasFlagShapes.Cases.{method}"));
            Assert.Contains("HasFlag", problem.Construct, StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    [Theory]
    [InlineData(nameof(ProposedEnumFlags.HasFlagItself))]
    [InlineData(nameof(ProposedEnumFlags.SignedByteHasFlagMatchesMask))]
    public void A_right_claim_about_has_flag_is_proved(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedEnumFlags).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitAccepted, text);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_wrong_claim_about_has_flag_gets_an_example()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedEnumFlags).FullName}.{nameof(ProposedEnumFlags.WrongHasFlagUsesNonZeroMask)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedEnumFlags.{nameof(ProposedEnumFlags.WrongHasFlagUsesNonZeroMask)}(", text, StringComparison.Ordinal);
    }
}
