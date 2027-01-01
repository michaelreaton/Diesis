// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Conditions about counts of bits. They are read in their compiled form.</summary>
internal static class ProposedBits
{
    public static bool ALongHasAtMost64Ones(ulong x) => BitOperations.PopCount(x) <= 64;
    public static bool OnlyZeroHasNoOne(ulong x) => BitOperations.PopCount(x) == 0 == (x == 0);
    public static bool OnlyZeroHasAllZerosAbove(uint x) => BitOperations.LeadingZeroCount(x) == 32 == (x == 0);
    public static bool TheLowestOneIsWhereTheZerosEnd(ulong x) => x == 0 || (x >> BitOperations.TrailingZeroCount(x) & 1) == 1;
    public static bool TheLogarithmIsThatOfAPowerNotAbove(uint x) => x == 0 || 1u << BitOperations.Log2(x) <= x;
    public static bool TurnedAndTurnedBack(uint x, int by) => BitOperations.RotateRight(BitOperations.RotateLeft(x, by), by) == x;
    public static bool ANumberNeedsOneToTenBytes(ulong x) => (70 - BitOperations.LeadingZeroCount(x | 1)) / 7 is >= 1 and <= 10;
    public static bool ThePowerIsNotBelow(uint x) => x > 1u << 31 || BitOperations.RoundUpToPowerOf2(x) >= x;

    /// <summary>Wrong for the largest number only.</summary>
    public static bool ALongHasLessThan64Ones(ulong x) => BitOperations.PopCount(x) < 64;

    /// <summary>Wrong for zero only.</summary>
    public static bool ThereIsAlwaysAnEnd(uint x) => BitOperations.TrailingZeroCount(x) < 32;

    /// <summary>Wrong for a number above the highest power: there the result is zero.</summary>
    public static bool ThePowerIsNeverBelow(uint x) => BitOperations.RoundUpToPowerOf2(x) >= x;
}

/// <summary>Uses of a signed <c>Log2</c>. The runtime replaces the call, and in .NET 10 and 11 what it puts there does not always do what the code of the method says.</summary>
internal static class SignedLogarithms
{
    public static int OfInt(int x) => int.Log2(x);
    public static long OfLong(long x) => long.Log2(x);

    /// <summary>.NET 11 throws for the number before it looks into the array.</summary>
    public static int AfterAnElement(int[] numbers, int i, int x) => numbers[i] + int.Log2(x);

    /// <summary>.NET 10 and 11 call the method an invalid program.</summary>
    public static int OfAConstant() => int.Log2(-1);

    /// <summary>Also where nothing comes to the call.</summary>
    public static int WhereNothingComes(int x)
    {
        if (x == 0)
        {
            if (x != 0) return int.Log2(-1);
        }
        return x + 1;
    }

    /// <summary>The delegate and the call have one token, and the call is the second one.</summary>
    public static int BehindADelegateOfIt(int x)
    {
        if (x == 0)
        {
            if (x != 0)
            {
                Func<int, int> logarithm = int.Log2;
                return logarithm(x) + int.Log2(-1);
            }
        }
        return x + 1;
    }

    public static int InAHandlerThatCatchesNothing(int x)
    {
        try { return x + 1; }
        catch (InvalidOperationException) { return (int)nint.Log2(-1); }
    }

    public static int ForATypeParameter(int x) => Of(x);
    private static T Of<T>(T x) where T : IBinaryInteger<T>
    {
        if (x == T.Zero)
        {
            if (x != T.Zero) return T.Log2(x);
        }
        return x + T.One;
    }

    public static int InAStaticConstructor(int x) => x + WithALogarithm.One;

    private static class WithALogarithm
    {
        public static readonly int One = From(1);
        private static int From(int x) => x > 0 ? x : (int)long.Log2(-1);
    }

    public static uint OfUIntForATypeParameter(uint x) => LogarithmOf(x);
    private static T LogarithmOf<T>(T x) where T : IBinaryInteger<T> => T.Log2(x);
    public static uint OfUInt(uint x) => uint.Log2(x);
    public static ulong OfULong(ulong x) => ulong.Log2(x);
    public static short OfShort(short x) => short.Log2(x);
}

/// <summary>The counts of bits, of which the Lean library says what they are. <see cref="CompiledCodeTests"/> runs the same samples on the values that all samples get, and here are those where a count changes.</summary>
public class BitOperationsTests
{
    /// <summary>Zero, everything, each single bit, everything below each bit and everything from it on, each with its neighbours.</summary>
    private static IEnumerable<ulong> WhereACountChanges()
        => Enumerable.Range(0, 64).Select(static n => 1UL << n).SelectMany(static bit => new[] { bit, bit - 1, bit + 1, ~bit, 0 - bit, bit | 1, bit | 1UL << 63, bit | 1UL << 31 }).Append(ulong.MaxValue).Distinct();

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_kernel_counts_bits_as_dotnet_does(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.Bits Diesis.Samples.DoublesOfBits.Of Diesis.Samples.DoublesOfBits.OfSigned Diesis.Samples.DoublesOfBits.Short Diesis.Samples.DoublesOfBits.ShortOfSigned");
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        int runs = 0;
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            KernelTerms terms = CompiledCodeSupport.WithLoopsOfAtMost(100, file, checker);
            foreach (LeanDefinition model in models.Definitions)
                checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));
            foreach ((MethodModel model, string name) in models.Methods.Where(m => m.Item1.Method.Assembly.Path == path))
            {
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                Type[] types = [.. compiled.GetParameters().Select(static p => p.ParameterType)];
                int turns = 0;
                foreach (ulong bits in WhereACountChanges())
                {
                    // How far to turn: also by nothing, by more than all bits, and by less than nothing.
                    object?[] input = [.. types.Select((t, i) => Of(t, i == 0 ? bits : (ulong)(turns++ % 140 - 70)))];
                    (LeanTerm got, LeanTerm expected) = CompiledCodeSupport.Run(model, name, compiled, input, static _ => { });
                    runs++;
                    // Of what bits give that stand for no number, a model says no more than that it is no number.
                    Type? given = (compiled as MethodInfo)?.ReturnType;
                    bool isKnown = given == typeof(double) ? !double.IsNaN(BitConverter.UInt64BitsToDouble(bits)) : given != typeof(float) || !float.IsNaN(BitConverter.UInt32BitsToSingle((uint)bits));
                    if (checker.IsDefEq(terms.Of(got), terms.Of(expected)) != isKnown) wrong.Add($"{model.Method.Display} on ({string.Join(", ", input)}) gives {expected.Write()}");
                }
            }
        });
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 12000, $"only {runs} runs");
    }

    private static object Of(Type type, ulong bits) => Type.GetTypeCode(type) switch
    {
        TypeCode.SByte => (sbyte)bits,
        TypeCode.Byte => (byte)bits,
        TypeCode.Int16 => (short)bits,
        TypeCode.UInt16 => (ushort)bits,
        TypeCode.Int32 => (int)bits,
        TypeCode.UInt32 => (uint)bits,
        TypeCode.Int64 => (long)bits,
        TypeCode.UInt64 => bits,
        _ => throw new ArgumentException(type.Name),
    };

    [Theory]
    [InlineData("Of", "System.BitConverter.DoubleToUInt64Bits")]
    [InlineData("SignedOf", "System.BitConverter.DoubleToInt64Bits")]
    [InlineData("OfShort", "System.BitConverter.SingleToUInt32Bits")]
    [InlineData("SignedOfShort", "System.BitConverter.SingleToInt32Bits")]
    [InlineData("Checksum", "System.Numerics.BitOperations.Crc32C")]
    [InlineData("OfNative", "nuint")]
    [InlineData("Power", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerByACall", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerInACall", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerOfAConstant", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerOfAField", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerOfShort", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerOfAShortField", "Math.Pow in a method that makes a number of bits")]
    [InlineData("PowerOfAShortAsLong", "Math.Pow in a method that makes a number of bits")]
    public void What_a_model_cannot_say_about_bits_is_refused_by_name(string method, string named)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "Diesis.Samples.OtherBits." + method));
            Assert.Contains(named, Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Message, StringComparison.Ordinal);
        }
    }

    /// <summary><c>Math.Pow</c> tells the bits that are called signalling from other ones, and a model has one value for a constant that is no number. C# writes no such constant.</summary>
    [Theory]
    [InlineData(0x7ff8000000000000, false, true)]
    [InlineData(-0x0008000000000000, false, true)]
    [InlineData(-1, false, true)]
    [InlineData(0x7ff0000000000000, false, true)]
    [InlineData(0x7ff0000000000001, false, false)]
    [InlineData(-0x000fffffffffffff, false, false)]
    [InlineData(0x7fc00000, true, true)]
    [InlineData(-0x00400000, true, true)]
    [InlineData(-1, true, true)]
    [InlineData(0x7f800000, true, true)]
    [InlineData(0x7f800001, true, false)]
    [InlineData(-0x007fffff, true, false)]
    public void A_constant_that_is_a_signalling_NaN_is_refused(long bits, bool isShort, bool hasModel)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-bits-").FullName;
        try
        {
            string path = Path.Combine(folder, "ConstantOfBits.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("ConstantOfBits"), typeof(object).Assembly);
            TypeBuilder type = assembly.DefineDynamicModule("ConstantOfBits").DefineType("ConstantOfBits.Case", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            Type number = isShort ? typeof(float) : typeof(double);
            ILGenerator code = type.DefineMethod("Power", MethodAttributes.Public | MethodAttributes.Static, number, [number]).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            if (isShort) code.Emit(OpCodes.Ldc_R4, BitConverter.Int32BitsToSingle((int)bits));
            else code.Emit(OpCodes.Ldc_R8, BitConverter.Int64BitsToDouble(bits));
            code.Emit(OpCodes.Call, (isShort ? typeof(MathF) : typeof(Math)).GetMethod("Pow")!);
            code.Emit(OpCodes.Ret);
            type.CreateType();
            assembly.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "ConstantOfBits.Case.Power"));
            if (hasModel) Assert.NotNull(new CodeModels().Add(found));
            else Assert.Contains("a constant that is a signalling NaN", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Message, StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(folder, true);
        }
    }

    [Theory]
    [InlineData(nameof(SignedLogarithms.OfInt), false)]
    [InlineData(nameof(SignedLogarithms.OfLong), false)]
    [InlineData(nameof(SignedLogarithms.AfterAnElement), false)]
    [InlineData(nameof(SignedLogarithms.OfAConstant), false)]
    [InlineData(nameof(SignedLogarithms.WhereNothingComes), false)]
    [InlineData(nameof(SignedLogarithms.BehindADelegateOfIt), false)]
    [InlineData(nameof(SignedLogarithms.InAHandlerThatCatchesNothing), false)]
    [InlineData(nameof(SignedLogarithms.ForATypeParameter), false)]
    [InlineData(nameof(SignedLogarithms.InAStaticConstructor), false)]
    [InlineData(nameof(SignedLogarithms.OfUIntForATypeParameter), true)]
    [InlineData(nameof(SignedLogarithms.OfUInt), true)]
    [InlineData(nameof(SignedLogarithms.OfULong), true)]
    [InlineData(nameof(SignedLogarithms.OfShort), true)]
    public void A_logarithm_has_a_model_only_where_the_runtime_does_what_its_code_says(string method, bool hasModel)
    {
        string path = typeof(SignedLogarithms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), $"{typeof(SignedLogarithms).FullName}.{method}"));
        if (hasModel) Assert.NotNull(new CodeModels().Add(found));
        else Assert.Contains("a logarithm of a signed number", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Message, StringComparison.Ordinal);
    }

    /// <summary>Why a method is refused for a call that it never makes. In a newer .NET, where this does not hold any more, the rule can go.</summary>
    [Fact]
    public void A_logarithm_of_a_constant_below_zero_ends_a_method_before_its_first_instruction()
    {
        Assert.Throws<InvalidProgramException>(static () => SignedLogarithms.InAHandlerThatCatchesNothing(5));
        Assert.Throws<InvalidProgramException>(static () => SignedLogarithms.BehindADelegateOfIt(5));
        // Without tiers, .NET compiles a method once and well, and sees that nothing comes to these.
        if (Environment.GetEnvironmentVariable("DOTNET_TieredCompilation") == "0") return;
        Assert.Throws<InvalidProgramException>(static () => SignedLogarithms.WhereNothingComes(5));
        Assert.IsType<InvalidProgramException>(Assert.Throws<TypeInitializationException>(static () => SignedLogarithms.InAStaticConstructor(5)).InnerException);
    }

    [Theory]
    [InlineData(nameof(ProposedBits.ALongHasLessThan64Ones), "18446744073709551615")]
    [InlineData(nameof(ProposedBits.ThereIsAlwaysAnEnd), "0")]
    [InlineData(nameof(ProposedBits.ThePowerIsNeverBelow), "")]
    public void A_wrong_claim_about_bits_gets_an_example(string name, string number)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedBits).FullName}.{name}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedBits.{name}({number}", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedBits.ALongHasAtMost64Ones))]
    [InlineData(nameof(ProposedBits.OnlyZeroHasNoOne))]
    [InlineData(nameof(ProposedBits.OnlyZeroHasAllZerosAbove))]
    [InlineData(nameof(ProposedBits.TheLowestOneIsWhereTheZerosEnd))]
    [InlineData(nameof(ProposedBits.TheLogarithmIsThatOfAPowerNotAbove))]
    [InlineData(nameof(ProposedBits.TurnedAndTurnedBack))]
    [InlineData(nameof(ProposedBits.ANumberNeedsOneToTenBytes))]
    [InlineData(nameof(ProposedBits.ThePowerIsNotBelow))]
    public void There_is_no_example_against_a_right_claim_about_bits(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedBits).FullName}.{name}");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }
}
