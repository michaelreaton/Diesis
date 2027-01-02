// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Reflection;
using System.Reflection.Emit;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Conditions about memory on the stack. They are read in their compiled form.</summary>
internal static class ProposedStackMemory
{
    public static bool BeginsWithZeros(int i)
    {
        Span<int> few = stackalloc int[4];
        return few[i & 3] == 0;
    }

    /// <summary>Wrong: the other elements stay zero.</summary>
    public static bool AWriteIsEverywhere(int value, int i)
    {
        Span<int> few = stackalloc int[4];
        few[1] = value;
        return few[i & 3] == value;
    }
}

/// <summary>Spans over <c>stackalloc</c>: <see cref="CompiledCodeTests"/> compares the samples with .NET, and here is what C# writes only in <c>unsafe</c> code. It is emitted, so that no project has to allow that.</summary>
public class StackMemoryTests
{
    private static readonly ConstructorInfo SpanOfMemory = typeof(Span<int>).GetConstructor([typeof(void*), typeof(int)])!;

    [Theory]
    [InlineData("Cleared", null)]
    [InlineData("NotCleared", "memory that is not cleared")]
    [InlineData("TwoSpansOfOneMemory", "a span over memory")]
    [InlineData("SpanOfAPart", "a span over memory")]
    [InlineData("SpanOfMore", "a span over memory")]
    [InlineData("GivenBack", "a span in a method that gives one back")]
    [InlineData("InEachRound", "memory on the stack in a loop")]
    [InlineData("KeptForTheNextRound", "a reference, a pointer or a type parameter")]
    [InlineData("KeptAsANumberForTheNextRound", "the type nuint")]
    [InlineData("KeptBesideTheSpan", "a reference, a pointer or a type parameter")]
    [InlineData("TheAddress", "arithmetic with objects")]
    public void Only_one_span_over_all_of_cleared_memory_has_a_model(string method, string? construct)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-stack-memory").FullName;
        try
        {
            string path = Path.Combine(folder, "Emitted.dll");
            Emit(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "Emitted." + method));
            Exception? problem = Record.Exception(() => new CodeModels().Add(found));
            if (construct is null) Assert.Null(problem);
            else Assert.Equal(construct, Assert.IsType<NotModeledException>(problem).Construct);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    [Fact]
    public void A_claim_that_is_wrong_about_the_zeros_gets_an_example()
    {
        string name = typeof(ProposedStackMemory).FullName!;
        (int exit, string text) = ProposeTests.Propose($"{name}.{nameof(ProposedStackMemory.AWriteIsEverywhere)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("NO: ProposedStackMemory.AWriteIsEverywhere(", text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{name}.{nameof(ProposedStackMemory.BeginsWithZeros)}").Exit);
    }

    private static void Emit(string path)
    {
        var assembly = new PersistedAssemblyBuilder(new AssemblyName("Emitted"), typeof(object).Assembly);
        TypeBuilder type = assembly.DefineDynamicModule("Emitted").DefineType("Emitted", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        Method("Cleared", typeof(int), il => { Memory(il, 16); Span(il, 4); First(il); });
        Method("NotCleared", typeof(int), il => { Memory(il, 16); Span(il, 4); First(il); }).InitLocals = false;
        Method("TwoSpansOfOneMemory", typeof(int), il => { Memory(il, 16); il.Emit(OpCodes.Dup); Span(il, 4); il.Emit(OpCodes.Stloc_0); Span(il, 4); First(il); });
        Method("SpanOfAPart", typeof(int), il => { Memory(il, 16); Span(il, 3); First(il); });
        Method("SpanOfMore", typeof(int), il => { Memory(il, 16); Span(il, 5); First(il); });
        Method("GivenBack", typeof(Span<int>), il => { Memory(il, 16); Span(il, 4); il.Emit(OpCodes.Ret); });
        Method("TheAddress", typeof(int), il => { Memory(il, 16); il.Emit(OpCodes.Conv_I4); il.Emit(OpCodes.Ret); });
        Method("InEachRound", typeof(int), il =>
        {
            Label next = il.DefineLabel();
            il.DeclareLocal(typeof(int));
            il.Emit(OpCodes.Ldc_I4_3);
            il.Emit(OpCodes.Stloc_1);
            il.MarkLabel(next);
            Memory(il, 16);
            Span(il, 4);
            il.Emit(OpCodes.Stloc_0);
            il.Emit(OpCodes.Ldloc_1);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Sub);
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Stloc_1);
            il.Emit(OpCodes.Brtrue, next);
            il.Emit(OpCodes.Ldloc_0);
            First(il);
        });
        // Each round makes a span of the same memory, and finds there what the round before has written.
        Method("KeptForTheNextRound", typeof(int), il => InRounds(il, typeof(void*)));
        Method("KeptAsANumberForTheNextRound", typeof(int), il => InRounds(il, typeof(nuint)));
        Method("KeptBesideTheSpan", typeof(int), il =>
        {
            LocalBuilder kept = il.DeclareLocal(typeof(void*));
            Memory(il, 16);
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Stloc, kept);
            Span(il, 4);
            il.Emit(OpCodes.Stloc_0);
            il.Emit(OpCodes.Ldloc, kept);
            Span(il, 4);
            First(il);
        });
        type.CreateType();
        assembly.Save(path);

        MethodBuilder Method(string name, Type returns, Action<ILGenerator> write)
        {
            MethodBuilder method = type.DefineMethod(name, MethodAttributes.Public | MethodAttributes.Static, returns, []);
            ILGenerator il = method.GetILGenerator();
            il.DeclareLocal(typeof(Span<int>));
            write(il);
            return method;
        }

        static void InRounds(ILGenerator il, Type address)
        {
            Label next = il.DefineLabel();
            LocalBuilder left = il.DeclareLocal(typeof(int)), kept = il.DeclareLocal(address), last = il.DeclareLocal(typeof(int));
            il.Emit(OpCodes.Ldc_I4_3);
            il.Emit(OpCodes.Stloc, left);
            Memory(il, 16);
            il.Emit(OpCodes.Stloc, kept);
            il.MarkLabel(next);
            il.Emit(OpCodes.Ldloc, kept);
            Span(il, 4);
            il.Emit(OpCodes.Stloc_0);
            Element(il);
            il.Emit(OpCodes.Ldind_I4);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Add);
            il.Emit(OpCodes.Stloc, last);
            Element(il);
            il.Emit(OpCodes.Ldloc, last);
            il.Emit(OpCodes.Stind_I4);
            il.Emit(OpCodes.Ldloc, left);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Sub);
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Stloc, left);
            il.Emit(OpCodes.Brtrue, next);
            il.Emit(OpCodes.Ldloc, last);
            il.Emit(OpCodes.Ret);
        }

        static void Memory(ILGenerator il, int bytes)
        {
            il.Emit(OpCodes.Ldc_I4, bytes);
            il.Emit(OpCodes.Conv_U);
            il.Emit(OpCodes.Localloc);
        }

        static void Span(ILGenerator il, int length)
        {
            il.Emit(OpCodes.Ldc_I4, length);
            il.Emit(OpCodes.Newobj, SpanOfMemory);
        }

        static void First(ILGenerator il)
        {
            il.Emit(OpCodes.Stloc_0);
            Element(il);
            il.Emit(OpCodes.Ldind_I4);
            il.Emit(OpCodes.Ret);
        }

        static void Element(ILGenerator il)
        {
            il.Emit(OpCodes.Ldloca_S, (byte)0);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Call, typeof(Span<int>).GetProperty("Item")!.GetMethod!);
        }
    }
}
