// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>A condition behind <c>catch</c>, and <c>throw;</c>. That the models of ordinary ones agree with .NET is in <see cref="CompiledCodeTests"/>. Here is what has no model.</summary>
public sealed class ConditionTests
{
    /// <summary>.NET asks all conditions up to the block that catches before it runs any <c>finally</c>. A model runs one after the other, so it is refused where that can be seen.</summary>
    [Theory]
    [InlineData("AskedBeforeAFinally", "a condition of a catch block that is asked before a finally block runs")]
    [InlineData("AskedAgainBeforeAFinally", "a condition of a catch block that is asked before a finally block runs")]
    [InlineData("AnyLength", "a new array of any length where the end of the memory is caught")]
    [InlineData("AnyLengthInTheCondition", "a new array of any length where the end of the memory is caught")]
    [InlineData("Message", "a reference that is not known")]
    [InlineData("OtherType", "a test of an exception for a type that is no exception")]
    public void What_a_model_cannot_say_about_a_condition_behind_catch_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedConditions." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    /// <summary>A condition ends with 0 or 1. What .NET does with another number, or with a way out of a condition, is written nowhere, and C# writes no such code.</summary>
    [Theory]
    [InlineData("as C# writes it", null)]
    [InlineData("two", "a damaged condition of a catch block")]
    [InlineData("the number itself", "a damaged condition of a catch block")]
    [InlineData("a jump to the end with a number", "a damaged condition of a catch block")]
    [InlineData("a choice of jumps to the end", "a damaged condition of a catch block")]
    [InlineData("the exception below the answer", "a damaged condition of a catch block")]
    [InlineData("the exception below the answer where nothing fails", "a damaged condition of a catch block")]
    [InlineData("nothing below an instruction that takes two", "a damaged condition of a catch block")]
    [InlineData("nothing below an instruction that takes two where nothing fails", "a damaged condition of a catch block")]
    [InlineData("a variable that is not there, where nothing fails", "a variable that does not exist")]
    [InlineData("an argument that is not there, where nothing fails", "a variable that does not exist")]
    [InlineData("an interface", "a catch block for an interface")]
    public void A_condition_that_is_not_as_a_compiler_writes_it_is_refused(string way, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            LocalBuilder result = code.DeclareLocal(typeof(int));
            code.BeginExceptionBlock();
            code.Emit(OpCodes.Ldc_I4_5);
            if (!way.EndsWith("where nothing fails", StringComparison.Ordinal))
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Div);
            }
            code.Emit(OpCodes.Stloc, result);
            code.BeginExceptFilterBlock();
            Label end = code.DefineLabel(), other = code.DefineLabel();
            if (way != "an interface" && !way.StartsWith("the exception", StringComparison.Ordinal)) code.Emit(OpCodes.Pop);
            switch (way)
            {
                case "the exception below the answer" or "the exception below the answer where nothing fails":
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                case "nothing below an instruction that takes two" or "nothing below an instruction that takes two where nothing fails":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Cgt_Un);
                    break;
                case "a variable that is not there, where nothing fails" or "an argument that is not there, where nothing fails":
                    code.Emit(way.StartsWith("a variable", StringComparison.Ordinal) ? OpCodes.Ldloc : OpCodes.Ldarg, (short)99);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Ceq);
                    break;
                case "an interface":
                    // Every exception is of this one, and its base classes do not say so.
                    code.Emit(OpCodes.Isinst, typeof(System.Runtime.Serialization.ISerializable));
                    code.Emit(OpCodes.Dup);
                    code.Emit(OpCodes.Brtrue, other);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Br, end);
                    code.MarkLabel(other);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                case "as C# writes it":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Cgt_Un);
                    break;
                case "two":
                    code.Emit(OpCodes.Ldc_I4_2);
                    break;
                case "the number itself":
                    code.Emit(OpCodes.Ldarg_0);
                    break;
                case "a jump to the end with a number":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Bge, other);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Br, end);
                    code.MarkLabel(other);
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                default:
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Brtrue, end);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldc_I4_0);
                    break;
            }
            code.MarkLabel(end);
            code.BeginCatchBlock(null!);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldc_I4_7);
            code.Emit(OpCodes.Stloc, result);
            code.EndExceptionBlock();
            code.Emit(OpCodes.Ldloc, result);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>.NET reads a block that handles an exception before the method runs, also when nothing in the method can fail. It runs nothing of a method with such a block as here.</summary>
    [Theory]
    [InlineData("as C# writes it", null)]
    [InlineData("nothing left to take", "a damaged block for an exception")]
    [InlineData("two depths at one place", "a damaged block for an exception")]
    [InlineData("a variable that is not there", "a variable that does not exist")]
    [InlineData("an argument that is not there", "a variable that does not exist")]
    public void A_block_for_an_exception_that_never_comes_is_read_too(string way, string? construct)
    {
        foreach (bool isLast in (bool[])[false, true])
        {
            KeptDelegateTests.Check(construct, "Use", module =>
            {
                TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
                ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
                LocalBuilder result = code.DeclareLocal(typeof(int));
                code.BeginExceptionBlock();
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(OpCodes.Stloc, result);
                if (isLast) code.BeginFinallyBlock();
                else code.BeginCatchBlock(typeof(Exception));
                if (!isLast) code.Emit(OpCodes.Pop);
                Label other = code.DefineLabel();
                switch (way)
                {
                    case "nothing left to take":
                        code.Emit(OpCodes.Pop);
                        break;
                    case "two depths at one place":
                        code.Emit(OpCodes.Ldarg_0);
                        code.Emit(OpCodes.Brtrue, other);
                        code.Emit(OpCodes.Ldc_I4_1);
                        code.MarkLabel(other);
                        break;
                    case "a variable that is not there" or "an argument that is not there":
                        code.Emit(way.StartsWith("a variable", StringComparison.Ordinal) ? OpCodes.Ldloc : OpCodes.Ldarg, (short)99);
                        code.Emit(OpCodes.Pop);
                        break;
                    default:
                        code.Emit(OpCodes.Ldarg_0);
                        code.Emit(OpCodes.Brtrue, other);
                        code.Emit(OpCodes.Nop);
                        code.MarkLabel(other);
                        break;
                }
                code.EndExceptionBlock();
                code.Emit(OpCodes.Ldloc, result);
                code.Emit(OpCodes.Ret);
                return [user];
            }, runs: construct is null);
        }
    }

    /// <summary>
    /// A block for an exception is inside of another one as a whole, and the inner one stands first in the list. Only blocks that catch can belong to the same <c>try</c>. .NET runs nothing of a method in which that is not so,
    /// also when nothing in it fails.
    /// </summary>
    [Theory]
    [InlineData("as C# writes them", null)]
    [InlineData("a finally and a catch for the same block", "a damaged try block")]
    [InlineData("the outer one first", "a damaged try block")]
    [InlineData("one that begins in the middle of the other", "a damaged try block")]
    [InlineData("one that watches itself", "a damaged try block")]
    public void Blocks_for_exceptions_that_do_not_lie_in_one_another_are_refused(string way, string? construct)
        => KeptDelegateTests.Check(construct, "Use", static module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            LocalBuilder result = code.DeclareLocal(typeof(int));
            code.BeginExceptionBlock();
            Give(1);
            code.BeginExceptionBlock();
            Give(2);
            Give(3);
            code.BeginCatchBlock(typeof(DivideByZeroException));
            code.Emit(OpCodes.Pop);
            Give(4);
            code.EndExceptionBlock();
            code.BeginFinallyBlock();
            Give(5);
            code.EndExceptionBlock();
            code.Emit(OpCodes.Ldloc, result);
            code.Emit(OpCodes.Ret);
            return [user];

            void Give(int number)
            {
                code.Emit(OpCodes.Ldc_I4, number);
                code.Emit(OpCodes.Stloc, result);
            }
        }, runs: construct is null, save: (assembly, path) =>
        {
            assembly.Save(path);
            byte[] file = File.ReadAllBytes(path);
            using var reader = new PEReader(new MemoryStream(file, writable: false));
            MetadataReader metadata = reader.GetMetadataReader();
            int address = metadata.GetMethodDefinition(metadata.MethodDefinitions.Single(m => metadata.StringComparer.Equals(metadata.GetMethodDefinition(m).Name, "Use"))).RelativeVirtualAddress;
            MethodBodyBlock body = reader.GetMethodBody(address);
            SectionHeader section = reader.PEHeaders.SectionHeaders[reader.PEHeaders.GetContainingSectionIndex(address)];
            // Behind the code, at the next multiple of four, the list has 12 bytes for each block: what it is (2), then where the block and its handler begin (2) and how long they are (1), and the type (4).
            int list = section.PointerToRawData + ((address + 12 + body.GetILReader().Length + 3) & ~3) - section.VirtualAddress;
            Assert.Equal((0x01, 4 + (2 * 12)), (file[list], file[list + 1]));
            Assert.Equal([ExceptionRegionKind.Catch, ExceptionRegionKind.Finally], body.ExceptionRegions.Select(static r => r.Kind));
            Span<byte> inner = file.AsSpan(list + 4, 12), outer = file.AsSpan(list + 16, 12);
            switch (way)
            {
                case "a finally and a catch for the same block":
                    inner[2..5].CopyTo(outer[2..]);
                    break;
                case "the outer one first":
                    byte[] first = inner.ToArray();
                    outer.CopyTo(inner);
                    first.CopyTo(outer);
                    break;
                case "one that begins in the middle of the other":
                    // Behind the number 2, which is 5 bytes for the number and 1 for the variable.
                    outer[4] -= (byte)(inner[2] + 6);
                    outer[2] = (byte)(inner[2] + 6);
                    break;
                case "one that watches itself":
                    outer[4] += outer[7];
                    break;
                default:
                    break;
            }
            File.WriteAllBytes(path, file);
        });

    /// <summary>The first piece of the block that catches has nothing in it that looks at the exception.</summary>
    [Fact]
    public void A_catch_block_can_begin_with_an_instruction_that_does_nothing()
        => KeptDelegateTests.Check(null, "Use", static module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            LocalBuilder result = code.DeclareLocal(typeof(int));
            Label again = code.DefineLabel(), end = code.DefineLabel();
            code.BeginExceptionBlock();
            code.Emit(OpCodes.Ldc_I4_5);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Div);
            code.Emit(OpCodes.Stloc, result);
            code.BeginCatchBlock(typeof(DivideByZeroException));
            code.Emit(OpCodes.Nop);
            code.MarkLabel(again);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldc_I4_7);
            code.Emit(OpCodes.Stloc, result);
            code.Emit(OpCodes.Leave, end);
            // Nobody comes here, and yet the place that it goes to begins a new piece.
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Br, again);
            code.EndExceptionBlock();
            code.MarkLabel(end);
            code.Emit(OpCodes.Ldloc, result);
            code.Emit(OpCodes.Ret);
            return [user];
        }, runs: true);
}
