// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// An array, a span and a <c>Memory&lt;T&gt;</c> are an array in a model. .NET does not ask which of them an instruction is given: a span in the place of an array is read as the address of one. No compiler writes that, so the
/// code is written here.
/// </summary>
public class OperandTypeTests
{
    private const string Other = "a value of another type than its variable";
    private static readonly ConstructorInfo PartOfArray = typeof(Span<int>).GetConstructor([typeof(int[]), typeof(int), typeof(int)])!;
    private static readonly MethodInfo LengthOfSpan = typeof(Span<int>).GetProperty("Length")!.GetMethod!, LengthOfMemory = typeof(Memory<int>).GetProperty("Length")!.GetMethod!;

    [Theory]
    [InlineData("a part for the span", null)]
    [InlineData("a part or all for the span", null)]
    [InlineData("the array of another one", null)]
    [InlineData("null for the array", null)]
    [InlineData("a span for the array", Other)]
    [InlineData("a memory for the array", Other)]
    [InlineData("a span for the memory", Other)]
    [InlineData("an array for the span", Other)]
    [InlineData("an array of others for the array", Other)]
    [InlineData("an array or a span for the array", Other)]
    [InlineData("a span made in the memory", Other)]
    [InlineData("a span made in the array", Other)]
    [InlineData("the length of a span of a memory", Other)]
    [InlineData("the length of a span", Other)]
    [InlineData("a span for the parameter of a method", Other)]
    [InlineData("a span through a reference to the array", Other)]
    [InlineData("a span as the object of a method", Other)]
    [InlineData("a span in an array of arrays", Other)]
    [InlineData("a span where no way leads to", Other)]
    [InlineData("a reference to a number for the span", Other)]
    [InlineData("a reference to a number for the array", Other)]
    [InlineData("an array for a reference to a number", Other)]
    public void Each_of_them_goes_only_where_one_of_its_type_belongs(string way, string? construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            MethodBuilder helper = user.DefineMethod("Count", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int[])]);
            ILGenerator code = helper.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldlen);
            code.Emit(OpCodes.Conv_I4);
            code.Emit(OpCodes.Ret);

            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int[]), typeof(Memory<int>), typeof(byte[]), typeof(int[]), typeof(int[][])]).GetILGenerator();
            LocalBuilder span = code.DeclareLocal(typeof(Span<int>)), memory = code.DeclareLocal(typeof(Memory<int>)), array = code.DeclareLocal(typeof(int[]));
            Label other = code.DefineLabel(), end = code.DefineLabel();
            switch (way)
            {
                case "a part for the span":
                    Part();
                    code.Emit(OpCodes.Stloc, span);
                    LengthOf(span, LengthOfSpan);
                    break;
                case "a part or all for the span":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldlen);
                    code.Emit(OpCodes.Brtrue, other);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Newobj, typeof(Span<int>).GetConstructor([typeof(int[])])!);
                    code.Emit(OpCodes.Br, end);
                    code.MarkLabel(other);
                    Part();
                    code.MarkLabel(end);
                    code.Emit(OpCodes.Stloc, span);
                    LengthOf(span, LengthOfSpan);
                    break;
                case "the array of another one":
                    code.Emit(OpCodes.Ldarg_3);
                    code.Emit(OpCodes.Starg_S, (byte)0);
                    LengthOfArray(() => code.Emit(OpCodes.Ldarg_0));
                    break;
                case "null for the array":
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Stloc, array);
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                case "a span for the array":
                    Part();
                    code.Emit(OpCodes.Starg_S, (byte)0);
                    LengthOfArray(() => code.Emit(OpCodes.Ldarg_0));
                    break;
                case "a memory for the array":
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Starg_S, (byte)0);
                    LengthOfArray(() => code.Emit(OpCodes.Ldarg_0));
                    break;
                case "a span for the memory":
                    Part();
                    code.Emit(OpCodes.Starg_S, (byte)1);
                    code.Emit(OpCodes.Ldarga_S, (byte)1);
                    code.Emit(OpCodes.Call, LengthOfMemory);
                    break;
                case "an array for the span":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Stloc, span);
                    LengthOf(span, LengthOfSpan);
                    break;
                case "an array of others for the array":
                    code.Emit(OpCodes.Ldarg_2);
                    code.Emit(OpCodes.Stloc, array);
                    LengthOfArray(() => code.Emit(OpCodes.Ldloc, array));
                    break;
                case "an array or a span for the array":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldlen);
                    code.Emit(OpCodes.Brtrue, end);
                    code.Emit(OpCodes.Pop);
                    Part();
                    code.MarkLabel(end);
                    code.Emit(OpCodes.Stloc, array);
                    LengthOfArray(() => code.Emit(OpCodes.Ldloc, array));
                    break;
                case "a span made in the memory" or "a span made in the array":
                    code.Emit(OpCodes.Ldloca, way == "a span made in the memory" ? memory : array);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Call, PartOfArray);
                    if (way == "a span made in the memory") LengthOf(memory, LengthOfMemory);
                    else LengthOfArray(() => code.Emit(OpCodes.Ldloc, array));
                    break;
                case "the length of a span of a memory":
                    LengthOf(memory, LengthOfSpan);
                    break;
                case "the length of a span":
                    LengthOfArray(Part);
                    break;
                case "a span for the parameter of a method":
                    Part();
                    code.Emit(OpCodes.Call, helper);
                    break;
                case "a span through a reference to the array":
                    code.Emit(OpCodes.Ldloca, array);
                    Part();
                    code.Emit(OpCodes.Stind_Ref);
                    LengthOfArray(() => code.Emit(OpCodes.Ldloc, array));
                    break;
                case "a reference to a number for the span" or "a reference to a number for the array":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4_0);
                    code.Emit(OpCodes.Ldelema, typeof(int));
                    if (way == "a reference to a number for the span")
                    {
                        code.Emit(OpCodes.Stloc, span);
                        LengthOf(span, LengthOfSpan);
                        break;
                    }
                    code.Emit(OpCodes.Stloc, array);
                    LengthOfArray(() => code.Emit(OpCodes.Ldloc, array));
                    break;
                case "an array for a reference to a number":
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Stloc, code.DeclareLocal(typeof(int).MakeByRefType()));
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                case "a span as the object of a method":
                    Part();
                    code.Emit(OpCodes.Callvirt, typeof(Array).GetProperty("Length")!.GetMethod!);
                    break;
                case "a span in an array of arrays":
                    code.Emit(OpCodes.Ldarg_S, (byte)4);
                    code.Emit(OpCodes.Ldc_I4_0);
                    Part();
                    code.Emit(OpCodes.Stelem_Ref);
                    code.Emit(OpCodes.Ldc_I4_1);
                    break;
                default:
                    code.Emit(OpCodes.Ldc_I4_1);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Brfalse, other);
                    code.Emit(OpCodes.Ret);
                    code.MarkLabel(other);
                    Part();
                    code.Emit(OpCodes.Stloc, array);
                    break;
            }
            code.Emit(OpCodes.Ret);
            return [user];

            void Part()
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Newobj, PartOfArray);
            }

            void LengthOf(LocalBuilder variable, MethodInfo length)
            {
                code.Emit(OpCodes.Ldloca, variable);
                code.Emit(OpCodes.Call, length);
            }

            void LengthOfArray(Action load)
            {
                load();
                code.Emit(OpCodes.Ldlen);
                code.Emit(OpCodes.Conv_I4);
            }
        });

    /// <summary>A <c>ReadOnlySpan&lt;T&gt;</c> gives a place, too, and .NET lets an instruction write there. In C# nobody can.</summary>
    [Theory]
    [InlineData(false, "a change in a text or in a table of the code")]
    [InlineData(true, "a change through a ReadOnlySpan")]
    public void Nothing_is_written_into_a_text(bool isOfAnArray, string construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            ILGenerator code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(char[])]).GetILGenerator();
            LocalBuilder span = code.DeclareLocal(typeof(ReadOnlySpan<char>));
            if (isOfAnArray)
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Newobj, typeof(ReadOnlySpan<char>).GetConstructor([typeof(char[])])!);
            }
            else
            {
                code.Emit(OpCodes.Ldstr, "abcd");
                code.Emit(OpCodes.Call, typeof(MemoryExtensions).GetMethod("AsSpan", [typeof(string)])!);
            }
            code.Emit(OpCodes.Stloc, span);
            code.Emit(OpCodes.Ldloca, span);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Call, typeof(ReadOnlySpan<char>).GetProperty("Item")!.GetMethod!);
            code.Emit(OpCodes.Ldc_I4_S, (sbyte)90);
            code.Emit(OpCodes.Stind_I2);
            code.Emit(OpCodes.Ldloca, span);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Call, typeof(ReadOnlySpan<char>).GetProperty("Item")!.GetMethod!);
            code.Emit(OpCodes.Ldind_U2);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>A called method does not either, one of .NET or another one. What a method without parameters gives as a <c>ReadOnlySpan&lt;T&gt;</c> can be a table that others have, and to them the model would say nothing.</summary>
    [Theory]
    [InlineData(false, "a change through a ReadOnlySpan")]
    [InlineData(true, "a value of another type than its variable")]
    public void No_called_method_writes_into_a_table(bool isSpan, string construct)
        => KeptDelegateTests.Check(construct, "Use", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            MethodBuilder table = user.DefineMethod("Table", MethodAttributes.Public | MethodAttributes.Static, typeof(ReadOnlySpan<char>), []);
            HandWrittenCodeTests.Write(table.GetILGenerator(), [OpCodes.Ldc_I4_2, (OpCodes.Newarr, typeof(char)), (OpCodes.Newobj, typeof(ReadOnlySpan<char>).GetConstructor([typeof(char[])])!), OpCodes.Ret]);
            // It gives the place another value and the old one again, so nothing has changed when it ends.
            MethodBuilder putsBack = user.DefineMethod("PutsBack", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(char).MakeByRefType()]);
            ILGenerator code = putsBack.GetILGenerator();
            LocalBuilder old = code.DeclareLocal(typeof(char));
            HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, OpCodes.Ldind_U2, (OpCodes.Stloc, old), OpCodes.Ldarg_0, OpCodes.Ldc_I4_7, OpCodes.Stind_I2, OpCodes.Ldarg_0, (OpCodes.Ldloc, old), OpCodes.Stind_I2, OpCodes.Ldc_I4_1, OpCodes.Ret]);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), []).GetILGenerator();
            LocalBuilder from = code.DeclareLocal(typeof(ReadOnlySpan<char>)), to = code.DeclareLocal(typeof(ReadOnlySpan<char>));
            Label isNot = code.DefineLabel();
            HandWrittenCodeTests.Write(code,
            [
                (OpCodes.Call, table), (OpCodes.Stloc, from), (OpCodes.Call, table), (OpCodes.Stloc, to),
                .. isSpan
                    ? (object[])[
                        (OpCodes.Ldloc, from), (OpCodes.Call, typeof(System.Text.Ascii).GetMethod("IsValid", [typeof(ReadOnlySpan<char>)])!), (OpCodes.Brfalse, isNot),
                        (OpCodes.Ldloc, from), (OpCodes.Ldloc, to), (OpCodes.Call, typeof(MemoryExtensions).GetMethod("ToLowerInvariant", [typeof(ReadOnlySpan<char>), typeof(Span<char>)])!), OpCodes.Ret]
                    : [(OpCodes.Ldloca, to), OpCodes.Ldc_I4_0, (OpCodes.Call, typeof(ReadOnlySpan<char>).GetProperty("Item")!.GetMethod!), (OpCodes.Call, putsBack), OpCodes.Ret],
                isNot, OpCodes.Ldc_I4_0, OpCodes.Ret,
            ]);
            return [user];
        });

    /// <summary>A property that only gives an array is looked at where somebody asks for it, and in a damaged one the instruction can name an argument or a variable that is not there.</summary>
    [Theory]
    [InlineData("its object", null)]
    [InlineData("an argument", "a variable that does not exist")]
    [InlineData("a variable", "a variable that does not exist")]
    [InlineData("a variable that is written", "a variable that does not exist")]
    public void A_damaged_property_is_refused_where_it_is_asked(string names, string? construct)
        => KeptDelegateTests.Check(construct, "Array", module =>
        {
            TypeBuilder shelf = KeptDelegateTests.Class(module, "Shelf", false);
            FieldBuilder items = shelf.DefineField("_items", typeof(int[]), FieldAttributes.Private);
            MethodBuilder given = shelf.DefineMethod("get_Items", MethodAttributes.Public, typeof(int[]), []);
            ILGenerator code = given.GetILGenerator();
            if (names == "a variable that is written")
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Stloc_1);
            }
            code.Emit(names == "an argument" ? OpCodes.Ldarg_3 : names == "a variable" ? OpCodes.Ldloc_2 : OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldfld, items);
            code.Emit(OpCodes.Ret);
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            code = user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [shelf]).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, given);
            code.Emit(OpCodes.Ldlen);
            code.Emit(OpCodes.Conv_I4);
            code.Emit(OpCodes.Ret);
            return [shelf, user];
        });

    /// <summary>In a damaged file a method can have no code, and an instruction can call a type. Both are refused, and end in no other error.</summary>
    [Theory]
    [InlineData(true, "code that runs past its end")]
    [InlineData(false, "code that cannot be read")]
    public void A_damaged_method_is_refused(bool hasNoCode, string construct)
    {
        const string Method = "Diesis.Samples.Parts.Joined";
        string path = CompiledCodeSupport.Samples(true), folder = Directory.CreateTempSubdirectory("diesis-damaged-").FullName;
        try
        {
            byte[] file = File.ReadAllBytes(path);
            using (var library = CodeLibrary.Beside(path))
            using (var reader = new PEReader(new MemoryStream(file)))
            {
                int address = Assert.Single(CodeModels.Find(library.Open(path), Method)).Address;
                SectionHeader section = reader.PEHeaders.SectionHeaders[reader.PEHeaders.GetContainingSectionIndex(address)];
                int start = address - section.VirtualAddress + section.PointerToRawData;
                // This is a method with variables, so its size stands in four bytes of its own, and its code begins behind twelve.
                Assert.Equal(3, file[start] & 3);
                if (hasNoCode) BinaryPrimitives.WriteInt32LittleEndian(file.AsSpan(start + 4), 0);
                else
                {
                    CilInstruction call = CilCode.Read(reader.GetMethodBody(address).GetILReader(), Method).First(static i => i.Operation == ILOpCode.Call);
                    BinaryPrimitives.WriteInt32LittleEndian(file.AsSpan(start + 12 + call.Offset + 1), MetadataTokens.GetToken(MetadataTokens.TypeDefinitionHandle(2)));
                }
            }
            string damaged = Path.Combine(folder, Path.GetFileName(path));
            File.WriteAllBytes(damaged, file);
            using var other = CodeLibrary.Beside(damaged);
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CodeModels.ModelOf(Assert.Single(CodeModels.Find(other.Open(damaged), Method)))).Construct);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }
}
