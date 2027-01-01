// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Threading;
using Diesis.Proving.Agreement;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Methods that fill an <c>out</c> struct, or a struct in a local variable, field by field. What is there before is unknown, so a model may neither have it nor take it for zeros, and each field has to be written on every way.
/// </summary>
public sealed class FieldByFieldTests
{
    private const string Samples = "Diesis.Samples.";
    private const string Unwritten = "a variable that is read before it is written";
    private const string OnePlace = "two references that may be to one place";

    /// <summary>Each of them has a model. .NET runs them beside it, also with one place for two references where the model has no condition that forbids it.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_struct_that_is_filled_field_by_field_has_a_model(bool optimized)
    {
        string[] found = Found(CompiledCodeSupport.Samples(optimized), Samples + "FieldByField");
        Assert.All(found, static line => Assert.StartsWith("Same\t", line, StringComparison.Ordinal));
        Assert.Equal(36, found.Length);
    }

    /// <summary>The second line of such a method can read what the first one has written, when two references are to one place. Its model is that of calls where they are not, and says so.</summary>
    [Theory]
    [InlineData("FieldByField.Add", "left and result; right and result")]
    [InlineData("FieldByField.Cycle", "from and result")]
    [InlineData("FieldByFieldOfReals.Cross", "left and result; right and result")]
    [InlineData("FieldByField.Nested", "to and result")]
    [InlineData("FieldByField.OfAnObject", "holder and result")]
    [InlineData("FieldByField.OfAReadOnlyField", "steps and result")]
    [InlineData("FieldByField.OfAnInitSetter", "steps and result")]
    [InlineData("FieldByField.OfAnObjectInside", "holder.Steps and result")]
    [InlineData("FieldByField.OfAnyObject", "it and result")]
    [InlineData("FieldByField.OfTwoTypes", "one and two")]
    [InlineData("FieldByField.OfDotnet", "from and result")]
    [InlineData("FieldByField.OfOtherNumbers", "")]
    [InlineData("FieldByField.TwoOfThem", "one and two")]
    [InlineData("FieldByField.Added", "")]
    [InlineData("FieldByField.Twice", "")]
    [InlineData("FieldByField.InAnotherOrder", "")]
    [InlineData("FieldByField.StructsHandedOut", "")]
    public void A_model_asks_for_a_place_of_its_own_for_the_result(string method, string places)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            MethodModel model = CodeModels.ModelOf(Assert.Single(CodeModels.Find(library.Open(path), Samples + method)));
            Assert.Equal(places, string.Join("; ", model.DifferentPlaces().Select(static p => $"{p.First} and {p.Second}")));
        }
    }

    /// <summary>.NET gives another answer when both are one place, so the condition is needed.</summary>
    [Fact]
    public void With_one_place_for_both_the_method_gives_something_else()
    {
        var context = LoadedCopies.New("one-place");
        Assembly loaded = context.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true));
        MethodInfo cycle = loaded.GetType(Samples + "FieldByField", throwOnError: true)!.GetMethod("Cycle")!;
        Type step = loaded.GetType(Samples + "Step3", throwOnError: true)!;
        var apart = new DynamicMethod("Apart", typeof(string), [], loaded.ManifestModule, skipVisibility: true);
        var asOne = new DynamicMethod("AsOne", typeof(string), [], loaded.ManifestModule, skipVisibility: true);
        Write(apart.GetILGenerator(), 1);
        Write(asOne.GetILGenerator(), 0);
        Assert.Equal("2 3 1", apart.Invoke(null, null));
        Assert.Equal("2 3 2", asOne.Invoke(null, null));

        void Write(ILGenerator code, int into)
        {
            LocalBuilder[] steps = [code.DeclareLocal(step), code.DeclareLocal(step)];
            string[] fields = ["X", "Y", "Z"];
            for (int i = 0; i < fields.Length; i++)
            {
                code.Emit(OpCodes.Ldloca, steps[0]);
                code.Emit(OpCodes.Ldc_I4, i + 1);
                code.Emit(OpCodes.Stfld, step.GetField(fields[i])!);
            }
            code.Emit(OpCodes.Ldloca, steps[0]);
            code.Emit(OpCodes.Ldloca, steps[into]);
            code.Emit(OpCodes.Call, cycle);
            code.Emit(OpCodes.Ldstr, "{0} {1} {2}");
            foreach (string field in fields)
            {
                code.Emit(OpCodes.Ldloc, steps[into]);
                code.Emit(OpCodes.Ldfld, step.GetField(field)!);
                code.Emit(OpCodes.Box, typeof(int));
            }
            code.Emit(OpCodes.Call, typeof(string).GetMethod(nameof(string.Format), [typeof(string), typeof(object), typeof(object), typeof(object)])!);
            code.Emit(OpCodes.Ret);
        }
    }

    /// <summary>A constructor can hand on a <c>readonly</c> field with its object, and so can an <c>init</c> setter. So the condition is needed there, too.</summary>
    [Fact]
    public void With_the_readonly_field_of_an_object_the_method_gives_something_else()
    {
        var context = LoadedCopies.New("readonly-field");
        Assembly loaded = context.LoadFromAssemblyPath(CompiledCodeSupport.Samples(true));
        Type step = loaded.GetType(Samples + "Step3", throwOnError: true)!, holder = loaded.GetType(Samples + "StepsThatStay", throwOnError: true)!;
        object given = Activator.CreateInstance(step)!;
        for (int i = 0; i < 3; i++) step.GetField("XYZ"[i].ToString())!.SetValue(given, i + 1);
        object made = Activator.CreateInstance(holder, given)!;
        holder.GetProperty("Next")!.SetValue(made, given);
        foreach (object? left in (object?[])[holder.GetField("At")!.GetValue(made), holder.GetProperty("Next")!.GetValue(made)])
            Assert.Equal("2 3 2", string.Join(' ', "XYZ".Select(name => step.GetField(name.ToString())!.GetValue(left))));
    }

    [Theory]
    [InlineData("IntoOneOfItsOwn", OnePlace)]
    [InlineData("CallsWhatEndsInTheMiddle", "a call that can fail in a try block")]
    [InlineData("WithAText", Unwritten)]
    [InlineData("WithAnObject", Unwritten)]
    [InlineData("WithAnArray", Unwritten)]
    public void What_is_not_known_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false]) Assert.Equal(construct, Refusal(CompiledCodeSupport.Samples(optimized), $"{Samples}FieldsWithoutAModel.{method}"));
    }

    /// <summary>With <c>ref</c> each of these methods has a model that is given what was there. With the mark of <c>out</c> on the same code nobody knows it, and there is none.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_was_there_before_is_in_no_model(bool optimized)
    {
        const string All = Samples + "NotEachField.";
        string path = CompiledCodeSupport.Samples(optimized);
        string[] known = Found(path, All);
        Assert.Equal(12, known.Length);
        Assert.All(known, static line => Assert.StartsWith("Same\t", line, StringComparison.Ordinal));
        string folder = Directory.CreateTempSubdirectory("diesis-out-").FullName;
        try
        {
            string marked = Path.Combine(folder, Path.GetFileName(path));
            File.WriteAllBytes(marked, WithTheMarkOfOut(File.ReadAllBytes(path), "NotEachField"));
            string[] found = Found(marked, All);
            Assert.Equal(known.Length, found.Length);
            Assert.All(found, static line => Assert.True(line.StartsWith("Refused\t", StringComparison.Ordinal) && line.EndsWith("\t" + Unwritten, StringComparison.Ordinal), line));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>Puts the mark of <c>out</c> on each <c>ref result</c> of a class. It is a number in the table of the parameters.</summary>
    private static byte[] WithTheMarkOfOut(byte[] assembly, string type)
    {
        using var file = new PEReader(new MemoryStream(assembly));
        MetadataReader metadata = file.GetMetadataReader();
        int table = file.PEHeaders.MetadataStartOffset + metadata.GetTableMetadataOffset(TableIndex.Param), size = metadata.GetTableRowSize(TableIndex.Param);
        TypeDefinition found = metadata.TypeDefinitions.Select(metadata.GetTypeDefinition).Single(t => metadata.StringComparer.Equals(t.Name, type));
        foreach (ParameterHandle handle in found.GetMethods().SelectMany(m => metadata.GetMethodDefinition(m).GetParameters()))
        {
            Parameter parameter = metadata.GetParameter(handle);
            if (!metadata.StringComparer.Equals(parameter.Name, "result")) continue;
            Assert.Equal(default, parameter.Attributes);
            assembly[table + ((MetadataTokens.GetRowNumber(handle) - 1) * size)] = (byte)ParameterAttributes.Out;
        }
        return assembly;
    }

    private static string Refusal(string path, string method)
    {
        using var library = CodeLibrary.Beside(path);
        return Assert.Throws<NotModeledException>(() => CodeModels.ModelOf(Assert.Single(CodeModels.Find(library.Open(path), method)))).Construct;
    }

    /// <summary>What the comparison with .NET says about each method with this in its name.</summary>
    internal static string[] Found(string assembly, string only)
    {
        string report = Path.GetTempFileName();
        try
        {
            var check = new LibraryCheck(assembly, report, 200, only);
            Exception? problem = null;
            // As the program itself does it: the models of long methods need more than an ordinary stack.
            var thread = new Thread(() =>
            {
                try
                {
                    while (!check.Run(0, 1)) { }
                }
                catch (Exception e)
                {
                    problem = e;
                }
            }, 512 << 20);
            thread.Start();
            thread.Join();
            Assert.Null(problem);
            return [.. File.ReadAllLines(report).Skip(1).Where(static line => !line.StartsWith("begin\t", StringComparison.Ordinal))];
        }
        finally
        {
            File.Delete(report);
        }
    }
}
