// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Which fields of code without <c>#nullable</c> may be null. All may, but those of which the code of their assembly shows that they never are.</summary>
public class OldFieldTests
{
    /// <summary>The names of the fields say it. Debug and Release builds of one source have to say the same, or a proof about the one would not hold for the other.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_code_of_an_assembly_shows_which_fields_are_null(bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        MetadataReader metadata = samples.Metadata;
        var wrong = new List<string>();
        int found = 0, there = 0, unseen = 0;
        foreach (TypeDefinitionHandle type in metadata.TypeDefinitions.Where(t => samples.NameOf(t).StartsWith("Diesis.Samples.OldFields.", StringComparison.Ordinal)))
        {
            foreach (FieldDefinitionHandle field in metadata.GetTypeDefinition(type).GetFields())
            {
                string name = CodeTypes.NameOf(metadata.GetString(metadata.GetFieldDefinition(field).Name)).TrimStart('_');
                if (name.StartsWith("s_", StringComparison.Ordinal)) name = name[2..];
                // It is there, and the code does not show it well enough.
                bool isUnseen = name.Equals("IsThereUnseen", StringComparison.OrdinalIgnoreCase) || name == "isThereUnseenToo";
                bool? expected = isUnseen || name.Equals("IsNull", StringComparison.OrdinalIgnoreCase) || name == "isNullToo" ? true : name.Equals("IsThere", StringComparison.OrdinalIgnoreCase) || name is "isThereToo" or "IsThereForAll" ? false : null;
                if (expected is not { } isNull || samples.NameOf(type).EndsWith(".NumbersOnly", StringComparison.Ordinal)) continue;
                if (isUnseen) unseen++;
                else if (isNull) found++;
                else there++;
                if (samples.NullMarkOf(field) != (isNull ? 2 : 0)) wrong.Add($"{samples.NameOf(type)}.{name}: {samples.NullMarkOf(field)}");
            }
        }
        Assert.Empty(wrong);
        Assert.Equal((110, 59, 10), (found, there, unseen));
    }

    /// <summary>What .NET does where no reason is left. Each of these methods comes upon null in a field with the name for it.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void In_dotnet_null_is_found_in_these_fields(bool optimized)
    {
        Type found = CompiledCodeSupport.LoadCopy(LoadedCopies.New("old-fields"), CompiledCodeSupport.Samples(optimized)).GetType("Diesis.Samples.OldFields.FoundNull", throwOnError: true)!;
        MethodInfo[] methods = found.GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly);
        Assert.Equal(10, methods.Length);
        Assert.All(methods, static method => Assert.IsType<NullReferenceException>(Assert.Throws<TargetInvocationException>(() => method.Invoke(null, null)).InnerException));
    }

    /// <summary>The object behind <c>yield</c> has nothing in <c>Current</c> before the first element.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_a_method_with_yield_gives_first_is_null(bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        FieldDefinitionHandle current = samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t).StartsWith("Diesis.Samples.OldFields.RowByRow.", StringComparison.Ordinal)).SelectMany(t => samples.Metadata.GetTypeDefinition(t).GetFields())
            .Single(f => samples.Metadata.GetString(samples.Metadata.GetFieldDefinition(f).Name) == "<>2__current");
        Assert.Equal(2, samples.NullMarkOf(current));
    }

    /// <summary>No compiler writes these. A <c>finally</c> has two ends, and the field is filled before one of them. And a method goes on as another one with <c>jmp</c>, which gets its arguments.</summary>
    [Theory]
    [InlineData("one end", false)]
    [InlineData("two ends, the first one without", true)]
    [InlineData("two ends, the last one without", true)]
    [InlineData("jmp", true)]
    public void A_field_that_is_filled_on_one_way_only_may_be_null_in_written_code_too(string what, bool isNull)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Ended", module =>
            {
                TypeBuilder shelf = module.DefineType("Shelf", TypeAttributes.Public);
                FieldBuilder name = shelf.DefineField("_name", typeof(string), FieldAttributes.Private);
                ConstructorBuilder made = shelf.DefineConstructor(MethodAttributes.Private, CallingConventions.HasThis, [typeof(bool)]);
                ILGenerator code = made.GetILGenerator();
                object[] fill = [OpCodes.Ldarg_0, (OpCodes.Ldstr, "none"), (OpCodes.Stfld, name)];
                Label other = code.DefineLabel();
                HandWrittenCodeTests.Write(code, [OpCodes.Ldarg_0, (OpCodes.Call, typeof(object).GetConstructor([])!)]);
                code.BeginExceptionBlock();
                code.BeginFinallyBlock();
                HandWrittenCodeTests.Write(code, what switch
                {
                    "two ends, the first one without" => [OpCodes.Ldarg_1, (OpCodes.Brtrue, other), OpCodes.Endfinally, other, .. fill],
                    "two ends, the last one without" => [OpCodes.Ldarg_1, (OpCodes.Brfalse, other), .. fill, OpCodes.Endfinally, other],
                    _ => fill,
                });
                code.EndExceptionBlock();
                code.Emit(OpCodes.Ret);
                MethodBuilder length = shelf.DefineMethod("Length", MethodAttributes.Public, typeof(int), []);
                HandWrittenCodeTests.Write(length.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Ldfld, name), (OpCodes.Callvirt, typeof(string).GetProperty("Length")!.GetMethod!), OpCodes.Ret]);
                MethodBuilder keep = shelf.DefineMethod("Keep", MethodAttributes.Private | MethodAttributes.Static, typeof(void), [shelf, typeof(string)]);
                HandWrittenCodeTests.Write(keep.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, name), OpCodes.Ret]);
                MethodBuilder set = shelf.DefineMethod("Set", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [shelf, typeof(string)]);
                HandWrittenCodeTests.Write(set.GetILGenerator(), what == "jmp" ? [(OpCodes.Jmp, keep)] : [OpCodes.Ldarg_0, (OpCodes.Ldstr, "other"), (OpCodes.Call, keep), OpCodes.Ret]);
                MethodBuilder test = shelf.DefineMethod("Try", MethodAttributes.Public | MethodAttributes.Static, typeof(int), []);
                object[] then = what == "jmp" ? [OpCodes.Dup, OpCodes.Ldnull, (OpCodes.Call, set)] : [];
                HandWrittenCodeTests.Write(test.GetILGenerator(), [OpCodes.Ldc_I4_0, (OpCodes.Newobj, made), .. then, (OpCodes.Call, length), OpCodes.Ret]);
                shelf.CreateType();
            });
            using CodeLibrary library = TwinTypesTests.Open(folder, "Ended");
            CodeAssembly read = library.Open(Path.Combine(folder, "Ended.dll"));
            Assert.True(read.TryFindType("Shelf", out TypeDefinitionHandle type));
            Assert.Equal(isNull ? 2 : 0, read.NullMarkOf(read.Metadata.GetTypeDefinition(type).GetFields().Single()));
            TwinTypesTests.InDotnet(folder, "Ended", assembly =>
            {
                MethodInfo test = assembly.GetType("Shelf")!.GetMethod("Try")!;
                if (isNull) Assert.IsType<NullReferenceException>(Assert.Throws<TargetInvocationException>(() => test.Invoke(null, null)).InnerException);
                else Assert.Equal(4, test.Invoke(null, null));
            });
        });

    /// <summary>An <c>[UnsafeAccessor]</c> writes to a private field, or calls a private constructor with null, and no instruction names the one or the other.</summary>
    [Theory]
    [InlineData(null)]
    [InlineData(UnsafeAccessorKind.Field)]
    [InlineData(UnsafeAccessorKind.Constructor)]
    public void A_field_that_an_accessor_reaches_may_be_null(UnsafeAccessorKind? kind)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder shelf = module.DefineType("Shelf", TypeAttributes.Public);
                FieldBuilder name = shelf.DefineField("_name", typeof(string), FieldAttributes.Private);
                ConstructorBuilder made = shelf.DefineConstructor(MethodAttributes.Private, CallingConventions.HasThis, [typeof(string)]);
                HandWrittenCodeTests.Write(made.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Call, typeof(object).GetConstructor([])!), OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, name), OpCodes.Ret]);
                MethodBuilder make = shelf.DefineMethod("Make", MethodAttributes.Public | MethodAttributes.Static, shelf, []);
                HandWrittenCodeTests.Write(make.GetILGenerator(), [(OpCodes.Ldstr, "none"), (OpCodes.Newobj, made), OpCodes.Ret]);
                MethodBuilder length = shelf.DefineMethod("Length", MethodAttributes.Public, typeof(int), []);
                HandWrittenCodeTests.Write(length.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Ldfld, name), (OpCodes.Callvirt, typeof(string).GetProperty("Length")!.GetMethod!), OpCodes.Ret]);
                MethodBuilder clear = shelf.DefineMethod("Clear", MethodAttributes.Public | MethodAttributes.Static, typeof(int), []);
                object[] code = kind switch
                {
                    UnsafeAccessorKind.Field => [(OpCodes.Call, make), OpCodes.Dup, (OpCodes.Call, ReadOnlyFieldsTests.Accessor(shelf, UnsafeAccessorKind.Field, "_name", [shelf], typeof(string).MakeByRefType())), OpCodes.Ldnull, OpCodes.Stind_Ref],
                    UnsafeAccessorKind.Constructor => [OpCodes.Ldnull, (OpCodes.Call, ReadOnlyFieldsTests.Accessor(shelf, UnsafeAccessorKind.Constructor, null, [typeof(string)], shelf))],
                    _ => [(OpCodes.Call, make)],
                };
                HandWrittenCodeTests.Write(clear.GetILGenerator(), [.. code, (OpCodes.Call, length), OpCodes.Ret]);
                shelf.CreateType();
            });
            string path = Path.Combine(folder, "Written.dll");
            if (kind is not null) ReadOnlyFieldsTests.TakeCode(path, "Renew");
            using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
            CodeAssembly read = library.Open(path);
            Assert.True(read.TryFindType("Shelf", out TypeDefinitionHandle type));
            Assert.Equal(kind is null ? 0 : 2, read.NullMarkOf(read.Metadata.GetTypeDefinition(type).GetFields().Single()));
            TwinTypesTests.InDotnet(folder, "Written", assembly =>
            {
                MethodInfo clear = assembly.GetType("Shelf")!.GetMethod("Clear")!;
                if (kind is null) Assert.Equal(4, clear.Invoke(null, null));
                else Assert.IsType<NullReferenceException>(Assert.Throws<TargetInvocationException>(() => clear.Invoke(null, null)).InnerException);
            });
        });

    /// <summary>The same for the parameters of such code, of which a model has a case for null when the code asks about them.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_method_shows_about_which_parameters_it_asks(bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        MetadataReader metadata = samples.Metadata;
        var wrong = new List<string>();
        int asked = 0, taken = 0;
        foreach (MethodDefinitionHandle handle in metadata.MethodDefinitions)
        {
            MethodDefinition method = metadata.GetMethodDefinition(handle);
            if (samples.NameOf(method.GetDeclaringType()) is not ("Diesis.Samples.OldParameters.Questions" or "Diesis.Samples.OldParameters.MoreQuestions" or "Diesis.Samples.OldParameters.Kept")) continue;
            bool isStatic = (method.Attributes & MethodAttributes.Static) != 0;
            foreach (Parameter parameter in method.GetParameters().Select(metadata.GetParameter).Where(static p => p.SequenceNumber > 0))
            {
                string name = metadata.GetString(parameter.Name);
                bool? expected = name.StartsWith("asked", StringComparison.Ordinal) ? true : name == "taken" ? false : null;
                if (expected is not { } isAsked) continue;
                if (isAsked) asked++;
                else taken++;
                if (samples.Nulls.Asks(handle, parameter.SequenceNumber - (isStatic ? 1 : 0)) != isAsked) wrong.Add($"{metadata.GetString(method.Name)}({name})");
            }
        }
        Assert.Empty(wrong);
        Assert.Equal((33, 15), (asked, taken));
    }

    /// <summary>Here the answer needs to know what another method gives back. It is the same when nobody has asked about a field before, or about another method.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_a_method_asks_does_not_depend_on_what_was_asked_before(bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        Assert.True(samples.TryFindType("Diesis.Samples.OldParameters.MoreQuestions", out TypeDefinitionHandle type));
        MethodDefinitionHandle method = samples.Metadata.GetTypeDefinition(type).GetMethods().Single(m => samples.Metadata.GetString(samples.Metadata.GetMethodDefinition(m).Name) == "BehindAnother");
        Assert.True(samples.Nulls.Asks(method, 0));
    }

    /// <summary>The case for null stands in the model, and only where the code asks.</summary>
    [Theory]
    [InlineData("Length", "(asked : Option (Array (BitVec 32)))", "if asked.isNone then 4294967295#32")]
    [InlineData("CheckedByHand", "(asked : Option (Array (BitVec 32)))", "if asked.isNone then .throws .argument")]
    [InlineData("ByAnotherTwice", "(taken : Array (BitVec 32)) (asked : Option (Array (BitVec 32)))", "ByAnother asked")]
    [InlineData("Only", "(taken : Array (BitVec 32))", ".value (BitVec.ofNat 32 taken.size)")]
    [InlineData("AfterUse", "(taken : Array (BitVec 32))", ".value (BitVec.ofNat 32 taken.size)")]
    public void A_model_has_the_case_about_which_the_code_asks(string method, string parameters, string contains)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string text = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.OldParameters.Questions." + method).Definitions[^1].Write();
            Assert.Contains($"Questions.{method} {parameters} :", text, StringComparison.Ordinal);
            Assert.Contains(contains, text, StringComparison.Ordinal);
        }
    }
}
