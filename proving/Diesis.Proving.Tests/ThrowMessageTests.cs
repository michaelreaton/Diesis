// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Resources;
using System.Runtime.CompilerServices;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about throw-only message paths for <c>--propose</c>.</summary>
internal static class ProposedThrowMessages
{
    public static int CheckedNonNegative(int x)
    {
        if (x < 0)
            throw new ArgumentOutOfRangeException(nameof(x), x, $"negative {x}");
        return x;
    }

    public static int CaughtNonNegative(int x)
    {
        try
        {
            if (x < 0)
                throw new ArgumentOutOfRangeException(nameof(x), x, string.Format("negative {0}", x));
            return x;
        }
        catch (ArgumentOutOfRangeException)
        {
            return -1;
        }
    }

    public static bool CheckedNonNegativeReturnsInput(ushort a)
        => CheckedNonNegative(a) == a;

    public static bool CaughtNonNegativeMatchesSign(int x)
        => CaughtNonNegative(x) == (x < 0 ? -1 : x);

    public static bool WrongCaughtReturnsZero(int x)
        => CaughtNonNegative(x) == (x < 0 ? 0 : x);
}

/// <summary>Messages with a text of any length, where the end of the memory is caught. .NET ends the memory at 1,073,741,791 characters.</summary>
internal static class LongMessages
{
    public static int ByFormat(string x) { try { throw new InvalidOperationException(string.Format("{0}{0}", x)); } catch (OutOfMemoryException) { return -1; } }
    public static int OfAShortText(int row) { try { throw new InvalidOperationException(string.Format("{0}{1}", "row ", row) + $"{"row "}{row}"); } catch (OutOfMemoryException) { return -1; } }
}

/// <summary>
/// Throw-only message building via <see cref="string.Format(string, object?)"/>, <see cref="FormattableString.Invariant"/>,
/// <see cref="DefaultInterpolatedStringHandler"/>, and verified embedded resources models exact exception types while refusing
/// throwing, mutating, non-terminating, non-throw-only, or message-reading forms.
/// </summary>
public class ThrowMessageTests
{
    private const string Samples = "Diesis.Samples.ThrowMessages";
    private const string Refused = "Diesis.Samples.RefusedThrowMessages";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_throw_message_model_agrees_with_dotnet(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var runner = new ModelRunner(models);
        var context = new System.Runtime.Loader.AssemblyLoadContext("throw-messages", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        var random = new Random(19);
        int runs = 0, methods = 0;
        foreach ((MethodModel model, _) in models.Methods)
        {
            if (model.Method.TypeName != Samples) continue;
            methods++;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 150))
            {
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends))
                    wrong.Add($"{call}: the model {ends}, the method {exception ?? result?.Literal.ToString(System.Globalization.CultureInfo.InvariantCulture)}");
                runs++;
            }
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.Equal(35, methods);
        Assert.True(runs > 1000, $"only {runs} runs");
    }

    [Fact]
    public void A_throw_message_model_is_the_same_in_both_builds()
        => Assert.Equal(
            CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), Samples).Write(),
            CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(false), Samples).Write());

    [Fact]
    public void A_message_before_a_loop_without_an_end_does_not_end_the_method()
    {
        foreach (bool optimized in new[] { true, false })
        {
            string text = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.ThrowMessagesAfterALoop.LoopAfterMessageBeforeThrow").Write();
            Assert.Contains("if x.slt 0#32 then .value (.next ())", text, StringComparison.Ordinal);
            Assert.Contains("Dotnet.loop", text, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void A_throwing_message_argument_produces_its_own_exception_before_the_outer_throw()
    {
        string path = CompiledCodeSupport.Samples(true);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var runner = new ModelRunner(models);

        void ExpectException(string methodName, ModelValue[] args, string expectedException)
        {
            MethodModel model = models.Methods.First(m => m.Model.Method.TypeName == Samples && m.Model.Method.Name == methodName).Model;
            Assert.True(runner.Agrees(model, args, null, expectedException, out string ends), $"{methodName}: expected {expectedException}, model {ends}");
        }

        var values = new ModelValues();
        ModelValue twoInts = values.Elements(ModelType.Bits32, [values.Literal(32, 10), values.Literal(32, 20)]);
        ExpectException("FormatIndexBeforeThrow", [twoInts, values.Literal(32, 5), values.Literal(32, unchecked((ulong)-1))], "System.IndexOutOfRangeException");
        ExpectException("FormatIndexBeforeThrow", [twoInts, values.Literal(32, 1), values.Literal(32, unchecked((ulong)-1))], "System.ArgumentException");
        ExpectException("InterpolatedDivideBeforeThrow", [values.Literal(32, unchecked((ulong)-1)), values.Literal(32, 0)], "System.DivideByZeroException");
        ExpectException("InterpolatedDivideBeforeThrow", [values.Literal(32, unchecked((ulong)-1)), values.Literal(32, 2)], "System.ArgumentException");
        ExpectException("InterpolatedNullPropertyBeforeThrow", [values.Characters(null), values.Literal(32, unchecked((ulong)-1))], "System.NullReferenceException");
        ExpectException("InterpolatedNullPropertyBeforeThrow", [values.Characters("ok"), values.Literal(32, unchecked((ulong)-1))], "System.ArgumentException");
    }

    /// <summary>The name of a parameter is short, and what the caller gives for it need not be.</summary>
    [Theory]
    [InlineData(nameof(LongMessages.ByFormat), "the method System.String.Format(string, object) with an argument whose text may fail or change state")]
    [InlineData(nameof(LongMessages.OfAShortText), null)]
    public void A_message_with_a_text_of_any_length_is_refused_where_the_end_of_the_memory_is_caught(string method, string? construct)
    {
        CodeModels ModelsOfIt() => CompiledCodeTests.ModelsOf(typeof(LongMessages).Assembly.Location, $"{typeof(LongMessages).FullName}.{method}");
        if (construct is null) Assert.NotEmpty(ModelsOfIt().Methods);
        else Assert.Equal(construct, Assert.Throws<NotModeledException>(ModelsOfIt).Construct);
    }

    [Theory]
    [InlineData("FormatWithNonConstantFormat")]
    [InlineData("FormatWithResourceAsFormat")]
    [InlineData("FormatWithUserClass")]
    [InlineData("FormatWithUserStruct")]
    [InlineData("FormatWithUntrackedObject")]
    [InlineData("FormatWithCustomProvider")]
    [InlineData("FormatDateTimeWithoutInvariant")]
    [InlineData("FormatDateOnlyWithoutInvariant")]
    [InlineData("FormatTimeOnlyWithoutInvariant")]
    [InlineData("FormatDateTimeOffsetWithoutInvariant")]
    [InlineData("InterpolatedWithUserClass")]
    [InlineData("InterpolatedWithUserStruct")]
    [InlineData("InterpolatedDateOnlyWithoutInvariant")]
    [InlineData("InterpolatedTimeOnlyWithoutInvariant")]
    [InlineData("InterpolatedWithCustomProvider")]
    [InlineData("InterpolatedWithInitialBuffer")]
    [InlineData("FormattableWithUserStruct")]
    [InlineData("ResourceMissingManifest")]
    [InlineData("MutatingUserToString")]
    [InlineData("NonTerminatingUserToString")]
    [InlineData("ContractFailedEvent")]
    [InlineData("CatchSameMethodReadsMessage")]
    [InlineData("CatchSameMethodReturnsMessage")]
    [InlineData("CatchSameMethodReadsParamName")]
    [InlineData("CatchSameMethodWithFilterOnMessage")]
    [InlineData("CatchFactoryReadsMessage")]
    [InlineData("CatchFactoryReadsParamName")]
    [InlineData("CatchCallerCallReadsMessage")]
    [InlineData("CatchCallerCallReadsParamName")]
    [InlineData("CatchCallerCallWithFilter")]
    [InlineData("MessageOnNonThrowPathUnused")]
    [InlineData("MessageBeforeACallThatCatches")]
    [InlineData("ResourceReturnedDirectly")]
    [InlineData("ResourceBuiltBeforeBranch")]
    [InlineData("ObjectArrayEscapes")]
    public void Unsafe_or_non_throw_only_message_shapes_are_refused(string method)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Refused}.{method}"));
    }

    [Theory]
    [InlineData("UnclosedBrace")]
    [InlineData("LoneClosingBrace")]
    [InlineData("OutOfRangeIndex")]
    [InlineData("FormatSpecifier")]
    [InlineData("HugeAlignment")]
    [InlineData("NullFormatString")]
    [InlineData("NullObjectArray")]
    [InlineData("AppendLiteralNull")]
    [InlineData("SatelliteFallbackResource")]
    [InlineData("NonStringResourceEntry")]
    [InlineData("InvertedResourceManager")]
    public void Invalid_format_and_resource_il_shapes_are_refused(string method)
    {
        string folder = Path.Combine(Path.GetTempPath(), $"diesis-throwmsg-{Guid.NewGuid():N}");
        Directory.CreateDirectory(folder);
        try
        {
            string path = Path.Combine(folder, "ThrowMessageShapes.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("ThrowMessageShapes"), typeof(object).Assembly);
            ConstructorInfo neutralCtor = typeof(NeutralResourcesLanguageAttribute).GetConstructor([typeof(string), typeof(UltimateResourceFallbackLocation)])!;
            assembly.SetCustomAttribute(new CustomAttributeBuilder(neutralCtor, ["en", UltimateResourceFallbackLocation.Satellite]));
            ModuleBuilder module = assembly.DefineDynamicModule("ThrowMessageShapes.dll");

            MethodInfo formatObj = typeof(string).GetMethod(nameof(string.Format), [typeof(string), typeof(object)])!;
            MethodInfo formatArr = typeof(string).GetMethod(nameof(string.Format), [typeof(string), typeof(object[])])!;
            ConstructorInfo argEx = typeof(ArgumentException).GetConstructor([typeof(string)])!;
            ConstructorInfo handlerCtor = typeof(DefaultInterpolatedStringHandler).GetConstructor([typeof(int), typeof(int)])!;
            MethodInfo appendLiteral = typeof(DefaultInterpolatedStringHandler).GetMethod(nameof(DefaultInterpolatedStringHandler.AppendLiteral), [typeof(string)])!;
            MethodInfo toStringAndClear = typeof(DefaultInterpolatedStringHandler).GetMethod(nameof(DefaultInterpolatedStringHandler.ToStringAndClear))!;
            ConstructorInfo resMgrCtor = typeof(ResourceManager).GetConstructor([typeof(string), typeof(Assembly)])!;
            MethodInfo getString = typeof(ResourceManager).GetMethod(nameof(ResourceManager.GetString), [typeof(string), typeof(System.Globalization.CultureInfo)])!;
            MethodInfo getTypeFromHandle = typeof(Type).GetMethod(nameof(Type.GetTypeFromHandle), [typeof(RuntimeTypeHandle)])!;
            MethodInfo getAssembly = typeof(Type).GetProperty(nameof(Type.Assembly))!.GetGetMethod()!;

            TypeBuilder resHolder = module.DefineType("ThrowMessageShapes.SatResources", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            FieldBuilder resManField = resHolder.DefineField("resourceMan", typeof(ResourceManager), FieldAttributes.Private | FieldAttributes.Static);
            MethodBuilder getResMan = resHolder.DefineMethod("get_ResourceManager", MethodAttributes.Public | MethodAttributes.Static, typeof(ResourceManager), Type.EmptyTypes);
            ILGenerator rg = getResMan.GetILGenerator();
            Label hasMan = rg.DefineLabel();
            rg.Emit(OpCodes.Ldsfld, resManField);
            rg.Emit(OpCodes.Brtrue_S, hasMan);
            rg.Emit(OpCodes.Ldstr, "ThrowMessageShapes.SatResources");
            rg.Emit(OpCodes.Ldtoken, resHolder);
            rg.Emit(OpCodes.Call, getTypeFromHandle);
            rg.Emit(OpCodes.Callvirt, getAssembly);
            rg.Emit(OpCodes.Newobj, resMgrCtor);
            rg.Emit(OpCodes.Stsfld, resManField);
            rg.MarkLabel(hasMan);
            rg.Emit(OpCodes.Ldsfld, resManField);
            rg.Emit(OpCodes.Ret);

            MethodBuilder getMsg = resHolder.DefineMethod("get_Msg", MethodAttributes.Public | MethodAttributes.Static, typeof(string), Type.EmptyTypes);
            ILGenerator mg = getMsg.GetILGenerator();
            mg.Emit(OpCodes.Call, getResMan);
            mg.Emit(OpCodes.Ldstr, "Msg");
            mg.Emit(OpCodes.Ldnull);
            mg.Emit(OpCodes.Callvirt, getString);
            mg.Emit(OpCodes.Ret);
            resHolder.CreateType();

            TypeBuilder holder = module.DefineType("ThrowMessageShapes.Cases", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);

            void EmitFormatCase(string name, string? format)
            {
                ILGenerator il = holder.DefineMethod(name, MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
                if (format is null) il.Emit(OpCodes.Ldnull);
                else il.Emit(OpCodes.Ldstr, format);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Box, typeof(int));
                il.Emit(OpCodes.Call, formatObj);
                il.Emit(OpCodes.Newobj, argEx);
                il.Emit(OpCodes.Throw);
            }

            EmitFormatCase("UnclosedBrace", "bad {0");
            EmitFormatCase("LoneClosingBrace", "bad }0");
            EmitFormatCase("OutOfRangeIndex", "bad {1}");
            EmitFormatCase("FormatSpecifier", "bad {0:Z}");
            EmitFormatCase("HugeAlignment", "bad {0,5000}");
            EmitFormatCase("NullFormatString", null);

            ILGenerator mArr = holder.DefineMethod("NullObjectArray", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            mArr.Emit(OpCodes.Ldstr, "bad {0}");
            mArr.Emit(OpCodes.Ldnull);
            mArr.Emit(OpCodes.Call, formatArr);
            mArr.Emit(OpCodes.Newobj, argEx);
            mArr.Emit(OpCodes.Throw);

            ILGenerator mLit = holder.DefineMethod("AppendLiteralNull", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            LocalBuilder hLoc = mLit.DeclareLocal(typeof(DefaultInterpolatedStringHandler));
            mLit.Emit(OpCodes.Ldloca_S, hLoc);
            mLit.Emit(OpCodes.Ldc_I4_4);
            mLit.Emit(OpCodes.Ldc_I4_0);
            mLit.Emit(OpCodes.Call, handlerCtor);
            mLit.Emit(OpCodes.Ldloca_S, hLoc);
            mLit.Emit(OpCodes.Ldnull);
            mLit.Emit(OpCodes.Call, appendLiteral);
            mLit.Emit(OpCodes.Ldloca_S, hLoc);
            mLit.Emit(OpCodes.Call, toStringAndClear);
            mLit.Emit(OpCodes.Newobj, argEx);
            mLit.Emit(OpCodes.Throw);

            ILGenerator mSat = holder.DefineMethod("SatelliteFallbackResource", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
            mSat.Emit(OpCodes.Call, getMsg);
            mSat.Emit(OpCodes.Newobj, argEx);
            mSat.Emit(OpCodes.Throw);

            holder.CreateType();
            if (method is "NonStringResourceEntry" or "InvertedResourceManager")
            {
                string nonStrPath = Path.Combine(folder, "NonStringResource.dll");
                var nonStrAsm = new PersistedAssemblyBuilder(new AssemblyName("NonStringResource"), typeof(object).Assembly);
                ModuleBuilder nonStrMod = nonStrAsm.DefineDynamicModule("NonStringResource.dll");
                TypeBuilder nsRes = nonStrMod.DefineType("NonStringResource.Res", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
                FieldBuilder nsField = nsRes.DefineField("resourceMan", typeof(ResourceManager), FieldAttributes.Private | FieldAttributes.Static);
                FieldBuilder invField = nsRes.DefineField("invertedMan", typeof(ResourceManager), FieldAttributes.Private | FieldAttributes.Static);
                MethodBuilder nsGetMan = nsRes.DefineMethod("get_ResourceManager", MethodAttributes.Public | MethodAttributes.Static, typeof(ResourceManager), Type.EmptyTypes);
                ILGenerator nrg = nsGetMan.GetILGenerator();
                Label nsHas = nrg.DefineLabel();
                nrg.Emit(OpCodes.Ldsfld, nsField);
                nrg.Emit(OpCodes.Brtrue_S, nsHas);
                nrg.Emit(OpCodes.Ldstr, "NonStringResource.Res");
                nrg.Emit(OpCodes.Ldtoken, nsRes);
                nrg.Emit(OpCodes.Call, getTypeFromHandle);
                nrg.Emit(OpCodes.Callvirt, getAssembly);
                nrg.Emit(OpCodes.Newobj, resMgrCtor);
                nrg.Emit(OpCodes.Stsfld, nsField);
                nrg.MarkLabel(nsHas);
                nrg.Emit(OpCodes.Ldsfld, nsField);
                nrg.Emit(OpCodes.Ret);

                // Inverted null check: skips initialization when invertedMan is null, so GetString would throw NullReferenceException.
                MethodBuilder invGetMan = nsRes.DefineMethod("get_InvertedManager", MethodAttributes.Public | MethodAttributes.Static, typeof(ResourceManager), Type.EmptyTypes);
                ILGenerator irg = invGetMan.GetILGenerator();
                Label invSkip = irg.DefineLabel();
                irg.Emit(OpCodes.Ldsfld, invField);
                irg.Emit(OpCodes.Brfalse_S, invSkip);
                irg.Emit(OpCodes.Ldstr, "NonStringResource.Res");
                irg.Emit(OpCodes.Ldtoken, nsRes);
                irg.Emit(OpCodes.Call, getTypeFromHandle);
                irg.Emit(OpCodes.Callvirt, getAssembly);
                irg.Emit(OpCodes.Newobj, resMgrCtor);
                irg.Emit(OpCodes.Stsfld, invField);
                irg.MarkLabel(invSkip);
                irg.Emit(OpCodes.Ldsfld, invField);
                irg.Emit(OpCodes.Ret);

                MethodBuilder nsGetGood = nsRes.DefineMethod("get_Good", MethodAttributes.Public | MethodAttributes.Static, typeof(string), Type.EmptyTypes);
                ILGenerator ngg = nsGetGood.GetILGenerator();
                ngg.Emit(OpCodes.Call, nsGetMan);
                ngg.Emit(OpCodes.Ldstr, "Good");
                ngg.Emit(OpCodes.Ldnull);
                ngg.Emit(OpCodes.Callvirt, getString);
                ngg.Emit(OpCodes.Ret);

                MethodBuilder nsGetKey = nsRes.DefineMethod("get_Bad", MethodAttributes.Public | MethodAttributes.Static, typeof(string), Type.EmptyTypes);
                ILGenerator nkg = nsGetKey.GetILGenerator();
                nkg.Emit(OpCodes.Call, nsGetMan);
                nkg.Emit(OpCodes.Ldstr, "NotAString");
                nkg.Emit(OpCodes.Ldnull);
                nkg.Emit(OpCodes.Callvirt, getString);
                nkg.Emit(OpCodes.Ret);

                MethodBuilder invGetGood = nsRes.DefineMethod("get_InvertedGood", MethodAttributes.Public | MethodAttributes.Static, typeof(string), Type.EmptyTypes);
                ILGenerator igg = invGetGood.GetILGenerator();
                igg.Emit(OpCodes.Call, invGetMan);
                igg.Emit(OpCodes.Ldstr, "Good");
                igg.Emit(OpCodes.Ldnull);
                igg.Emit(OpCodes.Callvirt, getString);
                igg.Emit(OpCodes.Ret);
                nsRes.CreateType();

                TypeBuilder nsCases = nonStrMod.DefineType("NonStringResource.Cases", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
                ILGenerator ncgGood = nsCases.DefineMethod("GoodStringResourceEntry", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
                ncgGood.Emit(OpCodes.Call, nsGetGood);
                ncgGood.Emit(OpCodes.Newobj, argEx);
                ncgGood.Emit(OpCodes.Throw);

                ILGenerator ncg = nsCases.DefineMethod("NonStringResourceEntry", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
                ncg.Emit(OpCodes.Call, nsGetKey);
                ncg.Emit(OpCodes.Newobj, argEx);
                ncg.Emit(OpCodes.Throw);

                ILGenerator icg = nsCases.DefineMethod("InvertedResourceManager", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(int)]).GetILGenerator();
                icg.Emit(OpCodes.Call, invGetGood);
                icg.Emit(OpCodes.Newobj, argEx);
                icg.Emit(OpCodes.Throw);
                nsCases.CreateType();

                using var resStream = new MemoryStream();
                using (var writer = new ResourceWriter(resStream))
                {
                    writer.AddResource("Good", "ok");
                    writer.AddResource("NotAString", 42);
                    writer.Generate();
                }
                byte[] resBytes = resStream.ToArray();
                var managedResources = new System.Reflection.Metadata.BlobBuilder();
                managedResources.WriteInt32(resBytes.Length);
                managedResources.WriteBytes(resBytes);

                System.Reflection.Metadata.Ecma335.MetadataBuilder meta = nonStrAsm.GenerateMetadata(out System.Reflection.Metadata.BlobBuilder ilStream, out System.Reflection.Metadata.BlobBuilder fieldData);
                meta.AddManifestResource(
                    ManifestResourceAttributes.Public,
                    meta.GetOrAddString("NonStringResource.Res.resources"),
                    default,
                    0);
                var peBuilder = new System.Reflection.PortableExecutable.ManagedPEBuilder(
                    System.Reflection.PortableExecutable.PEHeaderBuilder.CreateLibraryHeader(),
                    new System.Reflection.Metadata.Ecma335.MetadataRootBuilder(meta),
                    ilStream,
                    mappedFieldData: fieldData,
                    managedResources: managedResources);
                var peBlob = new System.Reflection.Metadata.BlobBuilder();
                peBuilder.Serialize(peBlob);
                using (FileStream fs = File.Create(nonStrPath)) peBlob.WriteContentTo(fs);

                // The string key with a valid lazy cache is accepted; the Int32 key and inverted cache guard are refused.
                CodeModels goodModels = CompiledCodeTests.ModelsOf(nonStrPath, "NonStringResource.Cases.GoodStringResourceEntry");
                Assert.Single(goodModels.Methods);
                Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(nonStrPath, $"NonStringResource.Cases.{method}"));
                return;
            }
            assembly.Save(path);

            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, $"ThrowMessageShapes.Cases.{method}"));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    [Theory]
    [InlineData(nameof(ProposedThrowMessages.CheckedNonNegativeReturnsInput))]
    [InlineData(nameof(ProposedThrowMessages.CaughtNonNegativeMatchesSign))]
    public void A_right_claim_about_throw_messages_is_proved(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedThrowMessages).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitAccepted, text);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_wrong_claim_about_throw_messages_gets_an_example()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedThrowMessages).FullName}.{nameof(ProposedThrowMessages.WrongCaughtReturnsZero)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedThrowMessages.{nameof(ProposedThrowMessages.WrongCaughtReturnsZero)}(", text, StringComparison.Ordinal);
    }
}
