// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The model of a method has the value of a <c>readonly</c> field in it, or relies on it that the field of an object stays as it is. C# keeps everybody from writing to such a field, but <c>MemoryMarshal</c> makes of a span
/// over it a reference through which anybody can. For every field here that somebody writes to, .NET shows that a model with the first value would be wrong.
/// </summary>
public class ReadOnlyFieldsTests
{
    private const string Read = "Diesis.Samples.ReadOnlyFields.", Refused = "Diesis.Samples.RefusedReadOnlyFields.", Shared = "Diesis.Samples.SharedFields.", Others = "Diesis.Samples.OldTests.FieldsOfOthers.";

    [Theory]
    [InlineData("Number")]
    [InlineData("Rate")]
    [InlineData("Asked")]
    [InlineData("Marked")]
    [InlineData("InASpan")]
    [InlineData("Kept")]
    [InlineData("Empty")]
    [InlineData("Marks")]
    [InlineData("Asking")]
    [InlineData("MadeByOthers")]
    public void A_readonly_field_that_is_handed_on_to_somebody_who_reads_it_has_its_value(string name)
    {
        foreach (bool optimized in new[] { true, false }) Assert.NotEmpty(CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), Read + "Of" + name).Methods);
    }

    [Theory]
    [InlineData("Number")]
    [InlineData("Handed")]
    [InlineData("Made")]
    [InlineData("Back")]
    [InlineData("Unlocked")]
    [InlineData("Compared")]
    [InlineData("Pretended")]
    [InlineData("Kept")]
    [InlineData("Inside")]
    [InlineData("Held")]
    [InlineData("Chosen")]
    [InlineData("ChosenInTurn")]
    [InlineData("Another")]
    [InlineData("InASetter")]
    [InlineData("ByName")]
    [InlineData("ByADelegate")]
    [InlineData("InAStruct")]
    [InlineData("Half")]
    [InlineData("Sought")]
    public void A_readonly_field_that_is_written_through_a_span_can_change(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, Refused + "Of" + name));
            InDotnet(path, assembly =>
            {
                Type compiled = assembly.GetType(Refused.TrimEnd('.'))!;
                MethodInfo read = compiled.GetMethod("Of" + name)!;
                Assert.Equal(3, read.Invoke(null, null));
                compiled.GetMethod("Write" + name)!.Invoke(null, null);
                Assert.Equal(99, read.Invoke(null, null));
            });
        }
    }

    /// <summary>A generic class names its own fields as those of another assembly are named. A copy of the assembly from before would look like somebody else who writes to them.</summary>
    [Fact]
    public void A_file_that_is_opened_again_is_no_second_part_of_the_program()
    {
        string path = CompiledCodeSupport.Samples(true);
        using CodeLibrary library = CodeLibrary.Beside(path);
        for (int times = 0; times < 2; times++) new CodeModels().Add(Assert.Single(CodeModels.Find(library.Open(path), "Diesis.Samples.InterfaceCalls.OfForAny")));
    }

    private delegate object MakesLeaving(int value, out Span<int> rest);
    private delegate int Across<in T>(T it, Span<int> rest);

    /// <summary>A constructor may write to its fields in every way, but here a span over one of them is there when it has ended.</summary>
    [Theory]
    [InlineData("AcrossAWrite")]
    [InlineData("AcrossAWriteToASpan")]
    public void A_readonly_field_can_change_when_its_constructor_leaves_a_reference_to_it_behind(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, Refused + name));
            InDotnet(path, assembly =>
            {
                MethodInfo across = assembly.GetType(Refused.TrimEnd('.'))!.GetMethod(name)!;
                Assert.Equal(96, typeof(ReadOnlyFieldsTests).GetMethod(nameof(RunAcross), BindingFlags.NonPublic | BindingFlags.Static)!.MakeGenericMethod(across.GetParameters()[0].ParameterType).Invoke(null, [across]));
            });
        }
    }

    // A span cannot be handed over by reflection. The constructor is called through a method that is written here for it.
    private static int RunAcross<T>(MethodInfo across)
    {
        var make = new System.Reflection.Emit.DynamicMethod("Make", typeof(object), [typeof(int), typeof(Span<int>).MakeByRefType()], typeof(T), skipVisibility: true);
        System.Reflection.Emit.ILGenerator code = make.GetILGenerator();
        code.Emit(System.Reflection.Emit.OpCodes.Ldarg_0);
        code.Emit(System.Reflection.Emit.OpCodes.Ldarg_1);
        code.Emit(System.Reflection.Emit.OpCodes.Newobj, typeof(T).GetConstructors().Single());
        code.Emit(System.Reflection.Emit.OpCodes.Ret);
        var made = (T)make.CreateDelegate<MakesLeaving>()(3, out Span<int> rest);
        return across.CreateDelegate<Across<T>>()(made, rest);
    }

    /// <summary>
    /// While a constructor or an <c>init</c> setter runs, a <c>readonly</c> field can change like any other one for a method that is given the object and a reference to the field. A theorem about that method says that
    /// they are apart.
    /// </summary>
    [Theory]
    [InlineData("Beside", "it and number", "Counting")]
    [InlineData("BesideInASetter", "it and number", "Setting")]
    [InlineData("BesideInAnother", "it.Of and number", "Held")]
    [InlineData("BesideOfItself", "it and number", "Filling")]
    [InlineData("BesideInACollection", "it and number", "Finding")]
    [InlineData("BesideOfAKnownOne", "it and number", "KnownToAll")]
    [InlineData("BesideOfAHandle", "it and number", "ByAHandle")]
    [InlineData("BesideInABaseClass", "it and number", "BelowAKnownOne")]
    [InlineData("BesideByADistance", "it and number", null)]
    [InlineData("AloneWhileItReads", "", null)]
    [InlineData("Alone", "", null)]
    [InlineData("AloneInAStruct", "", null)]
    public void A_readonly_field_can_change_when_its_constructor_hands_it_on_with_the_object(string name, string apart, string? made)
    {
        const string Here = "Diesis.Samples.FieldsHandedOn";
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using (CodeLibrary library = CodeLibrary.Beside(path))
            {
                CilMethod method = Assert.Single(CodeModels.Find(library.Open(path), $"{Here}.{name}"));
                Assert.Equal(apart, string.Join("; ", CodeModels.ModelOf(method).DifferentPlaces().Select(static p => $"{p.First} and {p.Second}")));
            }
            if (made is null) continue;
            InDotnet(path, assembly =>
            {
                Type type = assembly.GetType($"{Here}+{made}")!;
                object it = Activator.CreateInstance(type, 1)!;
                if (made == "Setting") type.GetProperty("Value")!.SetValue(it, 1);
                Assert.Equal(5, type.GetProperty("Seen")!.GetValue(it));
            });
        }
    }

    private const int Mark = 0x5A5A5A5A;
    private static readonly string[] s_writers = ["Own", "Another", "Either", "Exchanged"];

    /// <summary>A constructor in CIL can write to a <c>readonly</c> field of another object of its class, which is finished. C# does not allow that.</summary>
    [Fact]
    public void A_readonly_field_can_be_written_by_the_constructor_of_another_object()
        => TwinTypesTests.InAFolder(static folder =>
        {
            TwinTypesTests.Save(folder, "Written", static module =>
            {
                foreach (string name in s_writers)
                {
                    TypeBuilder type = module.DefineType(name, TypeAttributes.Public);
                    FieldBuilder field = type.DefineField("N", typeof(int), FieldAttributes.Public | FieldAttributes.InitOnly);
                    ILGenerator code = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, [type]).GetILGenerator();
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                    Label own = code.DefineLabel(), write = code.DefineLabel();
                    if (name == "Either")
                    {
                        code.Emit(OpCodes.Ldarg_1);
                        code.Emit(OpCodes.Brfalse, own);
                        code.Emit(OpCodes.Ldarg_1);
                        code.Emit(OpCodes.Br, write);
                        code.MarkLabel(own);
                    }
                    code.Emit(name == "Another" ? OpCodes.Ldarg_1 : OpCodes.Ldarg_0);
                    if (name == "Exchanged")
                    {
                        code.Emit(OpCodes.Ldarg_1);
                        code.Emit(OpCodes.Brfalse, write);
                        code.Emit(OpCodes.Pop);
                        code.Emit(OpCodes.Ldarg_1);
                    }
                    code.MarkLabel(write);
                    code.Emit(OpCodes.Ldc_I4_7);
                    code.Emit(OpCodes.Stfld, field);
                    code.Emit(OpCodes.Ret);
                    type.CreateType();
                }
            });
            using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            foreach (string name in s_writers)
            {
                Assert.True(read.TryFindType(name, out TypeDefinitionHandle type));
                Assert.Equal(name != "Own", library.StaticFields.MayBeWritten(read, Assert.Single(read.Metadata.GetTypeDefinition(type).GetFields())));
            }
        });

    /// <summary>
    /// In CIL a constructor is a method that can be called at any time, also for an object that is finished, and a derived class can give its object away before the constructor of its base class has begun. <c>N</c> gets its
    /// value from one that has it filled by another method, and <c>Below</c> is derived from its class.
    /// </summary>
    [Theory]
    [InlineData("as C# does it", 5)]
    [InlineData("as F# does it", 5)]
    [InlineData("one of two", 5)]
    [InlineData("and handles an exception afterwards", 5)]
    [InlineData("again", 99)]
    [InlineData("again, by another library", 99)]
    [InlineData("again, by an accessor", 99)]
    [InlineData("twice", 5)]
    [InlineData("once or twice", 5)]
    [InlineData("with a delegate", 5)]
    [InlineData("with a jump", 5)]
    [InlineData("after the object is known", 5)]
    [InlineData("after a loop", 5)]
    [InlineData("after an exception", 5)]
    [InlineData("after an exception that has the object", 5)]
    [InlineData("for another object, with a jump back to the call", 99)]
    [InlineData("for another object, after an exception", 99)]
    [InlineData("once more behind a finally", 5)]
    [InlineData("once more behind a filter", 5)]
    [InlineData("or not at all", 5)]
    public void A_readonly_field_can_change_when_its_constructor_is_called_as_no_csharp_does(string way, int last)
        => TwinTypesTests.InAFolder(folder =>
        {
            ConstructorInfo? made = null;
            (int At, int Length) handler = default;
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Kept", TypeAttributes.Public);
                FieldBuilder field = type.DefineField("N", typeof(int), FieldAttributes.Public | FieldAttributes.InitOnly);
                MethodBuilder fill = type.DefineMethod("Fill", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(int).MakeByRefType(), typeof(int)]);
                ILGenerator code = fill.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldarg_1);
                code.Emit(OpCodes.Stind_I4);
                code.Emit(OpCodes.Ret);
                ConstructorBuilder constructor = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, [typeof(int)]);
                made = constructor;
                code = constructor.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldflda, field);
                code.Emit(OpCodes.Ldarg_1);
                code.Emit(OpCodes.Call, fill);
                code.Emit(OpCodes.Ret);
                type.CreateType();

                TypeBuilder below = module.DefineType("Below", TypeAttributes.Public, type);
                FieldBuilder known = below.DefineField("Known", typeof(object), FieldAttributes.Public | FieldAttributes.Static), own = below.DefineField("M", typeof(int), FieldAttributes.Public);
                code = below.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, [typeof(int)]).GetILGenerator();
                Label start = code.DefineLabel();
                code.MarkLabel(start);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_3);
                code.Emit(OpCodes.Stfld, own);
                if (way == "after the object is known")
                {
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Stsfld, known);
                }
                // The writer of the file has no such instruction for a constructor. So it is put there afterwards, behind this mark.
                if (way is "with a delegate" or "with a jump")
                {
                    code.Emit(OpCodes.Ldc_I4, Mark);
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Nop);
                    code.Emit(OpCodes.Call, constructor);
                    if (way == "with a delegate") code.Emit(OpCodes.Pop);
                }
                Label again = code.DefineLabel(), done = code.DefineLabel();
                if (way == "after an exception")
                {
                    // The two blocks change their places in the file afterwards: this one, which goes to the other one, is what handles the exception of that.
                    code.Emit(OpCodes.Br, again);
                    code.BeginExceptionBlock();
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Leave, again);
                    code.BeginCatchBlock(typeof(object));
                    code.MarkLabel(again);
                }
                if (way == "after an exception that has the object")
                {
                    code.BeginExceptionBlock();
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Throw);
                    code.BeginCatchBlock(typeof(object));
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Stsfld, known);
                    code.EndExceptionBlock();
                }
                if (way == "for another object, with a jump back to the call")
                {
                    Label call = code.DefineLabel();
                    code.Emit(OpCodes.Ldsfld, known);
                    code.Emit(OpCodes.Brfalse, again);
                    code.Emit(OpCodes.Ldsfld, known);
                    code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                    code.MarkLabel(call);
                    code.Emit(OpCodes.Call, constructor);
                    code.Emit(OpCodes.Ret);
                    code.MarkLabel(again);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Br, call);
                }
                if (way == "for another object, after an exception")
                {
                    Label call = code.DefineLabel(), other = code.DefineLabel();
                    code.Emit(OpCodes.Ldsfld, known);
                    code.Emit(OpCodes.Brfalse, again);
                    code.BeginExceptionBlock();
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Throw);
                    code.BeginCatchBlock(typeof(object));
                    code.EndExceptionBlock();
                    code.MarkLabel(again);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Br, call);
                    // This handles the exception, once the file says so. The writer of the file has no place for it here.
                    handler.At = code.ILOffset;
                    code.Emit(OpCodes.Pop);
                    code.Emit(OpCodes.Leave, other);
                    handler.Length = code.ILOffset - handler.At;
                    code.MarkLabel(other);
                    code.Emit(OpCodes.Ldsfld, known);
                    code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                    code.MarkLabel(call);
                    code.Emit(OpCodes.Call, constructor);
                    code.Emit(OpCodes.Ret);
                }
                if (way.StartsWith("once more", StringComparison.Ordinal))
                {
                    code.BeginExceptionBlock();
                    if (way == "once more behind a finally")
                    {
                        code.BeginFinallyBlock();
                    }
                    else
                    {
                        code.Emit(OpCodes.Ldnull);
                        code.Emit(OpCodes.Throw);
                        code.BeginExceptFilterBlock();
                        code.Emit(OpCodes.Pop);
                    }
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Call, constructor);
                    if (way == "once more behind a filter")
                    {
                        code.Emit(OpCodes.Ldc_I4_1);
                        code.BeginCatchBlock(null);
                        code.Emit(OpCodes.Pop);
                    }
                    code.EndExceptionBlock();
                }
                if (way == "or not at all")
                {
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Brfalse, done);
                }
                if (way is "one of two" or "once or twice")
                {
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Brfalse, again);
                }
                for (int times = way is "twice" or "one of two" or "once or twice" ? 2 : 1; times > 0; times--)
                {
                    if (times == 1 && way == "one of two") code.Emit(OpCodes.Ret);
                    if (times == 1 && way is ("one of two" or "once or twice")) code.MarkLabel(again);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(way == "as F# does it" ? OpCodes.Callvirt : OpCodes.Call, constructor);
                }
                if (way == "after an exception")
                {
                    code.Emit(OpCodes.Ldsfld, known);
                    code.Emit(OpCodes.Brtrue, done);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Stsfld, known);
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Throw);
                    code.MarkLabel(done);
                    code.EndExceptionBlock();
                }
                if (way == "and handles an exception afterwards")
                {
                    code.BeginExceptionBlock();
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Throw);
                    code.BeginCatchBlock(typeof(object));
                    code.Emit(OpCodes.Stsfld, known);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Stsfld, known);
                    code.EndExceptionBlock();
                }
                if (way == "after a loop")
                {
                    code.Emit(OpCodes.Ldarg_1);
                    code.Emit(OpCodes.Brfalse, start);
                }
                if (way == "or not at all") code.MarkLabel(done);
                code.Emit(OpCodes.Ret);
                below.CreateType();
                if (way is "again" or "again, by an accessor") Again(module);
            });
            if (way == "with a delegate") Exchange([0xFE, 0x06]);
            if (way == "with a jump") Exchange([0x00, 0x27]);
            if (way == "again, by an accessor") TakeCode(Path.Combine(folder, "Written.dll"), "Renew");
            if (way == "after an exception") Handle(Path.Combine(folder, "Written.dll"), static r => (r.HandlerOffset, r.HandlerLength, r.TryOffset, r.TryLength));
            if (handler.Length > 0) Handle(Path.Combine(folder, "Written.dll"), r => (r.TryOffset, r.TryLength, handler.At, handler.Length));
            TwinTypesTests.Save(folder, "Other", Again);
            bool isOther = way == "again, by another library";
            using (CodeLibrary library = TwinTypesTests.Open(folder, "Written"))
            {
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                if (isOther) library.Open(Path.Combine(folder, "Other.dll"));
                Assert.True(read.TryFindType("Kept", out TypeDefinitionHandle type));
                Assert.Equal(way is not ("as C# does it" or "as F# does it" or "one of two" or "and handles an exception afterwards"), library.StaticFields.MayBeWritten(read, Assert.Single(read.Metadata.GetTypeDefinition(type).GetFields())));
            }
            InDotnet(Path.Combine(folder, "Written.dll"), assembly =>
            {
                object it = Activator.CreateInstance(assembly.GetType("Below")!, 5)!;
                Assembly caller = isOther ? CompiledCodeSupport.LoadCopy(AssemblyLoadContext.GetLoadContext(assembly)!, Path.Combine(folder, "Other.dll")) : assembly;
                caller.GetType("User")?.GetMethod("Again")!.Invoke(null, [it]);
                if (way.StartsWith("for another object", StringComparison.Ordinal))
                {
                    assembly.GetType("Below")!.GetField("Known")!.SetValue(null, it);
                    Activator.CreateInstance(assembly.GetType("Below")!, 5);
                }
                Assert.Equal(last, assembly.GetType("Kept")!.GetField("N")!.GetValue(it));
                if (way.Contains("exception", StringComparison.Ordinal)) Assert.Same(it, assembly.GetType("Below")!.GetField("Known")!.GetValue(null));
            });

            // `nop; call` for `ldftn` or `nop; jmp`.
            void Exchange(ReadOnlySpan<byte> with)
            {
                string path = Path.Combine(folder, "Written.dll");
                byte[] file = File.ReadAllBytes(path);
                byte[] mark = [0x20, .. BitConverter.GetBytes(Mark), 0x26, 0x00, 0x28];
                int at = file.AsSpan().IndexOf(mark);
                Assert.True(at > 0 && file.AsSpan(at + 1).IndexOf(mark) < 0);
                with.CopyTo(file.AsSpan(at + mark.Length - 2));
                File.WriteAllBytes(path, file);
            }

            void Again(ModuleBuilder module)
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                ILGenerator code = user.DefineMethod("Again", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [made!.DeclaringType!]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                if (way == "again, by an accessor") code.Emit(OpCodes.Call, Accessor(user, UnsafeAccessorKind.Method, ".ctor", [made.DeclaringType!, typeof(int)]));
                else code.Emit(OpCodes.Call, made);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            }
        });

    /// <summary>The constructor of the base class ends with a jump. That hands on every argument to a method that keeps the object, without a word about it.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_constructor_that_jumps_gives_its_object_away(bool jumps)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Known", TypeAttributes.Public);
                FieldBuilder last = type.DefineField("Last", typeof(object), FieldAttributes.Public | FieldAttributes.Static);
                MethodBuilder keep = type.DefineMethod("Keep", MethodAttributes.Public, typeof(void), []);
                ILGenerator code = keep.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Stsfld, last);
                code.Emit(OpCodes.Ret);
                ConstructorBuilder constructor = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
                code = constructor.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                if (jumps) code.Emit(OpCodes.Jmp, keep);
                code.Emit(OpCodes.Ret);
                type.CreateType();

                TypeBuilder below = module.DefineType("Below", TypeAttributes.Public, type);
                FieldBuilder field = below.DefineField("N", typeof(int), FieldAttributes.Public | FieldAttributes.InitOnly);
                MethodBuilder fill = below.DefineMethod("Fill", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(int).MakeByRefType()]);
                code = fill.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(OpCodes.Stind_I4);
                code.Emit(OpCodes.Ret);
                code = below.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, constructor);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldflda, field);
                code.Emit(OpCodes.Call, fill);
                code.Emit(OpCodes.Ret);
                below.CreateType();
            });
            using (CodeLibrary library = TwinTypesTests.Open(folder, "Written"))
            {
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                Assert.True(read.TryFindType("Below", out TypeDefinitionHandle type));
                Assert.Equal(jumps, library.StaticFields.MayBeWritten(read, Assert.Single(read.Metadata.GetTypeDefinition(type).GetFields())));
            }
            InDotnet(Path.Combine(folder, "Written.dll"), assembly =>
            {
                object it = Activator.CreateInstance(assembly.GetType("Below")!)!;
                Assert.Equal(jumps ? it : null, assembly.GetType("Known")!.GetField("Last")!.GetValue(null));
            });
        });

    /// <summary>In CIL a method can call the static constructor of a class once more, and its <c>readonly</c> fields get other values then. In C# <c>[UnsafeAccessor]</c> can do it.</summary>
    [Theory]
    [InlineData("not at all", 1)]
    [InlineData("with a call", 2)]
    [InlineData("at the address that its token gives", 2)]
    [InlineData("under the name of a method of an interface", 2)]
    [InlineData("by an accessor", 2)]
    public void A_readonly_static_field_can_change_when_its_constructor_is_called(string way, int last)
        => TwinTypesTests.InAFolder(folder =>
        {
            string path = Path.Combine(folder, "Written.dll");
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder promise = module.DefineType("Promise", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
                MethodBuilder renew = promise.DefineMethod("Renew", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot, typeof(void), []);
                promise.CreateType();

                TypeBuilder type = module.DefineType("Called", TypeAttributes.Public);
                FieldBuilder count = type.DefineField("Count", typeof(int), FieldAttributes.Public | FieldAttributes.Static), field = type.DefineField("N", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
                MethodBuilder constructor = type.DefineMethod(".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, typeof(void), []);
                ILGenerator code = constructor.GetILGenerator();
                code.Emit(OpCodes.Ldsfld, count);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Add);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, count);
                code.Emit(OpCodes.Stsfld, field);
                code.Emit(OpCodes.Ret);
                if (way == "under the name of a method of an interface")
                {
                    type.AddInterfaceImplementation(promise);
                    type.DefineMethodOverride(constructor, renew);
                }
                code = type.DefineMethod("Again", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []).GetILGenerator();
                switch (way)
                {
                    case "with a call":
                        code.Emit(OpCodes.Call, constructor);
                        break;
                    case "at the address that its token gives":
                        LocalBuilder token = code.DeclareLocal(typeof(RuntimeMethodHandle));
                        code.Emit(OpCodes.Ldtoken, constructor);
                        code.Emit(OpCodes.Stloc, token);
                        code.Emit(OpCodes.Ldloca, token);
                        code.Emit(OpCodes.Call, typeof(RuntimeMethodHandle).GetMethod(nameof(RuntimeMethodHandle.GetFunctionPointer))!);
                        code.EmitCalli(OpCodes.Calli, CallingConventions.Standard, typeof(void), [], null);
                        break;
                    case "under the name of a method of an interface":
                        code.Emit(OpCodes.Constrained, type);
                        code.Emit(OpCodes.Call, renew);
                        break;
                    case "by an accessor":
                        code.Emit(OpCodes.Ldnull);
                        code.Emit(OpCodes.Call, Accessor(type, UnsafeAccessorKind.StaticMethod, ".cctor", [type]));
                        break;
                }
                code.Emit(OpCodes.Ret);
                type.CreateType();
            });
            if (way == "by an accessor") TakeCode(path, "Renew");
            using (CodeLibrary library = TwinTypesTests.Open(folder, "Written"))
            {
                CodeAssembly read = library.Open(path);
                Assert.True(read.TryFindType("Called", out TypeDefinitionHandle type));
                Assert.Equal(last > 1, library.StaticFields.MayBeWritten(read, read.Metadata.GetTypeDefinition(type).GetFields().Last()));
            }
            InDotnet(path, assembly =>
            {
                Type type = assembly.GetType("Called")!;
                Assert.Equal(1, type.GetField("N")!.GetValue(null));
                type.GetMethod("Again")!.Invoke(null, null);
                Assert.Equal(last, type.GetField("N")!.GetValue(null));
            });
        });

    /// <summary>
    /// A method calls the constructor of a class for an object that is finished, and the class is in a library that is not there. It can be derived from any other class, so no <c>readonly</c> field of the program is fixed,
    /// also not one of a class that has nothing to do with it. A struct is made in that way every day, also one of which the type parameters are those of the method. Without its library, a variable of the method says that it is
    /// one, or for a generic struct its name does. A reference to it does not: .NET never asks what is behind that.
    /// </summary>
    [Theory]
    [InlineData("a class", true, false)]
    [InlineData("a class", false, true)]
    [InlineData("a generic class", true, true)]
    [InlineData("a generic class", false, true)]
    [InlineData("a class that is named as a generic one is", false, true)]
    [InlineData("a struct", true, false)]
    [InlineData("a struct", false, true)]
    [InlineData("a struct in a variable", true, false)]
    [InlineData("a struct in a variable", false, false)]
    [InlineData("a struct in a parameter", false, false)]
    [InlineData("a generic struct", true, false)]
    [InlineData("a generic struct", false, false)]
    public void A_constructor_of_a_type_that_is_not_there_can_be_that_of_any_class(string kind, bool isThere, bool changes)
        => TwinTypesTests.InAFolder(folder =>
        {
            Type? made = null;
            bool isGeneric = kind.Contains("generic", StringComparison.Ordinal);
            TwinTypesTests.Save(folder, "Library", module =>
            {
                TypeBuilder type = module.DefineType("Made", TypeAttributes.Public, kind.Contains("struct", StringComparison.Ordinal) ? typeof(ValueType) : typeof(object));
                if (isGeneric) type.DefineGenericParameters("T");
                ILGenerator code = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []).GetILGenerator();
                code.Emit(OpCodes.Ret);
                made = type.CreateType();
            });
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder kept = module.DefineType("Kept", TypeAttributes.Public);
                kept.DefineField("N", typeof(int), FieldAttributes.Public | FieldAttributes.InitOnly);
                kept.CreateType();
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                MethodBuilder method = user.DefineMethod("Again", MethodAttributes.Public | MethodAttributes.Static);
                Type type = made!;
                ConstructorInfo constructor = type.GetConstructor([])!;
                if (isGeneric)
                {
                    type = type.MakeGenericType(method.DefineGenericParameters("U"));
                    constructor = TypeBuilder.GetConstructor(type, constructor);
                }
                method.SetReturnType(typeof(void));
                method.SetParameters(type.IsValueType && kind != "a struct in a parameter" ? type.MakeByRefType() : type);
                ILGenerator code = method.GetILGenerator();
                // C# makes an object of a class with `newobj`, or in the constructor of a derived class.
                if (kind == "a struct in a variable") code.Emit(OpCodes.Ldloca, code.DeclareLocal(type));
                else if (kind == "a struct in a parameter") code.Emit(OpCodes.Ldarga, 0);
                else code.Emit(OpCodes.Ldarg_0);
                if (kind == "a class" && !changes) code.Emit(OpCodes.Pop);
                if (kind == "a class" && !changes) code.Emit(OpCodes.Newobj, constructor);
                if (kind == "a class" && !changes) code.Emit(OpCodes.Pop);
                else code.Emit(OpCodes.Call, constructor);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            if (!isThere) File.Delete(Path.Combine(folder, "Library.dll"));
            if (kind == "a class that is named as a generic one is") NameWithoutArguments(Path.Combine(folder, "Written.dll"));
            using CodeLibrary library = TwinTypesTests.Open(folder, "Written");
            CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
            Assert.Equal((changes, false), read.MakesAgain);
            Assert.True(read.TryFindType("Kept", out TypeDefinitionHandle other));
            Assert.Equal(changes, library.StaticFields.MayBeWritten(read, Assert.Single(read.Metadata.GetTypeDefinition(other).GetFields())));
        });

    /// <summary>
    /// A library had a struct when the program was made, and now has a class with this name. The program still says that it is a struct. .NET does not run a method with such a variable or parameter, or one that names a generic
    /// type in this way. So what the program says is right whenever the method runs.
    /// </summary>
    [Theory]
    [InlineData("a variable")]
    [InlineData("a parameter")]
    [InlineData("a generic type")]
    public void DotNet_runs_no_method_that_takes_a_class_for_a_struct(string kind)
        => TwinTypesTests.InAFolder(folder =>
        {
            Type? made = null;
            Type below = typeof(ValueType);
            void WriteLibrary(ModuleBuilder module)
            {
                TypeBuilder type = module.DefineType("Made", TypeAttributes.Public, below);
                if (kind == "a generic type") type.DefineGenericParameters("T");
                type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []).GetILGenerator().Emit(OpCodes.Ret);
                made = type.CreateType();
            }
            TwinTypesTests.Save(folder, "Library", WriteLibrary);
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                Type type = made!;
                ConstructorInfo constructor = type.GetConstructor([])!;
                if (kind == "a generic type")
                {
                    type = type.MakeGenericType(typeof(int));
                    constructor = TypeBuilder.GetConstructor(type, constructor);
                }
                MethodBuilder make = user.DefineMethod("Make", MethodAttributes.Public | MethodAttributes.Static, typeof(void), kind == "a parameter" ? [type] : [typeof(object)]);
                ILGenerator code = make.GetILGenerator();
                if (kind == "a variable") code.Emit(OpCodes.Ldloca, code.DeclareLocal(type));
                else if (kind == "a parameter") code.Emit(OpCodes.Ldarga, 0);
                else code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, constructor);
                code.Emit(OpCodes.Ret);
                // Reflection looks at the parameters itself. Here .NET does.
                code = user.DefineMethod("Run", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []).GetILGenerator();
                if (kind == "a parameter") code.Emit(OpCodes.Ldloc, code.DeclareLocal(type));
                else code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Call, make);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            if (kind != "a generic type") TwinTypesTests.InDotnet(folder, "Written", static assembly => assembly.GetType("User")!.GetMethod("Run")!.Invoke(null, null));
            File.Delete(Path.Combine(folder, "Library.dll"));
            below = typeof(object);
            TwinTypesTests.Save(folder, "Library", WriteLibrary);
            TwinTypesTests.InDotnet(folder, "Written", static assembly => Assert.IsType<TypeLoadException>(Assert.Throws<TargetInvocationException>(() => assembly.GetType("User")!.GetMethod("Run")!.Invoke(null, null)).InnerException));
        });

    /// <summary>
    /// <c>[UnsafeAccessor]</c> gives a reference to a field of any class, through which anybody can write. No instruction names the field, and C# does not ask whether it is <c>readonly</c> or <c>private</c>.
    /// </summary>
    [Theory]
    [InlineData("N", false, 99)]
    [InlineData("N", true, 99)]
    [InlineData("M", false, 5)]
    public void A_readonly_field_can_change_when_an_accessor_reaches_it(string reached, bool isStatic, int last)
        => TwinTypesTests.InAFolder(folder =>
        {
            FieldAttributes access = FieldAttributes.Private | (isStatic ? FieldAttributes.Static : 0);
            Type? made = null;
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Kept", TypeAttributes.Public);
                FieldBuilder field = type.DefineField("N", typeof(int), access | FieldAttributes.InitOnly);
                type.DefineField("M", typeof(int), access);
                ILGenerator code = (isStatic ? type.DefineTypeInitializer() : type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, [])).GetILGenerator();
                if (!isStatic) code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(isStatic ? OpCodes.Stsfld : OpCodes.Stfld, field);
                code.Emit(OpCodes.Ret);
                if (isStatic) type.DefineDefaultConstructor(MethodAttributes.Public);
                made = type.CreateType();
            });
            // Another library does it, which could not name the field.
            TwinTypesTests.Save(folder, "Other", module =>
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                MethodBuilder place = Accessor(user, isStatic ? UnsafeAccessorKind.StaticField : UnsafeAccessorKind.Field, reached, [made!], typeof(int).MakeByRefType());
                ILGenerator code = user.DefineMethod("Write", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [made!]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, place);
                code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                code.Emit(OpCodes.Stind_I4);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            string path = Path.Combine(folder, "Other.dll");
            TakeCode(path, "Renew");
            for (int round = 0; round < 2; round++)
            {
                bool isThere = round == 1;
                using CodeLibrary library = TwinTypesTests.Open(folder, isThere ? "Other" : "Written");
                if (isThere) library.Open(path);
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                Assert.True(read.TryFindType("Kept", out TypeDefinitionHandle type));
                FieldDefinitionHandle[] fields = [.. read.Metadata.GetTypeDefinition(type).GetFields()];
                Assert.Equal(isThere && last != 5, library.StaticFields.MayBeWritten(read, fields[0]));
                Assert.Equal(isThere && last != 5, CodeTypes.MayBeReferredTo(read, fields[0]));
                Assert.Equal(isThere && last == 5, CodeTypes.MayBeReferredTo(read, fields[1]));
            }
            InDotnet(path, assembly =>
            {
                Type type = CompiledCodeSupport.LoadCopy(AssemblyLoadContext.GetLoadContext(assembly)!, Path.Combine(folder, "Written.dll")).GetType("Kept")!;
                object it = Activator.CreateInstance(type)!;
                assembly.GetType("User")!.GetMethod("Write")!.Invoke(null, [it]);
                Assert.Equal(last, type.GetField("N", BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static)!.GetValue(it));
            });
        });

    /// <summary>
    /// An attribute on a library lets another one name its <c>internal</c> fields, and one on that other library lets it name the private ones too. .NET finds both by the name and the namespace, in whatever library the class
    /// stands, and it can have a type parameter.
    /// </summary>
    [Theory]
    [InlineData("InternalsVisibleToAttribute", false, 99)]
    [InlineData("InternalsVisibleToAttribute", true, 99)]
    [InlineData("InternalsVisibleAttribute", false, 5)]
    [InlineData("IgnoresAccessChecksToAttribute", false, 99)]
    [InlineData("IgnoresAccessChecksToAttribute", true, 99)]
    [InlineData("IgnoresAccessChecksAttribute", false, 5)]
    public void A_readonly_field_can_change_when_an_attribute_opens_it_to_another_library(string attribute, bool isGeneric, int last)
        => TwinTypesTests.InAFolder(folder =>
        {
            bool isForAFriend = attribute.StartsWith("Internals", StringComparison.Ordinal);
            ConstructorInfo? marks = null;
            TwinTypesTests.Save(folder, "Marks", module =>
            {
                TypeBuilder type = module.DefineType("System.Runtime.CompilerServices." + attribute, TypeAttributes.Public, typeof(Attribute));
                if (isGeneric) type.DefineGenericParameters("T");
                ConstructorBuilder constructor = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, [typeof(string)]);
                ILGenerator code = constructor.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, typeof(Attribute).GetConstructor(BindingFlags.NonPublic | BindingFlags.Instance, [])!);
                code.Emit(OpCodes.Ret);
                type.CreateType();
                marks = isGeneric ? TypeBuilder.GetConstructor(type.MakeGenericType(typeof(int)), constructor) : constructor;
            });
            Type? made = null;
            FieldBuilder? field = null;
            SaveMarked("Written", isForAFriend ? "Other" : null, module =>
            {
                module.DefineType("Alone", TypeAttributes.NotPublic).CreateType();
                TypeBuilder type = module.DefineType("Kept", TypeAttributes.Public);
                field = type.DefineField("N", typeof(int), FieldAttributes.InitOnly | (isForAFriend ? FieldAttributes.Assembly : FieldAttributes.Private));
                FieldBuilder array = type.DefineField("All", typeof(int[]), FieldAttributes.Private), table = type.DefineField("Table", typeof(int[]), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
                ILGenerator code = type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(OpCodes.Stfld, field);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_2);
                code.Emit(OpCodes.Newarr, typeof(int));
                code.Emit(OpCodes.Stfld, array);
                code.Emit(OpCodes.Ret);
                code = type.DefineTypeInitializer().GetILGenerator();
                code.Emit(OpCodes.Ldc_I4_2);
                code.Emit(OpCodes.Newarr, typeof(int));
                code.Emit(OpCodes.Stsfld, table);
                code.Emit(OpCodes.Ret);
                made = type.CreateType();
            });
            SaveMarked("Other", isForAFriend ? null : "Written", module =>
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                ILGenerator code = user.DefineMethod("Write", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [made!]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                code.Emit(OpCodes.Stfld, field!);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            using (CodeLibrary library = TwinTypesTests.Open(folder, "Other"))
            {
                library.Open(Path.Combine(folder, "Other.dll"));
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                Assert.True(read.TryFindType("Kept", out TypeDefinitionHandle type));
                Assert.True(read.TryFindType("Alone", out TypeDefinitionHandle alone));
                FieldDefinitionHandle[] fields = [.. read.Metadata.GetTypeDefinition(type).GetFields()];
                Assert.Equal((last != 5, last != 5), (library.StaticFields.MayBeWritten(read, fields[0]), CodeTypes.MayBeReferredTo(read, fields[0])));
                Assert.Equal(last == 5, read.IsLast(alone));
                bool isPrivate = isForAFriend || last == 5;
                Assert.Equal((isPrivate, isPrivate), (read.OwnFields.IsOwn(fields[1]), library.StaticFields.IsOnlyRead(read, fields[2], isMadeByRun: true)));
            }
            InDotnet(Path.Combine(folder, "Other.dll"), assembly =>
            {
                Type type = CompiledCodeSupport.LoadCopy(AssemblyLoadContext.GetLoadContext(assembly)!, Path.Combine(folder, "Written.dll")).GetType("Kept")!;
                CompiledCodeSupport.LoadCopy(AssemblyLoadContext.GetLoadContext(assembly)!, Path.Combine(folder, "Marks.dll"));
                object it = Activator.CreateInstance(type)!;
                Exception? thrown = Record.Exception(() => assembly.GetType("User")!.GetMethod("Write")!.Invoke(null, [it]));
                Assert.Equal(last == 5 ? typeof(FieldAccessException) : null, thrown?.InnerException?.GetType());
                Assert.Equal(last, type.GetField("N", BindingFlags.NonPublic | BindingFlags.Instance)!.GetValue(it));
            });

            void SaveMarked(string name, string? names, Action<ModuleBuilder> write)
            {
                var assembly = new PersistedAssemblyBuilder(new AssemblyName(name), typeof(object).Assembly);
                if (names is not null) assembly.SetCustomAttribute(marks!, [1, 0, (byte)names.Length, .. System.Text.Encoding.ASCII.GetBytes(names), 0, 0]);
                write(assembly.DefineDynamicModule(name));
                assembly.Save(Path.Combine(folder, name + ".dll"));
            }
        });

    /// <summary>An array that only its object has, and one that only a class has. An accessor in another library gives a reference to the field, and through that one everybody can write to the array.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_array_can_change_when_an_accessor_of_another_library_reaches_its_field(bool isStatic)
        => TwinTypesTests.InAFolder(folder =>
        {
            FieldAttributes access = FieldAttributes.Private | (isStatic ? FieldAttributes.Static | FieldAttributes.InitOnly : 0);
            Type? made = null;
            TwinTypesTests.Save(folder, "Written", module =>
            {
                TypeBuilder type = module.DefineType("Kept", TypeAttributes.Public);
                FieldBuilder field = type.DefineField("All", typeof(int[]), access);
                ILGenerator code = (isStatic ? type.DefineTypeInitializer() : type.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, [])).GetILGenerator();
                if (!isStatic) code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_1);
                code.Emit(OpCodes.Newarr, typeof(int));
                code.Emit(isStatic ? OpCodes.Stsfld : OpCodes.Stfld, field);
                code.Emit(OpCodes.Ret);
                if (isStatic) type.DefineDefaultConstructor(MethodAttributes.Public);
                made = type.CreateType();
            });
            TwinTypesTests.Save(folder, "Other", module =>
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                MethodBuilder place = Accessor(user, isStatic ? UnsafeAccessorKind.StaticField : UnsafeAccessorKind.Field, "All", [made!], typeof(int[]).MakeByRefType());
                ILGenerator code = user.DefineMethod("Write", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [made!]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, place);
                code.Emit(OpCodes.Ldind_Ref);
                code.Emit(OpCodes.Ldc_I4_0);
                code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                code.Emit(OpCodes.Stelem_I4);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            string path = Path.Combine(folder, "Other.dll");
            TakeCode(path, "Renew");
            for (int round = 0; round < 2; round++)
            {
                bool isThere = round == 1;
                using CodeLibrary library = TwinTypesTests.Open(folder, isThere ? "Other" : "Written");
                if (isThere) library.Open(path);
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                FieldDefinitionHandle field = read.Metadata.FieldDefinitions.Single();
                Assert.Equal(!isThere, isStatic ? library.StaticFields.IsOnlyRead(read, field, isMadeByRun: true) : read.OwnFields.IsOwn(field));
            }
            InDotnet(path, assembly =>
            {
                Type type = CompiledCodeSupport.LoadCopy(AssemblyLoadContext.GetLoadContext(assembly)!, Path.Combine(folder, "Written.dll")).GetType("Kept")!;
                object it = Activator.CreateInstance(type)!;
                assembly.GetType("User")!.GetMethod("Write")!.Invoke(null, [it]);
                Assert.Equal(99, ((int[])type.GetField("All", BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static)!.GetValue(it)!)[0]);
            });
        });

    /// <summary>
    /// Anybody can sign with the key of <c>System.Text.Json</c>: its secret half is public, and libraries such as NumSharp do. Such a library is no part of .NET, and what it does to its own fields counts, whether it is the one
    /// that was opened or one that this refers to.
    /// </summary>
    [Theory]
    [InlineData(true, null)]
    [InlineData(true, "1.2.3")]
    [InlineData(true, "1.2.3+65ef305600d2a21d759ce726e4111e98c2c2ad37")]
    [InlineData(false, "as .NET")]
    public void A_library_with_the_key_of_DotNet_is_a_part_of_the_program(bool hasKey, string? version)
        => TwinTypesTests.InAFolder(folder =>
        {
            var name = new AssemblyName("Written");
            if (hasKey) name.SetPublicKey(typeof(System.Text.Json.JsonSerializer).Assembly.GetName().GetPublicKey());
            Type? made = null;
            MethodBuilder? write = null;
            TwinTypesTests.Save(folder, name, module =>
            {
                TypeBuilder type = module.DefineType("Kept", TypeAttributes.Public);
                FieldBuilder field = type.DefineField("N", typeof(int), FieldAttributes.Private | FieldAttributes.InitOnly);
                write = type.DefineMethod("Write", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [type]);
                ILGenerator code = write.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldflda, field);
                code.Emit(OpCodes.Ldc_I4_S, (sbyte)99);
                code.Emit(OpCodes.Stind_I4);
                code.Emit(OpCodes.Ret);
                type.DefineDefaultConstructor(MethodAttributes.Public);
                made = type.CreateType();
            }, version == "as .NET" ? typeof(object).Assembly.GetCustomAttribute<AssemblyInformationalVersionAttribute>()!.InformationalVersion : version);
            TwinTypesTests.Save(folder, "Other", module =>
            {
                TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
                ILGenerator code = user.DefineMethod("Write", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [made!]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, write!);
                code.Emit(OpCodes.Ret);
                user.CreateType();
            });
            using (CodeLibrary library = TwinTypesTests.Open(folder, "Written"))
            {
                CodeAssembly read = library.Open(Path.Combine(folder, "Written.dll"));
                Assert.False(read.IsPartOfDotnet);
                Assert.True(library.StaticFields.MayBeWritten(read, read.Metadata.FieldDefinitions.Single()));
            }
            using (CodeLibrary library = TwinTypesTests.Open(folder, "Other"))
            {
                library.Open(Path.Combine(folder, "Other.dll"));
                Assert.Equal(["Other", "Written"], library.Program.Select(static a => a.Name).Order());
            }
            InDotnet(Path.Combine(folder, "Written.dll"), static assembly =>
            {
                Type type = assembly.GetType("Kept")!;
                object it = Activator.CreateInstance(type)!;
                type.GetMethod("Write")!.Invoke(null, [it]);
                Assert.Equal(99, type.GetField("N", BindingFlags.NonPublic | BindingFlags.Instance)!.GetValue(it));
            });
        });

    [Fact]
    public void Every_library_of_the_running_DotNet_is_a_part_of_it()
    {
        string folder = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
        using var library = new CodeLibrary(name => Path.Combine(folder, name + ".dll"));
        // Not every file there has code of .NET in it.
        string[] names = [.. Directory.EnumerateFiles(folder, "System.*.dll").Where(IsManaged).Select(static f => Path.GetFileNameWithoutExtension(f))];
        Assert.InRange(names.Length, 100, 1000);
        Assert.DoesNotContain(names, name => !library.IsPartOfDotnet(name));

        static bool IsManaged(string path)
        {
            using var read = new PEReader(File.OpenRead(path));
            return read.HasMetadata;
        }
    }

    /// <summary>A constructor of <c>Made&lt;U&gt;</c> becomes one of <c>Made</c>. The name stays in the table for types with arguments, where no compiler writes it.</summary>
    private static void NameWithoutArguments(string path)
    {
        byte[] file = File.ReadAllBytes(path);
        // The length, a generic class, which one, and the one argument: the first type parameter of the method.
        int[] places = [.. Enumerable.Range(0, file.Length - 7).Where(i => file[i] == 6 && file[i + 1] == 0x15 && file[i + 2] == 0x12 && file[i + 4] == 1 && file[i + 5] == 0x1E && file[i + 6] == 0)];
        int at = Assert.Single(places);
        file[at] = 2;
        file[at + 1] = 0x12;
        file[at + 2] = file[at + 3];
        File.WriteAllBytes(path, file);
    }

    /// <summary>The C# compiler never calls a constructor in one of these ways. Otherwise no <c>readonly</c> field in a program would count as fixed.</summary>
    [Fact]
    public void The_compiler_calls_no_constructor_a_second_time()
    {
        string[] paths =
        [
            CompiledCodeSupport.Samples(true), CompiledCodeSupport.Samples(false), CompiledCodeSupport.OldTests(true), CompiledCodeSupport.OldTests(false),
            typeof(CodeProofs).Assembly.Location, typeof(ReadOnlyFieldsTests).Assembly.Location,
        ];
        foreach (string path in paths)
        {
            using CodeLibrary library = CodeLibrary.Beside(path);
            Assert.Equal((path, (false, false)), (path, library.Open(path).MakesAgain));
        }
    }

    /// <summary>A method that <c>[UnsafeAccessor]</c> makes. The writer of the file asks for code, which <see cref="TakeCode"/> takes away.</summary>
    private static MethodBuilder Accessor(TypeBuilder type, UnsafeAccessorKind kind, string name, Type[] parameters, Type? gives = null)
    {
        MethodBuilder method = type.DefineMethod("Renew", MethodAttributes.Public | MethodAttributes.Static, gives ?? typeof(void), parameters);
        method.SetCustomAttribute(new CustomAttributeBuilder(typeof(UnsafeAccessorAttribute).GetConstructor([typeof(UnsafeAccessorKind)])!, [kind], [typeof(UnsafeAccessorAttribute).GetProperty("Name")!], [name]));
        method.GetILGenerator().Emit(OpCodes.Ret);
        return method;
    }

    private static void TakeCode(string path, string name)
    {
        byte[] file = File.ReadAllBytes(path);
        using (var read = new PEReader(ImmutableCollectionsMarshal.AsImmutableArray(file)))
        {
            MetadataReader metadata = read.GetMetadataReader();
            MethodDefinitionHandle method = metadata.MethodDefinitions.Single(m => metadata.StringComparer.Equals(metadata.GetMethodDefinition(m).Name, name) && metadata.GetMethodDefinition(m).RelativeVirtualAddress != 0);
            int row = metadata.GetTableMetadataOffset(TableIndex.MethodDef) + ((MetadataTokens.GetRowNumber(method) - 1) * metadata.GetTableRowSize(TableIndex.MethodDef));
            file.AsSpan(read.PEHeaders.MetadataStartOffset + row, sizeof(int)).Clear();
        }
        File.WriteAllBytes(path, file);
    }

    /// <summary>In the only method that handles an exception, another block handles what another one throws from now on. The writer of the file puts the two one after the other, and .NET does not ask for that.</summary>
    private static void Handle(string path, Func<ExceptionRegion, (int TryAt, int TryLength, int At, int Length)> with)
    {
        byte[] file = File.ReadAllBytes(path);
        ExceptionRegion region;
        using (var read = new PEReader(ImmutableCollectionsMarshal.AsImmutableArray(file)))
        {
            MetadataReader metadata = read.GetMetadataReader();
            region = metadata.MethodDefinitions.Select(m => metadata.GetMethodDefinition(m).RelativeVirtualAddress).Where(static a => a != 0).SelectMany(a => read.GetMethodBody(a).ExceptionRegions).Single();
        }
        byte[] clause = Clause((region.TryOffset, region.TryLength, region.HandlerOffset, region.HandlerLength));
        int at = file.AsSpan().IndexOf(clause);
        Assert.True(at > 0 && file.AsSpan(at + 1).IndexOf(clause) < 0);
        Clause(with(region)).CopyTo(file.AsSpan(at));
        File.WriteAllBytes(path, file);

        static byte[] Clause((int TryAt, int TryLength, int At, int Length) of) => [0, 0, .. BitConverter.GetBytes((ushort)of.TryAt), (byte)of.TryLength, .. BitConverter.GetBytes((ushort)of.At), (byte)of.Length];
    }

    /// <summary>A struct in a field answers a question of .NET where it stands. It can change there, and the question can have the object with the field in it.</summary>
    [Fact]
    public void A_readonly_field_can_change_while_a_struct_in_it_is_asked()
    {
        const string Here = "Diesis.Samples.FieldsHandedOn";
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using (CodeLibrary library = CodeLibrary.Beside(path))
                Assert.NotEmpty(CodeModels.ModelOf(Assert.Single(CodeModels.Find(library.Open(path), $"{Here}.BesideInAQuestion"))).DifferentPlaces());
            InDotnet(path, assembly =>
            {
                Type answer = assembly.GetType($"{Here}+Answer")!;
                Activator.CreateInstance(assembly.GetType($"{Here}+Asking`1")!.MakeGenericType(answer), Activator.CreateInstance(answer, 1));
                Assert.Equal(5, answer.GetProperty("Seen")!.GetValue(null));
            });
        }
    }

    /// <summary>A static constructor calls a method that reads a field, and writes the field once more after that. No model can say of that method what the field has.</summary>
    [Theory]
    [InlineData("ReadTooEarly", false, 1, 10)]
    [InlineData("ReadThroughAPlace", false, 1, 5)]
    [InlineData("TableReadTooEarly", false, 0, 4)]
    [InlineData("ReadInTime", true, 10, 10)]
    [InlineData("TableReadInTime", true, 4, 4)]
    public void A_static_field_that_a_method_reads_before_it_has_its_value_has_none(string name, bool hasModel, int seen, int read)
    {
        const string Here = "Diesis.Samples.StillStarting";
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            if (hasModel) Assert.NotEmpty(CompiledCodeTests.ModelsOf(path, $"{Here}.Of{name}").Methods);
            else Assert.Equal("a static field that a method reads before it has its value", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, $"{Here}.Of{name}")).Construct);
            InDotnet(path, assembly =>
            {
                MethodInfo of = assembly.GetType(Here)!.GetMethod("Of" + name)!;
                Assert.Equal(read, of.Invoke(null, of.GetParameters().Length == 0 ? null : [2]));
                Assert.Equal(seen, assembly.GetType($"{Here}+{name}")!.GetField("Seen")!.GetValue(null));
            });
        }
    }

    /// <summary>C# lets the static constructor of <c>Box&lt;string&gt;</c> write to a <c>readonly</c> field of <c>Box&lt;int&gt;</c>, through a span and also with an ordinary assignment.</summary>
    [Theory]
    [InlineData("Boxes")]
    [InlineData("AssignedBoxes")]
    public void A_readonly_field_of_a_generic_type_can_be_written_by_the_same_type_with_other_arguments(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, Refused + "Of" + name));
            foreach (bool isWritten in new[] { false, true })
                InDotnet(path, assembly =>
                {
                    Type compiled = assembly.GetType(Refused.TrimEnd('.'))!;
                    if (isWritten) compiled.GetMethod("Write" + name)!.Invoke(null, null);
                    Assert.Equal(isWritten ? 99 : 3, compiled.GetMethod("Of" + name)!.Invoke(null, null));
                });
        }
    }

    [Theory]
    [InlineData("Written")]
    [InlineData("Counted")]
    public void A_readonly_field_can_be_written_by_an_assembly_that_uses_it(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized), user = CompiledCodeSupport.OldTests(optimized);
            // Whoever asks about the first one alone does not hear of the other one.
            Assert.NotEmpty(CompiledCodeTests.ModelsOf(path, Shared + "Of" + name).Methods);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(user, Shared + "Of" + name));
            InDotnet(path, assembly =>
            {
                MethodInfo read = assembly.GetType(Shared.TrimEnd('.'))!.GetMethod("Of" + name)!;
                Assert.Equal(3, read.Invoke(null, null));
                AssemblyLoadContext.GetLoadContext(assembly)!.LoadFromAssemblyPath(user).GetType(Others.TrimEnd('.'))!.GetMethod("Write" + name)!.Invoke(null, null);
                Assert.Equal(99, read.Invoke(null, null));
            });
        }
    }

    [Theory]
    [InlineData(Shared + "OfRead")]
    [InlineData(Shared + "OfMarked")]
    [InlineData(Shared + "OfUntouched")]
    [InlineData(Others + "OfMost")]
    public void A_readonly_field_that_another_assembly_only_reads_has_its_value(string method)
    {
        foreach (bool optimized in new[] { true, false }) Assert.NotEmpty(CompiledCodeTests.ModelsOf(CompiledCodeSupport.OldTests(optimized), method).Methods);
    }

    /// <summary>A constructor writes to the fields of its object with <c>stfld</c>. The same instruction can name a static field, and takes an object then that it does nothing with.</summary>
    [Theory]
    [InlineData("not", null)]
    [InlineData("as a field of the object", "a static field that is written through a reference")]
    [InlineData("through a reference", "a static field that is written through a reference")]
    public void The_constructor_of_an_object_may_not_write_to_a_readonly_static_field(string way, string? construct)
        => KeptDelegateTests.Check(construct, "3#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder number = user.DefineField("s_number", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            ILGenerator code = user.DefineTypeInitializer().GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_3);
            code.Emit(OpCodes.Stsfld, number);
            code.Emit(OpCodes.Ret);
            code = user.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            if (way != "not") code.Emit(OpCodes.Ldarg_0);
            if (way == "through a reference") code.Emit(OpCodes.Ldflda, number);
            if (way != "not") code.Emit(OpCodes.Ldc_I4_5);
            if (way == "through a reference") code.Emit(OpCodes.Stind_I4);
            if (way == "as a field of the object") code.Emit(OpCodes.Stfld, number);
            code.Emit(OpCodes.Ret);
            code = KeptDelegateTests.Method(user, "Use", out _);
            code.Emit(OpCodes.Ldsfld, number);
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>.NET would have the new number for everybody in the process, so that the method that writes does not run here.</summary>
    [Fact]
    public void A_readonly_field_of_NET_that_the_program_writes_can_change()
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.OldTests(optimized), Others + "OfLeast"));
    }

    /// <summary>Whether somebody writes to a field is asked of the whole assembly. What another method there needs may not be there.</summary>
    [Fact]
    public void A_missing_assembly_is_only_missed_by_the_methods_that_need_it()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-").FullName;
        try
        {
            string alone = Path.Combine(folder, "Diesis.Samples.OldTests.dll");
            File.Copy(CompiledCodeSupport.OldTests(true), alone);
            Assert.NotEmpty(CompiledCodeTests.ModelsOf(alone, Others + "OfOwn").Methods);
            Assert.NotEmpty(CompiledCodeTests.ModelsOf(alone, Others + "OfMost").Methods);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(alone, Others + "OnlyReads"));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    private static void InDotnet(string path, Action<Assembly> then)
    {
        var context = new AssemblyLoadContext("fields", isCollectible: true);
        then(CompiledCodeSupport.LoadCopy(context, path));
        context.Unload();
    }
}
