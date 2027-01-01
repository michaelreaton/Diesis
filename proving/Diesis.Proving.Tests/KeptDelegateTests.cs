// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The compiler keeps a delegate that captures nothing in a hidden field, and makes a hidden object for captured variables. A model leaves both out. Code of a person can look almost the
/// same, and then nothing may be left out. Compilers differ in what they write, so the code is written here instruction by instruction.
/// </summary>
public class KeptDelegateTests
{
    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static;
    private static readonly string[] TwoMethods = ["Halve", "Double"];
    private static readonly string[] TwoUses = ["Use", "UseAgain"];

    [Theory]
    [InlineData(true, false, null)]
    // `Kept ??= Halve` was compiled to this up to C# 10.
    [InlineData(false, false, "a static field that can change")]
    [InlineData(true, true, "a static field that can change")]
    public void Only_a_hidden_field_that_is_written_once_is_left_out(bool isHidden, bool isWrittenTwice, string? construct)
        => Check(construct, "Twice_with_Halve x1", module =>
        {
            TypeBuilder holder = Class(module, "Holder", isHidden), user = Class(module, "User", false);
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            ILGenerator halve = Method(user, "Halve", out MethodBuilder half);
            halve.Emit(OpCodes.Ldarg_0);
            halve.Emit(OpCodes.Ldc_I4_2);
            halve.Emit(OpCodes.Div);
            halve.Emit(OpCodes.Ret);
            MethodBuilder twice = user.DefineMethod("Twice", Shared, typeof(int), [typeof(int), typeof(Func<int, int>)]);
            ILGenerator code = twice.GetILGenerator();
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            Label isThere = code.DefineLabel();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldsfld, kept);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Brtrue_S, isThere);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ldftn, half);
            code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Stsfld, kept);
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Call, twice);
            code.Emit(OpCodes.Ret);
            if (isWrittenTwice)
            {
                code = user.DefineMethod("Replace", Shared, typeof(void), [typeof(Func<int, int>)]).GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Stsfld, kept);
                code.Emit(OpCodes.Ret);
            }
            return [holder, user];
        });

    /// <summary>With <c>Func&lt;string?, int&gt;</c> the compiler puts a new delegate into a variable and reads it again, and the way of the one that is there passes over both. Nobody else may read that variable.</summary>
    [Theory]
    [InlineData("nobody", null)]
    [InlineData("another delegate", null)]
    [InlineData("later", "a static field that can change")]
    [InlineData("its address", "a static field that can change")]
    [InlineData("after a jump", "a static field that can change")]
    [InlineData("its address after it was written", "a static field that can change")]
    [InlineData("in a block that catches", "a jump into a block for an exception")]
    [InlineData("in a block that always runs", "a jump into a block for an exception")]
    [InlineData("not itself", "a static field that can change")]
    public void A_new_delegate_can_go_through_a_variable_that_nobody_else_reads(string reads, string? construct)
        => Check(construct, "Halve", module =>
        {
            TypeBuilder holder = Class(module, "Holder", true), user = Class(module, "User", false);
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            ILGenerator code = Method(user, "Halve", out MethodBuilder half);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_2);
            code.Emit(OpCodes.Div);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            LocalBuilder variable = code.DeclareLocal(typeof(Func<int, int>)), second = code.DeclareLocal(typeof(Func<int, int>));
            bool isInABlock = reads.StartsWith("in a block", StringComparison.Ordinal);
            Label end = isInABlock ? code.BeginExceptionBlock() : default;
            for (int i = 0; i < (reads == "another delegate" ? 2 : 1); i++)
            {
                Label isThere = code.DefineLabel(), isRead = code.DefineLabel();
                code.Emit(OpCodes.Ldsfld, kept);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Brtrue_S, isThere);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldftn, half);
                code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, kept);
                code.Emit(OpCodes.Stloc, variable);
                code.MarkLabel(isRead);
                code.Emit(OpCodes.Ldloc, reads == "not itself" ? second : variable);
                code.MarkLabel(isThere);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
                code.Emit(OpCodes.Starg_S, (byte)0);
                if (reads == "after a jump")
                {
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Ldc_I4, 1000);
                    code.Emit(OpCodes.Bgt, isRead);
                }
            }
            if (isInABlock)
            {
                code.Emit(OpCodes.Leave, end);
                if (reads == "in a block that catches") code.BeginCatchBlock(typeof(Exception));
                else code.BeginFinallyBlock();
                code.Emit(OpCodes.Ldloc, variable);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
                code.Emit(OpCodes.Starg_S, (byte)0);
                if (reads == "in a block that catches") code.Emit(OpCodes.Pop);
                code.EndExceptionBlock();
            }
            if (reads == "its address after it was written")
            {
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Stloc, variable);
            }
            if (reads is "later" or "its address" or "its address after it was written")
            {
                code.Emit(reads == "later" ? OpCodes.Ldloc : OpCodes.Ldloca, variable);
                if (reads != "later") code.Emit(OpCodes.Ldind_Ref);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
                code.Emit(OpCodes.Starg_S, (byte)0);
            }
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ret);
            return [holder, user];
        }, save: reads.StartsWith("in a block", StringComparison.Ordinal) ? SaveWithAWriteBeforeTheBlock : null, runs: reads.StartsWith("in a block", StringComparison.Ordinal) ? false : null);

    /// <summary>
    /// The writer of .NET puts a jump before a block that handles an exception. Here two instructions that nobody reaches take its place, and they write the variable that the block reads first.
    /// </summary>
    private static void SaveWithAWriteBeforeTheBlock(PersistedAssemblyBuilder assembly, string path)
    {
        assembly.Save(path);
        byte[] file = File.ReadAllBytes(path);
        using var reader = new PEReader(new MemoryStream(file, writable: false));
        MetadataReader metadata = reader.GetMetadataReader();
        int address = metadata.GetMethodDefinition(metadata.MethodDefinitions.Single(m => metadata.StringComparer.Equals(metadata.GetMethodDefinition(m).Name, "Use"))).RelativeVirtualAddress;
        SectionHeader section = reader.PEHeaders.SectionHeaders[reader.PEHeaders.GetContainingSectionIndex(address)];
        int block = Assert.Single(reader.GetMethodBody(address).ExceptionRegions).HandlerOffset, begin = section.PointerToRawData + address - section.VirtualAddress + 12 + block;
        // `leave` with four bytes for the way becomes `nop; nop; nop; ldnull; stloc.0`.
        Assert.Equal(0xDD, file[begin - 5]);
        file.AsSpan(begin - 5, 3).Clear();
        file[begin - 2] = 0x14;
        file[begin - 1] = 0x0A;
        File.WriteAllBytes(path, file);
    }

    /// <summary>The compiler has one hidden field for a method that is named as a delegate in several places.</summary>
    [Theory]
    [InlineData("same", null)]
    [InlineData("another", "a static field that can change")]
    [InlineData("jumps", "a static field that can change")]
    public void A_hidden_field_that_is_always_given_the_same_method_is_left_out(string second, string? construct)
        => Check(construct, "Halve", module =>
        {
            TypeBuilder holder = Class(module, "Holder", true), user = Class(module, "User", false);
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            MethodBuilder[] methods = [.. TwoMethods.Select(name =>
            {
                ILGenerator code = Method(user, name, out MethodBuilder method);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_2);
                code.Emit(name == "Halve" ? OpCodes.Div : OpCodes.Mul);
                code.Emit(OpCodes.Ret);
                return method;
            })];
            foreach (string name in TwoUses)
            {
                ILGenerator code = Method(user, name, out _);
                Label isThere = code.DefineLabel(), isMade = code.DefineLabel();
                code.Emit(OpCodes.Ldsfld, kept);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Brtrue_S, isThere);
                code.Emit(OpCodes.Pop);
                if (name == "UseAgain" && second == "jumps")
                {
                    code.Emit(OpCodes.Ldnull);
                    code.Emit(OpCodes.Ldarg_0);
                    code.Emit(OpCodes.Brtrue_S, isMade);
                    code.Emit(OpCodes.Pop);
                }
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldftn, methods[name == "UseAgain" && second == "another" ? 1 : 0]);
                code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
                code.MarkLabel(isMade);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, kept);
                code.MarkLabel(isThere);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
                code.Emit(OpCodes.Ret);
            }
            return [holder, user];
        });

    /// <summary>Whoever gives the field another delegate need not do it as the compiler does.</summary>
    [Theory]
    [InlineData("not", null)]
    [InlineData("as a field of an object", "a static field that can change")]
    [InlineData("through a reference", "a static field that can change")]
    [InlineData("after a jump", "a static field that can change")]
    public void No_other_method_may_give_the_field_another_delegate(string way, string? construct)
        => Check(construct, "x1.sdiv 2#32", module =>
        {
            TypeBuilder holder = Class(module, "Holder", true), user = Class(module, "User", false);
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            ConstructorInfo make = typeof(Func<int, int>).GetConstructors()[0];
            MethodBuilder[] methods = [.. TwoMethods.Select(name =>
            {
                ILGenerator code = Method(user, name, out MethodBuilder method);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_2);
                code.Emit(name == "Halve" ? OpCodes.Div : OpCodes.Mul);
                code.Emit(OpCodes.Ret);
                return method;
            })];
            ILGenerator code = Method(user, "Use", out _);
            Label isThere = code.DefineLabel();
            code.Emit(OpCodes.Ldsfld, kept);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Brtrue_S, isThere);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ldftn, methods[0]);
            code.Emit(OpCodes.Newobj, make);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Stsfld, kept);
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Replace", out _);
            Label isHalve = code.DefineLabel(), isMade = code.DefineLabel();
            if (way == "as a field of an object") code.Emit(OpCodes.Ldnull);
            if (way == "through a reference") code.Emit(OpCodes.Ldsflda, kept);
            if (way == "after a jump")
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Brtrue_S, isHalve);
            }
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ldftn, methods[1]);
            code.Emit(OpCodes.Newobj, make);
            if (way == "not") code.Emit(OpCodes.Pop);
            if (way == "as a field of an object") code.Emit(OpCodes.Stfld, kept);
            if (way == "through a reference") code.Emit(OpCodes.Stind_Ref);
            if (way == "after a jump")
            {
                code.Emit(OpCodes.Br_S, isMade);
                code.MarkLabel(isHalve);
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldftn, methods[0]);
                code.Emit(OpCodes.Newobj, make);
                code.MarkLabel(isMade);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, kept);
                code.Emit(OpCodes.Pop);
            }
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ret);
            return [holder, user];
        });

    /// <summary>
    /// A lambda without captured variables is a method of a hidden object, which nobody asks for anything. A class with the mark of the compiler may have none: .NET refuses to make the delegate then. And a method of it
    /// may ask for its object.
    /// </summary>
    [Theory]
    [InlineData("the compiler's", null)]
    [InlineData("nobody makes one", "a static field that can change")]
    [InlineData("not readonly", "a static field that can change")]
    [InlineData("made late", "a static field that can change")]
    [InlineData("asked for", "a static field that can change")]
    // .NET asks for the class before it makes the delegate, so what fails there fails in the method.
    [InlineData("the constructor fails", "a static field that can change")]
    [InlineData("the static constructor fails", "a static field that can change")]
    [InlineData("a field after it fails", "a static field that can change")]
    [InlineData("the class is abstract", "a static field that can change")]
    [InlineData("made by a method", "a static field that can change")]
    // Only with a mark for the runtime does a method with the name of a constructor run as one.
    [InlineData("a method like a static constructor", "a static field that can change")]
    [InlineData("made by a method like a constructor", "a static field that can change")]
    [InlineData("kept as a number", "a static field that can change")]
    [InlineData("the class is an enum", "a static field that can change")]
    // .NET cannot load a class whose fields lie over each other like this, or whose base class is sealed, or whose static constructor has another form. Of two static constructors it runs the second.
    [InlineData("a number over an object", "a type with a layout of its own")]
    [InlineData("a base with the name of another", "a static field that can change")]
    [InlineData("a static constructor with a parameter", "a static constructor that .NET does not take")]
    [InlineData("a static constructor with a result", "a static constructor that .NET does not take")]
    [InlineData("a generic static constructor", "a static constructor that .NET does not take")]
    [InlineData("a static constructor of an object", "a static constructor that .NET does not take")]
    [InlineData("two static constructors", "a static constructor that .NET does not take")]
    [InlineData("made by a generic constructor", "a static field that can change")]
    // The class is as the compiler writes it, but the delegate is made without the object, and .NET refuses that.
    [InlineData("left out", "a delegate for a method of a struct or of no object")]
    [InlineData("left out, and not kept", "a delegate for a method of a struct or of no object")]
    public void The_object_of_a_lambda_is_left_out_only_when_it_is_always_there(string way, string? construct)
        => Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = Class(module, "User", false);
            TypeBuilder? other = way == "a base with the name of another" ? module.DefineType("System.Object", TypeAttributes.Public, typeof(object)) : null;
            TypeAttributes form = way switch { "the class is abstract" => TypeAttributes.Abstract, "a number over an object" => TypeAttributes.ExplicitLayout, _ => 0 };
            TypeBuilder holder = module.DefineType("Written.Holder", TypeAttributes.Public | form | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, way == "the class is an enum" ? typeof(Enum) : other ?? typeof(object));
            if (way == "a number over an object")
            {
                holder.DefineField("Text", typeof(string), FieldAttributes.Public).SetOffset(0);
                holder.DefineField("Number", typeof(int), FieldAttributes.Public).SetOffset(0);
            }
            holder.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            FieldBuilder one = holder.DefineField("One", way == "kept as a number" ? typeof(int) : holder, FieldAttributes.Public | FieldAttributes.Static | (way == "not readonly" ? 0 : FieldAttributes.InitOnly));
            ConstructorBuilder constructor = holder.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            ILGenerator code = constructor.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            if (way == "the constructor fails") Fail(code);
            else code.Emit(OpCodes.Ret);
            if (way != "nobody makes one")
            {
                if (way == "two static constructors") StaticConstructor(holder, way).GetILGenerator().Emit(OpCodes.Ret);
                code = way.Contains("static constructor", StringComparison.Ordinal) && !way.EndsWith("fails", StringComparison.Ordinal) ? StaticConstructor(holder, way).GetILGenerator() : holder.DefineTypeInitializer().GetILGenerator();
                if (way == "made late")
                {
                    code.Emit(OpCodes.Ldsfld, one);
                    code.Emit(OpCodes.Pop);
                }
                if (way.StartsWith("made by a", StringComparison.Ordinal))
                {
                    MethodBuilder maker = holder.DefineMethod(way == "made by a method" ? "Make" : ".ctor", MethodAttributes.Public | (way == "made by a generic constructor" ? MethodAttributes.SpecialName | MethodAttributes.RTSpecialName : 0), typeof(void), []);
                    if (way == "made by a generic constructor") maker.DefineGenericParameters("T");
                    ILGenerator make = maker.GetILGenerator();
                    make.Emit(OpCodes.Ldarg_0);
                    make.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
                    make.Emit(OpCodes.Ret);
                    code.Emit(OpCodes.Newobj, maker);
                }
                else
                {
                    code.Emit(OpCodes.Newobj, constructor);
                }
                code.Emit(OpCodes.Stsfld, one);
                if (way == "a field after it fails")
                {
                    code.Emit(OpCodes.Ldstr, "no number");
                    code.Emit(OpCodes.Call, typeof(int).GetMethod("Parse", [typeof(string)])!);
                    code.Emit(OpCodes.Stsfld, holder.DefineField("Number", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly));
                }
                if (way == "a static constructor with a result") code.Emit(OpCodes.Ldc_I4_0);
                if (way == "the static constructor fails") Fail(code);
                else code.Emit(OpCodes.Ret);
            }
            // A static lambda needs no object, but its class has to be one that .NET can load.
            bool isStatic = way == "the class is an enum";
            if (isStatic) holder.DefineField("value__", typeof(int), FieldAttributes.Public | FieldAttributes.SpecialName | FieldAttributes.RTSpecialName);
            MethodBuilder next = holder.DefineMethod("Next", MethodAttributes.Assembly | (isStatic ? MethodAttributes.Static : 0), typeof(int), [typeof(int)]);
            code = next.GetILGenerator();
            if (way == "asked for")
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Pop);
            }
            code.Emit(isStatic ? OpCodes.Ldarg_0 : OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Add);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            Label isThere = code.DefineLabel();
            bool isKept = way != "left out, and not kept";
            if (isKept)
            {
                code.Emit(OpCodes.Ldsfld, kept);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Brtrue_S, isThere);
                code.Emit(OpCodes.Pop);
            }
            if (isStatic || way.StartsWith("left out", StringComparison.Ordinal)) code.Emit(OpCodes.Ldnull);
            else code.Emit(OpCodes.Ldsfld, one);
            code.Emit(OpCodes.Ldftn, next);
            code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
            if (isKept)
            {
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, kept);
            }
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            return other is null ? [holder, user] : [other, holder, user];
        });

    /// <summary>A method with the name of a static constructor, and with the mark for the runtime unless it is only like one.</summary>
    internal static MethodBuilder StaticConstructor(TypeBuilder type, string way)
    {
        MethodAttributes marks = MethodAttributes.Private | MethodAttributes.SpecialName | (way == "a method like a static constructor" ? 0 : MethodAttributes.RTSpecialName) | (way == "a static constructor of an object" ? 0 : MethodAttributes.Static);
        MethodBuilder method = type.DefineMethod(".cctor", marks, way == "a static constructor with a result" ? typeof(int) : typeof(void), way == "a static constructor with a parameter" ? [typeof(int)] : []);
        if (way == "a generic static constructor") method.DefineGenericParameters("T");
        return method;
    }

    /// <summary>What .NET runs for the values of static fields is the only static constructor. It does not load a class with one of another form, and of two it runs the second.</summary>
    [Theory]
    [InlineData("a static constructor", null)]
    [InlineData("two static constructors", "a static constructor that .NET does not take")]
    [InlineData("a static constructor with a parameter", "a static constructor that .NET does not take")]
    [InlineData("a static constructor with a result", "a static constructor that .NET does not take")]
    [InlineData("a static constructor of an object", "a static constructor that .NET does not take")]
    [InlineData("a generic static constructor", "a static constructor that .NET does not take")]
    public void A_class_that_NET_does_not_load_has_no_values(string way, string? construct)
        => Check(construct, "7", module =>
        {
            TypeBuilder user = Class(module, "User", false), holder = Class(module, "Holder", false);
            FieldBuilder number = holder.DefineField("Number", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            ILGenerator code = StaticConstructor(holder, way).GetILGenerator();
            code.Emit(OpCodes.Ldc_I4_7);
            code.Emit(OpCodes.Stsfld, number);
            if (way == "a static constructor with a result") code.Emit(OpCodes.Ldc_I4_0);
            code.Emit(OpCodes.Ret);
            if (way == "two static constructors") Fail(StaticConstructor(holder, way).GetILGenerator());
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldsfld, number);
            code.Emit(OpCodes.Add);
            code.Emit(OpCodes.Ret);
            return [holder, user];
        });

    /// <summary>
    /// With the mark <c>beforefieldinit</c>, a call of a static method does not run the static constructor. But a class with one of another form is not loaded at all, and then the method does not run either.
    /// </summary>
    [Theory]
    [InlineData("a static constructor", null)]
    [InlineData("two static constructors", "a static constructor that .NET does not take")]
    [InlineData("a static constructor with a parameter", "a static constructor that .NET does not take")]
    [InlineData("a static constructor with a result", "a static constructor that .NET does not take")]
    [InlineData("a static constructor of an object", "a static constructor that .NET does not take")]
    [InlineData("a generic static constructor", "a static constructor that .NET does not take")]
    public void A_method_of_a_class_that_NET_does_not_load_has_no_model(string way, string? construct)
        => Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = Class(module, "User", false);
            TypeBuilder holder = module.DefineType("Written.Holder", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, typeof(object));
            for (int i = 0; i < (way == "two static constructors" ? 2 : 1); i++)
            {
                ILGenerator start = StaticConstructor(holder, way).GetILGenerator();
                if (way == "a static constructor with a result") start.Emit(OpCodes.Ldc_I4_0);
                start.Emit(OpCodes.Ret);
            }
            ILGenerator code = Method(holder, "Next", out MethodBuilder next);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Add);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, next);
            code.Emit(OpCodes.Ret);
            return [holder, user];
        });

    /// <summary>A library can have a class of its own with the name <c>System.Object</c>. Its constructor does what is written there, and its fields lie in each object of a class derived from it.</summary>
    [Theory]
    [InlineData(false, false, false, null, "7#32")]
    [InlineData(true, false, false, null, "7#32")]
    [InlineData(true, false, true, null, ".throws .invalidOperation")]
    [InlineData(true, true, false, "a type with a layout of its own", "")]
    public void Another_class_with_the_name_of_object_is_not_object(bool isAnother, bool hasLayout, bool fails, string? construct, string expected)
        => Check(construct, expected, module =>
        {
            TypeBuilder user = Class(module, "User", false);
            TypeBuilder? other = isAnother ? module.DefineType("System.Object", TypeAttributes.Public, typeof(object)) : null;
            TypeBuilder holder = module.DefineType("Written.Holder", TypeAttributes.Public | TypeAttributes.Sealed | (hasLayout ? TypeAttributes.ExplicitLayout : 0), other ?? typeof(object));
            FieldBuilder number = (other ?? holder).DefineField("Number", typeof(int), FieldAttributes.Public);
            FieldBuilder second = holder.DefineField("Second", typeof(int), FieldAttributes.Public);
            if (hasLayout) second.SetOffset(0);
            ConstructorInfo below = typeof(object).GetConstructor([])!;
            ILGenerator code;
            if (other is not null)
            {
                ConstructorBuilder made = other.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
                code = made.GetILGenerator();
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Call, below);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_7);
                code.Emit(OpCodes.Stfld, number);
                if (fails) Fail(code);
                else code.Emit(OpCodes.Ret);
                below = made;
            }
            ConstructorBuilder constructor = holder.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            code = constructor.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, below);
            if (other is null)
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_7);
                code.Emit(OpCodes.Stfld, number);
            }
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Newobj, constructor);
            code.Emit(OpCodes.Ldfld, number);
            code.Emit(OpCodes.Ret);
            return other is null ? [holder, user] : [other, holder, user];
        });

    /// <summary>
    /// In a generic class, <c>Holder&lt;T&gt;.One = new Holder&lt;T&gt;()</c> is done once for each T. With the int in place of the T, .NET makes the object for another class, and lets nobody but this one write to its field.
    /// And a variable of one of these constructors can be of a type that .NET does not load for one T, and loads for others.
    /// </summary>
    [Theory]
    [InlineData("", null)]
    [InlineData("an object of another class", "a static field that can change")]
    [InlineData("a large variable of the constructor", "a type that .NET may not load")]
    [InlineData("a large variable of the static constructor", "a type that .NET may not load")]
    [InlineData("the fields named before, and a large variable of the constructor", "a type that .NET may not load")]
    public void The_object_of_a_generic_class_is_that_of_the_same_type_arguments(string way, string? construct)
        => Check(construct, "x1 + 1#32", module =>
        {
            TypeBuilder user = Class(module, "User", false), holder = Class(module, "Holder`1", true), large = LoadedTypesTests.Large(module), four = LoadedTypesTests.Four(module, "Four`1");
            Type any = holder.DefineGenericParameters("T")[0], own = holder.MakeGenericType(any), written = way == "an object of another class" ? holder.MakeGenericType(typeof(int)) : own;
            Type used = holder.MakeGenericType(way.Contains("a large", StringComparison.Ordinal) ? large : typeof(string));
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            FieldBuilder one = holder.DefineField("One", own, FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            ConstructorBuilder constructor = holder.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            ILGenerator code = constructor.GetILGenerator();
            if (way.EndsWith("of the constructor", StringComparison.Ordinal)) code.DeclareLocal(four.MakeGenericType(any));
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            code.Emit(OpCodes.Ret);
            code = holder.DefineTypeInitializer().GetILGenerator();
            if (way.EndsWith("of the static constructor", StringComparison.Ordinal)) code.DeclareLocal(four.MakeGenericType(any));
            code.Emit(OpCodes.Newobj, TypeBuilder.GetConstructor(written, constructor));
            code.Emit(OpCodes.Stsfld, TypeBuilder.GetField(written, one));
            code.Emit(OpCodes.Ret);
            MethodBuilder next = holder.DefineMethod("Next", MethodAttributes.Assembly, typeof(int), [typeof(int)]);
            code = next.GetILGenerator();
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Add);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            Label isThere = code.DefineLabel();
            // What the names of the fields need is asked for once. That this is not all, only the instruction that reads one says.
            foreach (FieldBuilder field in way.StartsWith("the fields", StringComparison.Ordinal) ? [kept, one] : Array.Empty<FieldBuilder>())
            {
                code.Emit(OpCodes.Ldtoken, TypeBuilder.GetField(used, field));
                code.Emit(OpCodes.Pop);
            }
            code.Emit(OpCodes.Ldsfld, TypeBuilder.GetField(used, kept));
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Brtrue_S, isThere);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldsfld, TypeBuilder.GetField(used, one));
            code.Emit(OpCodes.Ldftn, TypeBuilder.GetMethod(used, next));
            code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Stsfld, TypeBuilder.GetField(used, kept));
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            return [large, four, holder, user];
        }, way == "an object of another class" ? null : construct is null);

    /// <summary>The delegate for a static method needs no object. But the field that keeps it stands in a class, and .NET runs the static constructor of that class first.</summary>
    [Theory]
    [InlineData("", null)]
    [InlineData("the static constructor fails", "a static field that can change")]
    // .NET does not load a class with one of these.
    [InlineData("a static field of a type that lives only on the stack", "a type that .NET may not load")]
    [InlineData("a field for a reference with its type", "a type that .NET may not load")]
    [InlineData("a field for nothing", "a type that .NET may not load")]
    [InlineData("a method of its interface is missing", "a static field that can change")]
    [InlineData("a distance of three between its fields", "a static field that can change")]
    public void A_kept_delegate_is_left_out_only_when_its_class_cannot_fail(string way, string? construct)
        => Check(construct, "x1.sdiv 2#32", module =>
        {
            TypeBuilder user = Class(module, "User", false);
            TypeBuilder holder = way == "a distance of three between its fields"
                ? module.DefineType("Written.Holder", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(object), (PackingSize)3, 16)
                : module.DefineType("Written.Holder", TypeAttributes.Public | TypeAttributes.Sealed, typeof(object));
            holder.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
            FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            if (way == "the static constructor fails") Fail(holder.DefineTypeInitializer().GetILGenerator());
            if (way == "a static field of a type that lives only on the stack") holder.DefineField("Letters", typeof(Span<int>), FieldAttributes.Private | FieldAttributes.Static);
            if (way == "a field for a reference with its type") holder.DefineField("Any", typeof(TypedReference), FieldAttributes.Private);
            if (way == "a field for nothing") holder.DefineField("Nothing", typeof(void), FieldAttributes.Private);
            if (way == "a method of its interface is missing") holder.AddInterfaceImplementation(typeof(IComparable));
            ILGenerator code = Method(user, "Halve", out MethodBuilder half);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4_2);
            code.Emit(OpCodes.Div);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            Label isThere = code.DefineLabel();
            code.Emit(OpCodes.Ldsfld, kept);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Brtrue_S, isThere);
            code.Emit(OpCodes.Pop);
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ldftn, half);
            code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
            code.Emit(OpCodes.Dup);
            code.Emit(OpCodes.Stsfld, kept);
            code.MarkLabel(isThere);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            return [holder, user];
        });

    /// <summary>
    /// A static constructor of a class often keeps a lambda, and a model that needs this class leaves that out. The names of the compiler, such as <c>&lt;&gt;c.&lt;&gt;9</c>, do not say that nothing fails there:
    /// anybody who writes the instructions can choose them.
    /// </summary>
    [Theory]
    [InlineData("the compiler's", null)]
    [InlineData("nobody makes one", "a type with a static constructor")]
    [InlineData("the constructor fails", "a type with a static constructor")]
    [InlineData("the static constructor fails", "a type with a static constructor")]
    [InlineData("the class is abstract", "a type with a static constructor")]
    public void The_names_of_the_compiler_do_not_say_that_a_static_constructor_ends_well(string way, string? construct)
        => Check(construct, "5#32", module =>
        {
            TypeBuilder user = module.DefineType("Written.User", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract, typeof(object));
            TypeBuilder hidden = user.DefineNestedType("<>c", TypeAttributes.NestedPrivate | (way == "the class is abstract" ? TypeAttributes.Abstract : 0) | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, typeof(object));
            hidden.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
            FieldBuilder one = hidden.DefineField("<>9", hidden, FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
            ConstructorBuilder constructor = hidden.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            ILGenerator code = constructor.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            if (way == "the constructor fails") Fail(code);
            else code.Emit(OpCodes.Ret);
            if (way != "nobody makes one")
            {
                code = hidden.DefineTypeInitializer().GetILGenerator();
                code.Emit(OpCodes.Newobj, constructor);
                code.Emit(OpCodes.Stsfld, one);
                if (way == "the static constructor fails") Fail(code);
                else code.Emit(OpCodes.Ret);
            }
            MethodBuilder next = hidden.DefineMethod("<.cctor>b__0", MethodAttributes.Assembly, typeof(int), [typeof(int)]);
            code = next.GetILGenerator();
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Ret);
            FieldBuilder kept = user.DefineField("s_kept", typeof(Func<int, int>), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            FieldBuilder number = user.DefineField("s_five", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            code = user.DefineTypeInitializer().GetILGenerator();
            code.Emit(OpCodes.Ldsfld, one);
            code.Emit(OpCodes.Ldftn, next);
            code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
            code.Emit(OpCodes.Stsfld, kept);
            code.Emit(OpCodes.Ldc_I4_5);
            code.Emit(OpCodes.Stsfld, number);
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Ldsfld, number);
            code.Emit(OpCodes.Ret);
            return [user, hidden];
        });

    /// <summary>
    /// Another method may have run before a static constructor, and have put the delegate there. So it makes no difference only when nobody asks whether it is there for any other reason than to make it.
    /// </summary>
    [Theory]
    [InlineData("makes it", null)]
    [InlineData("asks", "a type with a static constructor")]
    [InlineData("goes another way", "a type with a static constructor")]
    [InlineData("goes back", "a type with a static constructor")]
    public void Whether_a_delegate_is_kept_already_is_no_question_for_a_model(string way, string? construct)
        => Check(construct, "1#32", module =>
        {
            TypeBuilder user = Class(module, "User", false), other = Class(module, "Other", false);
            TypeBuilder hidden = user.DefineNestedType("<>c", TypeAttributes.NestedAssembly | TypeAttributes.Sealed | TypeAttributes.Abstract | TypeAttributes.BeforeFieldInit, typeof(object));
            hidden.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
            FieldBuilder kept = hidden.DefineField("<>9__0", typeof(Func<int, int>), FieldAttributes.Assembly | FieldAttributes.Static);
            FieldBuilder number = user.DefineField("s_number", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            ILGenerator code = Method(other, "Same", out MethodBuilder same);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ret);
            code = Method(other, "Fill", out _);
            Keep(code);
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Callvirt, typeof(Func<int, int>).GetMethod("Invoke")!);
            code.Emit(OpCodes.Ret);
            code = user.DefineTypeInitializer().GetILGenerator();
            Label isThere = code.DefineLabel(), end = code.DefineLabel(), again = code.DefineLabel();
            if (way == "asks")
            {
                code.Emit(OpCodes.Ldsfld, kept);
                code.Emit(OpCodes.Brtrue_S, isThere);
            }
            else if (way == "goes another way")
            {
                KeepOr(code, isThere);
                code.Emit(OpCodes.Pop);
            }
            else if (way == "goes back")
            {
                // The one that is there is taken away, and it asks again.
                code.Emit(OpCodes.Ldnull);
                code.MarkLabel(again);
                code.Emit(OpCodes.Pop);
                KeepOr(code, again);
                code.Emit(OpCodes.Pop);
            }
            else
            {
                Keep(code);
                code.Emit(OpCodes.Pop);
            }
            code.Emit(OpCodes.Ldc_I4_1);
            code.Emit(OpCodes.Stsfld, number);
            if (way is "asks" or "goes another way")
            {
                code.Emit(OpCodes.Br_S, end);
                code.MarkLabel(isThere);
                if (way == "goes another way") code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ldc_I4_2);
                code.Emit(OpCodes.Stsfld, number);
                code.MarkLabel(end);
            }
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Ldsfld, number);
            code.Emit(OpCodes.Ret);
            return [user, hidden, other];

            void Keep(ILGenerator code)
            {
                Label isKept = code.DefineLabel();
                KeepOr(code, isKept);
                code.MarkLabel(isKept);
            }

            void KeepOr(ILGenerator code, Label isKept)
            {
                code.Emit(OpCodes.Ldsfld, kept);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Brtrue_S, isKept);
                code.Emit(OpCodes.Pop);
                code.Emit(OpCodes.Ldnull);
                code.Emit(OpCodes.Ldftn, same);
                code.Emit(OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0]);
                code.Emit(OpCodes.Dup);
                code.Emit(OpCodes.Stsfld, kept);
            }
        });

    /// <summary>The object for captured variables begins with zeros. One whose constructor puts something there does not.</summary>
    [Theory]
    [InlineData(false, "0#32")]
    [InlineData(true, "5#32")]
    public void The_constructor_of_a_hidden_object_counts_when_it_does_something(bool setsFive, string expected)
        => Check(null, expected, module =>
        {
            TypeBuilder hidden = Class(module, "Holder", true), user = Class(module, "User", false);
            FieldBuilder number = hidden.DefineField("Number", typeof(int), FieldAttributes.Public);
            ConstructorBuilder constructor = hidden.DefineConstructor(MethodAttributes.Public, CallingConventions.HasThis, []);
            ILGenerator code = constructor.GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            if (setsFive)
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Ldc_I4_5);
                code.Emit(OpCodes.Stfld, number);
            }
            code.Emit(OpCodes.Ret);
            code = Method(user, "Use", out _);
            code.Emit(OpCodes.Newobj, constructor);
            code.Emit(OpCodes.Ldfld, number);
            code.Emit(OpCodes.Ret);
            return [hidden, user];
        });

    internal static TypeBuilder Class(ModuleBuilder module, string name, bool isHidden)
    {
        TypeBuilder type = module.DefineType("Written." + name, TypeAttributes.Public | TypeAttributes.Class | TypeAttributes.Sealed, typeof(object));
        if (isHidden) type.SetCustomAttribute(new CustomAttributeBuilder(typeof(CompilerGeneratedAttribute).GetConstructor([])!, []));
        return type;
    }

    private static void Fail(ILGenerator code)
    {
        code.Emit(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor([])!);
        code.Emit(OpCodes.Throw);
    }

    internal static ILGenerator Method(TypeBuilder type, string name, out MethodBuilder method)
    {
        method = type.DefineMethod(name, Shared, typeof(int), [typeof(int)]);
        return method.GetILGenerator();
    }

    /// <param name="construct">Why there is no model. Null when there is one.</param>
    /// <param name="expected">What stands in the model.</param>
    /// <param name="write">Writes the types.</param>
    /// <param name="isLoaded">Whether .NET loads all that the method needs, to be tried out. Null when that is not the question.</param>
    /// <param name="save">Writes the file, when it is to have something that the writer of .NET does not write.</param>
    /// <param name="runs">Whether .NET runs the method, to be tried out. Null when that is not the question.</param>
    internal static void Check(string? construct, string expected, Func<ModuleBuilder, TypeBuilder[]> write, bool? isLoaded = null, Action<PersistedAssemblyBuilder, string>? save = null, bool? runs = null)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-written-").FullName;
        try
        {
            string path = Path.Combine(folder, "Written.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
            foreach (TypeBuilder type in write(assembly.DefineDynamicModule("Written"))) type.CreateType();
            if (save is null) assembly.Save(path);
            else save(assembly, path);
            if (isLoaded is { } answer) Assert.Equal(answer, Loads(path));
            if (runs is { } does)
            {
                Exception? problem = Record.Exception(() => Loads(path));
                if (does) Assert.Null(problem);
                else Assert.IsType<InvalidProgramException>(Assert.IsType<TargetInvocationException>(problem).InnerException);
            }
            if (construct is not null)
            {
                Assert.Equal(construct, Assert.Throws<NotModeledException>(() => TextOf(path)).Construct);
                return;
            }
            string text = TextOf(path);
            Assert.True(text.Contains(expected, StringComparison.Ordinal), text);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    private static bool Loads(string path)
    {
        var context = LoadedCopies.New(null);
        try
        {
            using var file = new MemoryStream(File.ReadAllBytes(path));
            context.LoadFromStream(file).GetType("Written.User")!.GetMethod("Use")!.Invoke(null, [3]);
            return true;
        }
        catch (Exception problem) when (problem is TypeLoadException or TargetInvocationException { InnerException: TypeLoadException or BadImageFormatException or TypeInitializationException { InnerException: TypeLoadException } })
        {
            return false;
        }
    }

    private static string TextOf(string path)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        var models = new CodeModels();
        foreach (CilMethod method in CodeModels.Find(library.Open(path), "Written.User.Use")) models.Add(method);
        return models.Write();
    }
}
