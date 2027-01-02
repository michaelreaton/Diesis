// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading.Tasks;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An object with an array, to which .NET writes when nobody has the object any more.</summary>
internal sealed class Lease
{
    public readonly int[] Row = new int[2];

    ~Lease() => Row[0] = 9;
}

/// <summary>A method with the name of a finalizer, and none that .NET would call by itself.</summary>
internal sealed class OnlyHasTheName(int length)
{
    public readonly int[] Row = new int[length & 3];

    public static int Finalize(int x) => x;
}

internal static class Leases
{
    /// <summary>The method goes on with the array for a while, and nobody has the object.</summary>
    public static int First(int steps)
    {
        int[] row = new Lease().Row;
        for (int i = 0; i < steps; i++) row[1] ^= i;
        return row[0];
    }

    /// <summary>The same, and the object ends on the way. That can happen in the other method, too.</summary>
    public static int FirstAfterTheEnd()
    {
        int[] row = Row();
        GC.Collect();
        GC.WaitForPendingFinalizers();
        return row[0];
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int[] Row() => new Lease().Row;

    public static int OfTheName(int x) => new OnlyHasTheName(x).Row.Length;
}

/// <summary>Code that the compiler of C# never writes. What .NET does with it counts all the same: other compilers write other code, and so do tools that change an assembly.</summary>
public sealed class HandWrittenCodeTests
{
    private const string Another = "a call that may be of another method";
    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static;
    private const MethodAttributes Replaceable = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig;
    private const TypeAttributes OnlyShared = TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract;
    private const TypeAttributes Interface = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract;

    /// <summary>C# writes <c>sealed</c> methods of an interface without a place that a class could fill. Where there is such a place, .NET lets every class fill it, whatever the interface says.</summary>
    [Theory]
    [InlineData(MethodAttributes.Final, default(TypeAttributes))]
    [InlineData(default(MethodAttributes), TypeAttributes.Sealed)]
    public void A_class_fills_the_place_of_a_virtual_method_that_an_interface_calls_the_last_one(MethodAttributes ofTheMethod, TypeAttributes ofTheInterface)
        => Check(module =>
        {
            TypeBuilder rates = module.DefineType("IRate", Interface | ofTheInterface);
            // A model speaks about an interface by its properties.
            MethodBuilder percent = rates.DefineMethod("get_Percent", Replaceable | MethodAttributes.Abstract | MethodAttributes.SpecialName, typeof(int), []);
            rates.DefineProperty("Percent", PropertyAttributes.None, typeof(int), []).SetGetMethod(percent);
            MethodBuilder off = Method(rates, "Off", Replaceable | ofTheMethod, typeof(int), [typeof(int)], OpCodes.Ldarg_1);
            MethodBuilder checks = Method(rates, "Check", Replaceable | ofTheMethod, typeof(void), [typeof(int)], (OpCodes.Newobj, typeof(ArgumentOutOfRangeException).GetConstructor([])!), OpCodes.Throw);
            rates.CreateType();
            TypeBuilder half = module.DefineType("Half", TypeAttributes.Public | TypeAttributes.Sealed);
            half.AddInterfaceImplementation(rates);
            half.DefineDefaultConstructor(MethodAttributes.Public);
            Method(half, "get_Percent", Replaceable | MethodAttributes.Final, typeof(int), [], (OpCodes.Ldc_I4, 50));
            Method(half, "Off", Replaceable | MethodAttributes.Final, typeof(int), [typeof(int)], OpCodes.Ldarg_1, OpCodes.Ldc_I4_2, OpCodes.Div);
            Method(half, "Check", Replaceable | MethodAttributes.Final, typeof(void), [typeof(int)]);
            half.CreateType();

            TypeBuilder user = module.DefineType("User", OnlyShared);
            Method(user, "Use", Shared, typeof(int), [rates, typeof(int)], OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Callvirt, off));
            // The text would be left out if the call behind it always failed.
            Method(user, "UseText", Shared, typeof(int), [rates, typeof(int)], (OpCodes.Call, typeof(CultureInfo).GetProperty("InvariantCulture")!.GetMethod!), (OpCodes.Ldstr, "{0}"),
                OpCodes.Ldarg_1, (OpCodes.Box, typeof(int)), (OpCodes.Call, typeof(string).GetMethod("Format", [typeof(IFormatProvider), typeof(string), typeof(object)])!), OpCodes.Pop, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Callvirt, checks), OpCodes.Ldarg_1);
            user.CreateType();
        }, (path, loaded) =>
        {
            object half = Activator.CreateInstance(loaded.GetType("Half")!)!;
            Assert.Equal((5, 10), (Run(loaded, "Use", half, 10), Run(loaded, "UseText", half, 10)));
            Assert.Equal(Another, Reason(path, "User.Use"));
            Assert.Equal("a reference that is not known", Reason(path, "User.UseText"));
        });

    /// <summary>A class can name its base class in the same file as if it were one of another file.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_class_that_names_its_base_class_by_the_long_name_is_derived_from_it(bool isLong)
        => Check(module =>
        {
            TypeBuilder other = Second(module).DefineType("Bill", TypeAttributes.NotPublic);
            ConstructorBuilder sameConstructor = other.DefineDefaultConstructor(MethodAttributes.Public);
            TypeBuilder bill = module.DefineType("Bill", TypeAttributes.NotPublic);
            ConstructorBuilder constructor = bill.DefineDefaultConstructor(MethodAttributes.Public);
            MethodBuilder tax = Method(bill, "Tax", Replaceable, typeof(int), [], OpCodes.Ldc_I4_1);
            bill.CreateType();
            TypeBuilder abroad = module.DefineType("Abroad", TypeAttributes.NotPublic | TypeAttributes.Sealed, isLong ? other : bill);
            ILGenerator code = abroad.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator();
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Call, isLong ? sameConstructor : constructor);
            code.Emit(OpCodes.Ret);
            Method(abroad, "Tax", Replaceable & ~MethodAttributes.NewSlot, typeof(int), [], OpCodes.Ldc_I4_2);
            abroad.CreateType();
            TypeBuilder user = module.DefineType("User", OnlyShared);
            Method(user, "Use", Shared, typeof(int), [bill], OpCodes.Ldarg_0, (OpCodes.Callvirt, tax));
            user.CreateType();
        }, (path, loaded) =>
        {
            Assert.Equal((1, 2), (Run(loaded, "Use", New("Bill")), Run(loaded, "Use", New("Abroad"))));
            using CodeLibrary library = CodeLibrary.Beside(path);
            var models = new CodeModels();
            models.AddWithCondition(Assert.Single(CodeModels.Find(library.Open(path), "User.Use")));
            Assert.Equal("Bill", MethodTranslator.NameOf(Assert.Single(models.Methods.Single(static m => m.Model.Method.Name == "Use").Model.ExactClasses)));

            object New(string type) => Activator.CreateInstance(loaded.GetType(type)!, nonPublic: true)!;
        });

    /// <summary>.NET makes no delegate of what has no code, and none where <c>constrained.</c> stands before a method of an object.</summary>
    [Theory]
    [InlineData("a method of an object, with the type", "a delegate for a method of an object that names a type")]
    [InlineData("an abstract method of an object", "a delegate for a method without code")]
    [InlineData("an abstract method of a type", "a delegate for a method without code")]
    [InlineData("a method of a type, with the type", null)]
    public void A_delegate_that_NET_does_not_make_is_not_modeled(string which, string? reason)
        => Check(module =>
        {
            TypeBuilder steps = module.DefineType("IStep", Interface);
            MethodBuilder ofAnObject = steps.DefineMethod("Go", Replaceable | MethodAttributes.Abstract, typeof(int), [typeof(int)]);
            MethodBuilder ofAType = steps.DefineMethod("Come", Shared | MethodAttributes.Virtual | MethodAttributes.Abstract, typeof(int), [typeof(int)]);
            steps.CreateType();
            TypeBuilder one = module.DefineType("One", TypeAttributes.Public | TypeAttributes.Sealed);
            one.AddInterfaceImplementation(steps);
            ConstructorBuilder made = one.DefineDefaultConstructor(MethodAttributes.Public);
            Method(one, "Go", Replaceable | MethodAttributes.Final, typeof(int), [typeof(int)], OpCodes.Ldarg_1);
            one.DefineMethodOverride(Method(one, "Come", Shared, typeof(int), [typeof(int)], OpCodes.Ldarg_0), ofAType);
            one.CreateType();

            object[] delegates = [which.Contains("of an object", StringComparison.Ordinal) ? (OpCodes.Newobj, made) : OpCodes.Ldnull,
                .. which.EndsWith("with the type", StringComparison.Ordinal) ? new object[] { (OpCodes.Constrained, one) } : [],
                (OpCodes.Ldftn, which.Contains("of an object", StringComparison.Ordinal) ? ofAnObject : ofAType), (OpCodes.Newobj, typeof(Func<int, int>).GetConstructors()[0])];
            TypeBuilder user = module.DefineType("User", OnlyShared);
            Method(user, "UseAtOnce", Shared, typeof(int), [typeof(int)], [.. delegates, OpCodes.Pop, OpCodes.Ldarg_0]);
            Holder("Straight", hasLoop: false);
            Holder("Round", hasLoop: true);
            user.CreateType();

            // What the static constructor of a class makes is looked at in two ways: one for code that goes straight on, and one for all other code.
            void Holder(string name, bool hasLoop)
            {
                TypeBuilder holder = module.DefineType(name, OnlyShared);
                FieldBuilder number = holder.DefineField("Number", typeof(int), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
                FieldBuilder kept = holder.DefineField("Kept", typeof(Func<int, int>), FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly);
                ILGenerator code = holder.DefineTypeInitializer().GetILGenerator();
                LocalBuilder left = code.DeclareLocal(typeof(int));
                Label again = code.DefineLabel();
                if (hasLoop)
                {
                    code.Emit(OpCodes.Ldc_I4_2);
                    code.Emit(OpCodes.Stloc, left);
                    code.MarkLabel(again);
                    Write(code, [(OpCodes.Ldloc, left), OpCodes.Ldc_I4_1, OpCodes.Sub, (OpCodes.Stloc, left), (OpCodes.Ldloc, left), (OpCodes.Brtrue, again)]);
                }
                Write(code, [.. delegates, (OpCodes.Stsfld, kept), (OpCodes.Ldc_I4, 42), (OpCodes.Stsfld, number), OpCodes.Ret]);
                holder.CreateType();
                Method(user, "Use" + name, Shared, typeof(int), [], (OpCodes.Ldsfld, number));
            }
        }, (path, loaded) =>
        {
            Assert.Equal(reason is null ? 7 : typeof(BadImageFormatException), Run(loaded, "UseAtOnce", 7));
            Assert.Equal(reason is null ? 42 : typeof(TypeInitializationException), Run(loaded, "UseRound"));
            Assert.Equal(reason is null ? 42 : typeof(TypeInitializationException), Run(loaded, "UseStraight"));
            foreach (string method in (string[])["User.UseAtOnce", "User.UseRound", "User.UseStraight"])
            {
                if (reason is null) Assert.NotEmpty(CompiledCodeTests.ModelsOf(path, method).Methods);
                else Assert.EndsWith(reason, Reason(path, method), StringComparison.Ordinal);
            }
        });

    /// <summary>What a static constructor does before it writes a field without a model is followed, too. Damaged code takes more there than there is.</summary>
    [Theory]
    [InlineData("nothing", null)]
    [InlineData("a value that is dropped", "a type with a static constructor")]
    [InlineData("a value that is there twice", "a type with a static constructor")]
    [InlineData("the length of an array", "a type with a static constructor")]
    [InlineData("an array and what goes into it", "a type with a static constructor")]
    [InlineData("what a method is given", "a type with a static constructor")]
    public void A_static_constructor_that_takes_more_than_there_is_is_refused(string missing, string? construct)
        => KeptDelegateTests.Check(construct, "42#32", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder kept = user.DefineField("s_kept", typeof(object), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            FieldBuilder number = user.DefineField("s_number", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            Write(user.DefineTypeInitializer().GetILGenerator(), [.. missing switch
            {
                "a value that is dropped" => new object[] { OpCodes.Pop, OpCodes.Ldnull, OpCodes.Ldnull },
                "a value that is there twice" => [OpCodes.Dup],
                "the length of an array" => [(OpCodes.Newarr, typeof(string)), OpCodes.Dup],
                "an array and what goes into it" => [OpCodes.Stelem_Ref, OpCodes.Ldnull, OpCodes.Ldnull, OpCodes.Ldnull, OpCodes.Ldnull],
                "what a method is given" => [(OpCodes.Call, typeof(string).GetMethod("Concat", [typeof(string), typeof(string)])!), OpCodes.Ldnull, OpCodes.Ldnull],
                _ => [(OpCodes.Newobj, typeof(object).GetConstructor([])!)],
            }, (OpCodes.Stsfld, kept), (OpCodes.Ldc_I4, 42), (OpCodes.Stsfld, number), OpCodes.Ret]);
            Write(KeptDelegateTests.Method(user, "Use", out _), [(OpCodes.Ldsfld, number), OpCodes.Ret]);
            return [user];
        }, runs: construct is null ? true : null);

    [Fact]
    public void A_type_before_an_instruction_that_takes_none_is_refused()
        => Check(static module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            Method(user, "Use", Shared, typeof(int), [typeof(int)], (OpCodes.Constrained, typeof(int)), OpCodes.Ldarg_0);
            user.CreateType();
        }, static (path, loaded) =>
        {
            Assert.Equal(typeof(InvalidProgramException), Run(loaded, "Use", 3));
            Assert.Equal(CilStack.NothingTakesType, Reason(path, "User.Use"));
        });

    /// <summary>Another prefix can stand between the type and the call.</summary>
    [Fact]
    public void The_type_of_a_call_is_found_before_other_prefixes()
    {
        CilInstruction[] code = [.. new[] { ILOpCode.Constrained, ILOpCode.Tail, ILOpCode.Call, ILOpCode.Constrained, ILOpCode.Callvirt, ILOpCode.Call }.Select(static (o, i) => new CilInstruction(i, i + 1, o, i, []))];
        Assert.Equal(["0", "3", "none"], ((int[])[2, 4, 5]).Select(i => CilStack.TypeBefore(code, i)?.Offset.ToString(CultureInfo.InvariantCulture) ?? "none"));
    }

    /// <summary>The runtime calls a finalizer while the method goes on, or later, and it can write to all that the object has. Here it is the array that the method reads.</summary>
    [Fact]
    public void An_object_with_a_finalizer_has_no_model()
    {
        Assert.Equal((3, 9), (Leases.OfTheName(3), Leases.FirstAfterTheEnd()));
        Assert.Equal("an object with a finalizer", Assert.Throws<NotModeledException>(static () => ModelsOf(nameof(Leases.First))).Construct);
        // The method that the runtime calls is known by its place and not by its name.
        Assert.NotEmpty(ModelsOf(nameof(Leases.OfTheName)).Methods);

        static CodeModels ModelsOf(string name) => CompiledCodeTests.ModelsOf(typeof(Leases).Assembly.Location, $"{typeof(Leases).FullName}.{name}");
    }

    /// <summary>A type can say of a method with any name that it stands for one of an interface. A test that calls the one of the interface runs it.</summary>
    [Fact]
    public void An_old_test_reaches_a_method_whose_name_is_not_that_of_its_place()
    {
        string folder = Directory.CreateTempSubdirectory().FullName;
        var context = LoadedCopies.New("old test");
        try
        {
            var project = new PersistedAssemblyBuilder(new AssemblyName("Project"), typeof(object).Assembly);
            ModuleBuilder module = project.DefineDynamicModule("Project");
            TypeBuilder finds = module.DefineType("IFind", Interface);
            MethodBuilder find = finds.DefineMethod("Find", Shared | MethodAttributes.Virtual | MethodAttributes.Abstract, typeof(int), [typeof(int)]);
            MethodBuilder off = Method(finds, "Off", Replaceable | MethodAttributes.Final, typeof(int), [typeof(int)], OpCodes.Ldarg_1);
            finds.CreateType();
            TypeBuilder plain = Finds("Plain", "Find"), renamed = Finds("Renamed", "Helper");
            project.Save(Path.Combine(folder, "Project.dll"));

            var tests = new PersistedAssemblyBuilder(new AssemblyName("Tests"), typeof(object).Assembly);
            TypeBuilder user = tests.DefineDynamicModule("Tests").DefineType("User", OnlyShared);
            Method(user, "Use", Shared, typeof(int), [], OpCodes.Ldc_I4_3, (OpCodes.Constrained, plain), (OpCodes.Call, find), (OpCodes.Constrained, renamed), (OpCodes.Call, find));
            Method(user, "UseObject", Shared, typeof(int), [], (OpCodes.Newobj, plain.GetConstructor([])!), OpCodes.Ldc_I4_3, (OpCodes.Callvirt, off));
            user.CreateType();
            string path = Path.Combine(folder, "Tests.dll");
            tests.Save(path);

            CompiledCodeSupport.LoadCopy(context, Path.Combine(folder, "Project.dll"));
            Assembly loaded = CompiledCodeSupport.LoadCopy(context, path);
            Assert.Equal((6, 5), (Run(loaded, "Use"), Run(loaded, "UseObject")));
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly own = library.Open(path);
            Assert.Equal(["Plain.Find(int)", "Renamed.Helper(int)"], UsesOf("Use"));
            Assert.Equal(["IFind.Off(int)", "Plain.Off(int)", "Plain.new()"], UsesOf("UseObject"));

            IEnumerable<string> UsesOf(string test) => ReplacedTest.Read(own, own.Metadata.MethodDefinitions.Where(m => own.Metadata.StringComparer.Equals(own.Metadata.GetMethodDefinition(m).Name, test)), [],
                static name => name == "Project", []).Select(static u => u.Text).Order(StringComparer.Ordinal);

            TypeBuilder Finds(string type, string name)
            {
                TypeBuilder made = module.DefineType(type, TypeAttributes.Public | TypeAttributes.Sealed);
                made.AddInterfaceImplementation(finds);
                made.DefineDefaultConstructor(MethodAttributes.Public);
                made.DefineMethodOverride(Method(made, name, Shared, typeof(int), [typeof(int)], [OpCodes.Ldarg_0, .. type == "Plain" ? Array.Empty<object>() : [OpCodes.Ldc_I4_2, OpCodes.Mul]]), find);
                Method(made, "Off", Replaceable | MethodAttributes.Final, typeof(int), [typeof(int)], OpCodes.Ldc_I4_5);
                made.CreateType();
                return made;
            }
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>To write down by which name the method of a claim can be asked for, those of the same name are read, also in the assembly of the test. One of them can have a type that no model knows.</summary>
    [Fact]
    public void A_claim_about_a_method_with_a_namesake_that_nobody_can_read_gets_a_refusal()
    {
        string folder = Directory.CreateTempSubdirectory().FullName;
        try
        {
            var project = new PersistedAssemblyBuilder(new AssemblyName("Project"), typeof(object).Assembly);
            TypeBuilder steps = project.DefineDynamicModule("Project").DefineType("Steps", OnlyShared | TypeAttributes.Public);
            MethodBuilder next = Method(steps, "Next", Shared, typeof(int), [typeof(int)], OpCodes.Ldarg_0, OpCodes.Ldc_I4_1, OpCodes.Add);
            steps.CreateType();
            project.Save(Path.Combine(folder, "Project.dll"));

            var tests = new PersistedAssemblyBuilder(new AssemblyName("Tests"), typeof(object).Assembly);
            ModuleBuilder module = tests.DefineDynamicModule("Tests");
            TypeBuilder assert = module.DefineType("Assert", OnlyShared), namesake = module.DefineType("Steps", OnlyShared), user = module.DefineType("User", OnlyShared);
            MethodBuilder isTrue = Method(assert, "True", Shared, typeof(void), [typeof(bool)], OpCodes.Nop);
            Method(namesake, "Next", Shared, typeof(int), [assert.MakeArrayType(33)], OpCodes.Ldc_I4_1);
            Method(user, "Use", Shared, typeof(void), [typeof(int)], OpCodes.Ldarg_0, (OpCodes.Call, next), OpCodes.Ldarg_0, OpCodes.Ldc_I4_1, OpCodes.Add, OpCodes.Ceq, (OpCodes.Call, isTrue));
            foreach (TypeBuilder type in (TypeBuilder[])[assert, namesake, user]) type.CreateType();
            string path = Path.Combine(folder, "Tests.dll");
            tests.Save(path);

            var text = new StringWriter();
            int exit = ConsoleOfTest.Run(() => ProposeCommand.Run([path, "User.Use", "--out", Path.Combine(folder, "Proofs")], static (_, run) => run()), text, both: true);
            Assert.Equal((CheckExport.ExitRefused, true), (exit, text.ToString().Contains("No model for an array with more than 32 dimensions.", StringComparison.Ordinal)));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>
    /// Visual Basic lets a method read a variable that it has not written, and C# does not. .NET made it empty, which is null for an array and not for a
    /// <c>Memory</c> or a span.
    /// </summary>
    [Theory]
    [InlineData(typeof(Memory<int>))]
    [InlineData(typeof(ReadOnlyMemory<char>))]
    [InlineData(typeof(ReadOnlySpan<int>))]
    [InlineData(typeof(int[]))]
    public void A_variable_that_was_never_written_is_null_only_if_it_can_be(Type type)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            MethodBuilder left = user.DefineMethod("Left", Shared, type, []);
            ILGenerator code = left.GetILGenerator();
            code.DeclareLocal(type);
            code.Emit(OpCodes.Ldloc_0);
            code.Emit(OpCodes.Ret);
            user.CreateType();
        }, (path, loaded) =>
        {
            if (type.IsArray)
            {
                Assert.Null(Run(loaded, "Left"));
                Assert.Contains("Option", CompiledCodeTests.ModelsOf(path, "User.Left").Write(), StringComparison.Ordinal);
                return;
            }
            if (!type.IsByRefLike) Assert.Equal(0, type.GetProperty("Length")!.GetValue(Run(loaded, "Left")));
            Assert.Equal("a variable that is read before it is written", Reason(path, "User.Left"));
        });

    /// <summary>No compiler writes <c>null</c> for a struct. .NET takes what lies there for one, and may end the whole program.</summary>
    [Theory]
    [InlineData(typeof(Memory<int>))]
    [InlineData(typeof(ReadOnlySpan<int>))]
    [InlineData(typeof(int[]))]
    public void Null_is_given_back_only_where_the_type_has_it(Type type)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            ILGenerator code = user.DefineMethod("None", Shared, type, []).GetILGenerator();
            code.Emit(OpCodes.Ldnull);
            code.Emit(OpCodes.Ret);
            user.CreateType();
        }, (path, _) =>
        {
            if (type.IsArray) Assert.Contains("Option.none", CompiledCodeTests.ModelsOf(path, "User.None").Write(), StringComparison.Ordinal);
            else Assert.Equal("a value of another type than its variable", Reason(path, "User.None"));
        });

    /// <summary>
    /// A struct in a local variable is filled field by field. .NET clears the variable before, or with the mark of <c>SkipLocalsInit</c> it does not: then the struct begins with anything, and the code may load only what it has
    /// written. The names of the methods say what they load.
    /// </summary>
    [Fact]
    public void A_struct_that_NET_does_not_clear_has_to_be_written_first()
        => Check(static module =>
        {
            TypeBuilder pair = module.DefineType("Pair", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
            FieldBuilder x = pair.DefineField("X", typeof(int), FieldAttributes.Public), y = pair.DefineField("Y", typeof(int), FieldAttributes.Public);
            pair.CreateType();
            foreach (bool isCleared in (bool[])[true, false])
            {
                TypeBuilder user = module.DefineType(isCleared ? "Cleared" : "User", OnlyShared);
                Uses("What_was_written", pair, static (_, s, x, y) => [.. Put(s, x), .. Put(s, y), (OpCodes.Ldloc, s)]);
                Uses("What_was_written_in_another_order", pair, static (_, s, x, y) => [.. Put(s, y), .. Put(s, x), .. Put(s, y), (OpCodes.Ldloc, s)]);
                Uses("One_field_of_the_whole", typeof(int), static (_, s, x, y) => [.. Put(s, x), (OpCodes.Ldloc, s), (OpCodes.Ldfld, x)]);
                Uses("One_field_at_its_place", typeof(int), static (_, s, x, y) => [.. Put(s, x), (OpCodes.Ldloca, s), (OpCodes.Ldfld, x)]);
                Uses("Zeros_that_the_code_writes", pair, static (_, s, x, y) => [(OpCodes.Ldloca, s), (OpCodes.Initobj, s.LocalType), .. Put(s, x), (OpCodes.Ldloc, s)]);

                Uses("Half_a_struct", pair, static (_, s, x, y) => [.. Put(s, x), (OpCodes.Ldloc, s)]);
                Uses("Half_a_struct_by_one_way", pair, static (code, s, x, y) =>
                {
                    Label end = code.DefineLabel();
                    Write(code, [.. Put(s, x), OpCodes.Ldarg_0, (OpCodes.Brfalse, end), .. Put(s, y)]);
                    code.MarkLabel(end);
                    return [(OpCodes.Ldloc, s)];
                });
                Uses("The_other_field", typeof(int), static (_, s, x, y) => [.. Put(s, x), (OpCodes.Ldloc, s), (OpCodes.Ldfld, y)]);
                Uses("A_field_that_is_dropped", typeof(int), static (_, s, x, y) => [.. Put(s, y), (OpCodes.Ldloca, s), (OpCodes.Ldfld, x), OpCodes.Pop, OpCodes.Ldarg_0]);
                Uses("A_field_beside_itself", typeof(int), static (_, s, x, y) => [.. Put(s, y), (OpCodes.Ldloca, s), (OpCodes.Ldfld, x), OpCodes.Dup, OpCodes.Xor]);
                Uses("A_field_before_it_is_written", typeof(int), static (_, s, x, y) => [(OpCodes.Ldloca, s), (OpCodes.Ldfld, x), .. Put(s, x), .. Put(s, y)]);
                Uses("A_field_that_the_round_before_has_written", typeof(int), static (code, s, x, y) =>
                {
                    LocalBuilder left = code.DeclareLocal(typeof(int)), sum = code.DeclareLocal(typeof(int));
                    Label again = code.DefineLabel();
                    Write(code, [OpCodes.Ldc_I4_0, (OpCodes.Stloc, sum), OpCodes.Ldc_I4_3, (OpCodes.Stloc, left)]);
                    code.MarkLabel(again);
                    return [(OpCodes.Ldloc, sum), (OpCodes.Ldloca, s), (OpCodes.Ldfld, x), OpCodes.Add, (OpCodes.Stloc, sum), .. Put(s, x),
                        (OpCodes.Ldloc, left), OpCodes.Ldc_I4_1, OpCodes.Sub, OpCodes.Dup, (OpCodes.Stloc, left), (OpCodes.Brtrue, again), (OpCodes.Ldloc, sum)];
                });
                user.CreateType();

                void Uses(string name, Type gives, Func<ILGenerator, LocalBuilder, FieldInfo, FieldInfo, object[]> code)
                {
                    MethodBuilder method = user.DefineMethod(name, Shared, gives, [typeof(int)]);
                    method.InitLocals = isCleared;
                    ILGenerator il = method.GetILGenerator();
                    Write(il, [.. code(il, il.DeclareLocal(pair), x, y), OpCodes.Ret]);
                }
            }

            static object[] Put(LocalBuilder s, FieldInfo field) => [(OpCodes.Ldloca, s), OpCodes.Ldarg_0, (OpCodes.Stfld, field)];
        }, static (path, loaded) =>
        {
            string[] known = ["One_field_at_its_place", "One_field_of_the_whole", "What_was_written", "What_was_written_in_another_order", "Zeros_that_the_code_writes"];
            string[] unknown = ["A_field_before_it_is_written", "A_field_beside_itself", "A_field_that_is_dropped", "A_field_that_the_round_before_has_written", "Half_a_struct", "Half_a_struct_by_one_way", "The_other_field"];
            // .NET runs each method beside its model.
            string[][] found = [.. FieldByFieldTests.Found(path, "").Select(static line => line.Split('\t')).Where(static line => line[0] != "Refused")];
            Assert.All(found, static line => Assert.Equal("Same", line[0]));
            Assert.Equal([.. known.Concat(unknown).Select(static m => $"Cleared.{m}(int)").Order(StringComparer.Ordinal), .. known.Select(static m => $"User.{m}(int)")], found.Select(static line => line[1].Split(' ')[1]).Order(StringComparer.Ordinal));
            Assert.All(unknown, method => Assert.Equal("a variable that is read before it is written", Reason(path, "User." + method)));
        }, isLoadedFrom: true);

    /// <summary>
    /// What was there before need not even be a value of its type: a <c>bool</c> can be neither true nor false, and a date can have an offset that ends the process of whoever prints it. A method that asks a <c>bool</c> for both
    /// has a model that does not mention it, and of a text nobody says what is in it. So nothing of the struct is left in the model of the caller. The call reads it all the same.
    /// </summary>
    [Fact]
    public void A_call_that_reads_what_was_not_written_is_refused()
        => Check(static module =>
        {
            TypeBuilder mark = module.DefineType("Mark", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
            FieldBuilder flag = mark.DefineField("Flag", typeof(bool), FieldAttributes.Public), number = mark.DefineField("Number", typeof(int), FieldAttributes.Public);
            object[] ofThis = [OpCodes.Ldarg_0, (OpCodes.Ldfld, flag)];
            MethodBuilder check = mark.DefineMethod("get_Check", MethodAttributes.Public, typeof(int), []), set = mark.DefineMethod("set_All", MethodAttributes.Public, typeof(void), [typeof(int)]);
            Write(check.GetILGenerator(), [.. IsOneOrZero(check.GetILGenerator(), ofThis), OpCodes.Ret]);
            Write(set.GetILGenerator(), [OpCodes.Ldarg_0, .. IsOneOrZero(set.GetILGenerator(), ofThis), (OpCodes.Stfld, number), OpCodes.Ldarg_0, OpCodes.Ldc_I4_0, (OpCodes.Stfld, flag), OpCodes.Ret]);
            MethodBuilder setNumber = Setter("set_Number", number), setFlag = Setter("set_Flag", flag), getNumber = Getter(mark, "get_Number", number), getFlag = Getter(mark, "get_Flag", flag);
            ConstructorBuilder writes = mark.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int), typeof(int)]);
            Write(writes.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, number), OpCodes.Ldarg_0, OpCodes.Ldarg_2, OpCodes.Ldc_I4_0, OpCodes.Cgt, (OpCodes.Stfld, flag), OpCodes.Ret]);
            // It writes both fields, and before that it reads one.
            ConstructorBuilder reads = mark.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            Write(reads.GetILGenerator(), [OpCodes.Ldarg_0, .. IsOneOrZero(reads.GetILGenerator(), ofThis), OpCodes.Ldarg_1, OpCodes.Add, (OpCodes.Stfld, number), OpCodes.Ldarg_0, OpCodes.Ldc_I4_0, (OpCodes.Stfld, flag), OpCodes.Ret]);
            mark.CreateType();

            TypeBuilder named = module.DefineType("Named", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
            FieldBuilder text = named.DefineField("Text", typeof(string), FieldAttributes.Public), size = named.DefineField("Size", typeof(int), FieldAttributes.Public);
            ConstructorBuilder name = named.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(string), typeof(int)]);
            Write(name.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, text), OpCodes.Ldarg_0, OpCodes.Ldarg_2, (OpCodes.Stfld, size), OpCodes.Ret]);
            MethodBuilder getText = Getter(named, "get_Text", text);
            named.CreateType();

            TypeBuilder helpers = module.DefineType("Helpers", OnlyShared);
            object[] ofArgument = [OpCodes.Ldarg_0, (OpCodes.Ldfld, flag)];
            MethodBuilder textOf = Either("TextOf", typeof(string), [OpCodes.Ldarg_0, (OpCodes.Ldflda, number), (OpCodes.Call, typeof(int).GetMethod("ToString", [])!), OpCodes.Ret], [(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor([])!), OpCodes.Throw]);
            MethodBuilder problemOf = Either("ProblemOf", typeof(Exception), [(OpCodes.Newobj, typeof(ArgumentException).GetConstructor([])!), OpCodes.Ret], [(OpCodes.Newobj, typeof(InvalidOperationException).GetConstructor([])!), OpCodes.Ret]);
            MethodBuilder ofValue = helpers.DefineMethod("OfValue", Shared, typeof(int), [mark]);
            Write(ofValue.GetILGenerator(), [.. IsOneOrZero(ofValue.GetILGenerator(), ofArgument), OpCodes.Ret]);
            helpers.CreateType();

            foreach (string where in (string[])["Cleared", "User", "Out"])
            {
                TypeBuilder user = module.DefineType(where, OnlyShared);
                Uses("The_whole_by_a_constructor", mark, (_, at) => [.. at, OpCodes.Ldarg_0, OpCodes.Ldarg_0, (OpCodes.Call, writes), .. at, (OpCodes.Ldfld, number)]);
                Uses("The_whole_with_a_text", named, (_, at) => [.. at, (OpCodes.Ldstr, "ok"), OpCodes.Ldarg_0, (OpCodes.Call, name), .. at, (OpCodes.Ldfld, size)]);

                Uses("The_whole_by_its_setters", mark, (_, at) => [.. at, OpCodes.Ldarg_0, (OpCodes.Call, setNumber), .. at, OpCodes.Ldc_I4_1, (OpCodes.Call, setFlag), .. at, (OpCodes.Ldobj, mark), (OpCodes.Call, ofValue)]);
                Uses("Getter_of_what_was_written", mark, (_, at) => [.. at, OpCodes.Ldarg_0, (OpCodes.Call, setNumber), .. at, .. at, (OpCodes.Call, getNumber), OpCodes.Ldc_I4_0, OpCodes.Cgt, (OpCodes.Call, setFlag), .. at, (OpCodes.Call, getNumber)]);

                Uses("Half_by_a_setter", mark, (_, at) => [.. at, OpCodes.Ldarg_0, (OpCodes.Call, setNumber), .. at, (OpCodes.Ldobj, mark), (OpCodes.Call, ofValue), .. Clear(at, mark)]);
                Uses("Setter_of_what_was_there", mark, (_, at) => [.. at, .. at, (OpCodes.Ldfld, flag), (OpCodes.Call, setFlag), .. at, OpCodes.Ldarg_0, (OpCodes.Call, setNumber), .. at, (OpCodes.Ldfld, number)]);
                Uses("A_constructor_that_reads", mark, (_, at) => [.. at, OpCodes.Ldarg_0, (OpCodes.Call, reads), .. at, (OpCodes.Ldfld, number)]);
                Uses("Getter_of_the_other_field", mark, (_, at) => [.. at, OpCodes.Ldarg_0, (OpCodes.Call, setNumber), .. at, (OpCodes.Call, getFlag), .. Clear(at, mark)]);
                Uses("Getter_that_is_dropped", mark, (_, at) => [.. at, (OpCodes.Call, getFlag), OpCodes.Pop, .. Clear(at, mark), OpCodes.Ldarg_0]);
                Uses("Getter_of_a_text", named, (_, at) => [.. at, (OpCodes.Call, getText), OpCodes.Pop, .. Clear(at, named), OpCodes.Ldarg_0]);
                Uses("Getter", mark, (_, at) => [.. at, (OpCodes.Call, check), .. Clear(at, mark)]);
                Uses("Setter", mark, (_, at) => [.. at, OpCodes.Ldarg_0, (OpCodes.Call, set), .. at, (OpCodes.Ldfld, number)]);
                Uses("Value", mark, (_, at) => [.. at, (OpCodes.Ldobj, mark), (OpCodes.Call, ofValue), .. Clear(at, mark)]);
                Uses("Text", mark, (_, at) => [.. at, (OpCodes.Call, textOf), OpCodes.Pop, .. Clear(at, mark), OpCodes.Ldarg_0]);
                Uses("Problem", mark, (_, at) => [.. at, (OpCodes.Call, problemOf), OpCodes.Throw]);
                Uses("Problem_in_a_filter", mark, (code, at) =>
                {
                    LocalBuilder gives = code.DeclareLocal(typeof(int));
                    code.BeginExceptionBlock();
                    Write(code, [(OpCodes.Ldc_I4, 100), OpCodes.Ldarg_0, OpCodes.Div, (OpCodes.Stloc, gives)]);
                    code.BeginExceptFilterBlock();
                    Write(code, [OpCodes.Pop, .. at, (OpCodes.Call, check), OpCodes.Ldc_I4_1, OpCodes.Ceq]);
                    code.BeginCatchBlock(null!);
                    Write(code, [OpCodes.Pop, OpCodes.Ldc_I4_7, (OpCodes.Stloc, gives)]);
                    code.EndExceptionBlock();
                    return [.. Clear(at, mark), (OpCodes.Ldloc, gives)];
                });
                Uses("Number_as_text", typeof(int), (_, at) => [.. at, (OpCodes.Call, typeof(int).GetMethod("ToString", [])!), OpCodes.Pop, .. Clear(at, typeof(int)), OpCodes.Ldarg_0]);
                Uses("Decimal_as_text", typeof(decimal), (_, at) => [.. at, (OpCodes.Call, typeof(decimal).GetMethod("ToString", [])!), OpCodes.Pop, .. Clear(at, typeof(decimal)), OpCodes.Ldarg_0]);
                Uses("Enum_as_text", typeof(DayOfWeek), (_, at) => [.. at, (OpCodes.Constrained, typeof(DayOfWeek)), (OpCodes.Callvirt, typeof(object).GetMethod("ToString", [])!), OpCodes.Pop, .. Clear(at, typeof(DayOfWeek)), OpCodes.Ldarg_0]);
                Uses("Date_as_text", typeof(DateTimeOffset), (_, at) => [(OpCodes.Call, typeof(CultureInfo).GetProperty("InvariantCulture")!.GetMethod!), (OpCodes.Ldstr, "{0}"), .. at, (OpCodes.Ldobj, typeof(DateTimeOffset)),
                    (OpCodes.Box, typeof(DateTimeOffset)), (OpCodes.Call, typeof(string).GetMethod("Format", [typeof(IFormatProvider), typeof(string), typeof(object)])!), (OpCodes.Newobj, typeof(ArgumentException).GetConstructor([typeof(string)])!), OpCodes.Throw]);
                Uses("Object_of_it", typeof(int?), (_, at) => [.. at, (OpCodes.Ldobj, typeof(int?)), (OpCodes.Box, typeof(int?)), OpCodes.Pop, .. Clear(at, typeof(int?)), OpCodes.Ldarg_0]);
                user.CreateType();

                void Uses(string name, Type type, Func<ILGenerator, object[], object[]> code)
                {
                    MethodBuilder method = user.DefineMethod(name, Shared, typeof(int), where == "Out" ? [typeof(int), type.MakeByRefType()] : [typeof(int)]);
                    if (where == "Out") method.DefineParameter(2, ParameterAttributes.Out, "result");
                    method.InitLocals = where != "User";
                    ILGenerator il = method.GetILGenerator();
                    object[] given = code(il, where == "Out" ? [OpCodes.Ldarg_1] : [(OpCodes.Ldloca, il.DeclareLocal(type))]);
                    Write(il, given is [.., OpCode last] && last == OpCodes.Throw ? given : [.. given, OpCodes.Ret]);
                }
            }

            // At the end each `out` parameter has a value.
            static object[] Clear(object[] at, Type type) => [.. at, (OpCodes.Initobj, type)];

            // 1 for a bool, and 2 for what is none.
            static object[] IsOneOrZero(ILGenerator code, object[] load)
            {
                Label one = code.DefineLabel(), end = code.DefineLabel();
                return [.. load, OpCodes.Ldc_I4_1, (OpCodes.Beq, one), .. load, OpCodes.Ldc_I4_0, (OpCodes.Beq, one), OpCodes.Ldc_I4_2, (OpCodes.Br, end), one, OpCodes.Ldc_I4_1, end];
            }

            // As the compiler makes them for `{ get; set; }`. The first reads nothing of the struct, and the second only its field.
            MethodBuilder Setter(string name, FieldBuilder field)
            {
                MethodBuilder setter = mark.DefineMethod(name, MethodAttributes.Public, typeof(void), [field.FieldType]);
                Write(setter.GetILGenerator(), [OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, field), OpCodes.Ret]);
                return setter;
            }

            static MethodBuilder Getter(TypeBuilder type, string name, FieldBuilder field)
            {
                MethodBuilder getter = type.DefineMethod(name, MethodAttributes.Public, field.FieldType, []);
                Write(getter.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Ldfld, field), OpCodes.Ret]);
                return getter;
            }

            MethodBuilder Either(string name, Type gives, object[] forABool, object[] forNone)
            {
                MethodBuilder method = helpers.DefineMethod(name, Shared, gives, [mark.MakeByRefType()]);
                ILGenerator il = method.GetILGenerator();
                Label isBool = il.DefineLabel();
                Write(il, [.. IsOneOrZero(il, ofArgument), OpCodes.Ldc_I4_1, (OpCodes.Beq, isBool), .. forNone, isBool, .. forABool]);
                return method;
            }
        }, static (path, loaded) =>
        {
            string[] known = ["Getter_of_what_was_written", "The_whole_by_a_constructor", "The_whole_by_its_setters", "The_whole_with_a_text"], never = ["A_constructor_that_reads"];
            string[] unknown = ["Date_as_text", "Decimal_as_text", "Enum_as_text", "Getter", "Getter_of_a_text", "Getter_of_the_other_field", "Getter_that_is_dropped", "Half_by_a_setter", "Number_as_text", "Object_of_it", "Problem", "Problem_in_a_filter", "Setter", "Setter_of_what_was_there", "Text", "Value"];
            // This comes first: when .NET runs one of these, the process can end.
            Assert.All(unknown.Concat(never), method => Assert.All((string[])["User.", "Out."], type => Assert.Equal("a variable that is read before it is written", Reason(path, type + method))));
            Assert.All(never, method => Assert.Equal("a variable that is read before it is written", Reason(path, "Cleared." + method)));
            string[][] found = [.. FieldByFieldTests.Found(path, "").Select(static line => line.Split('\t')).Where(static line => line[0] != "Refused")];
            Assert.All(found, static line => Assert.Equal("Same", line[0]));
            Assert.Equal([.. known.Concat(unknown).Select(static m => "Cleared." + m).Concat(known.SelectMany(static m => (string[])["Out." + m, "User." + m])).Order(StringComparer.Ordinal)],
                found.Select(static line => line[1].Split(' ')[1].Split('(')[0]).Where(static m => m.Split('.')[0] is "Cleared" or "User" or "Out").Order(StringComparer.Ordinal));
        }, isLoadedFrom: true);

    /// <summary>A module with the name of the one that is written. What stands in it is found by the name that is meant for other assemblies.</summary>
    private static ModuleBuilder Second(ModuleBuilder module) => new PersistedAssemblyBuilder(new AssemblyName(module.Assembly.GetName().Name!), typeof(object).Assembly).DefineDynamicModule("Written");

    /// <summary>.NET takes the bytes of the array for numbers of the type in the call, and puts these in order.</summary>
    [Theory]
    [InlineData(typeof(int), typeof(short), false)]
    [InlineData(typeof(int), typeof(short), true)]
    [InlineData(typeof(bool), typeof(byte), false)]
    [InlineData(typeof(bool), typeof(byte), true)]
    [InlineData(typeof(double), typeof(long), false)]
    [InlineData(typeof(long), typeof(double), true)]
    public void An_array_that_is_sorted_as_one_of_another_type_is_refused(Type elements, Type sorted, bool isOfSpan)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            Type all = typeof(Span<>).MakeGenericType(elements);
            Method(user, "Use", Shared, typeof(void), [elements.MakeArrayType()], isOfSpan
                ? [OpCodes.Ldarg_0, (OpCodes.Call, all.GetMethod("op_Implicit", [elements.MakeArrayType()])!), (OpCodes.Call, SortOf(typeof(MemoryExtensions)))]
                : [OpCodes.Ldarg_0, (OpCodes.Call, SortOf(typeof(Array)))]);
            user.CreateType();

            MethodInfo SortOf(Type type) => type.GetMethods().Single(static m => m.Name == "Sort" && m.GetGenericArguments().Length == 1 && m.GetParameters().Length == 1).MakeGenericMethod(sorted);
        }, (path, loaded) =>
        {
            Assert.Equal("a value of another type than its variable", Reason(path, "User.Use"));
            if (elements != typeof(int) || isOfSpan) return;
            int[] given = [2, 1, 4, 3];
            loaded.GetType("User")!.GetMethod("Use")!.Invoke(null, [given]);
            // The first four of the eight halves.
            Assert.Equal([0, 0x20001, 4, 3], given);
        });

    /// <summary>The types with methods that the translator knows by their names.</summary>
    private static readonly Type[] Known =
    [
        typeof(string), typeof(char), typeof(object), typeof(Array), typeof(Math), typeof(decimal), typeof(DateTime), typeof(TimeSpan), typeof(Enum), typeof(Type), typeof(Path), typeof(StringComparer), typeof(MemoryExtensions),
        typeof(Enumerable), typeof(BitOperations), typeof(BigInteger), typeof(BinaryPrimitives), typeof(Ascii), typeof(RuntimeHelpers), typeof(ArgumentNullException), typeof(ArgumentOutOfRangeException), typeof(CultureInfo),
        typeof(DefaultInterpolatedStringHandler), typeof(int), typeof(double), typeof(Int128), typeof(int?), typeof(Span<char>), typeof(ReadOnlySpan<char>), typeof(Memory<int>), typeof(List<string>), typeof(Dictionary<string, int>),
        typeof(HashSet<string>), typeof(IEnumerable<int>), typeof(IEnumerator), typeof(IComparer<string>), typeof(Comparer<string>), typeof(EqualityComparer<string>), typeof(Func<string, int>),
    ];

    /// <summary>A call for which too little is on the stack is no code that .NET runs. Whoever reads a file has to say so for every method, before he looks at what it is given.</summary>
    [Fact]
    public void A_call_without_all_that_it_takes_is_refused()
    {
        const int Parts = 4;
        var calls = new List<string>();
        Check(module =>
        {
            TypeBuilder[] users = [.. Enumerable.Range(0, Parts).Select(i => module.DefineType($"User{i}", OnlyShared))];
            // Of several that differ in the types of what they take only, one is enough.
            foreach (MethodBase method in Known.SelectMany(static t => t.GetMethods().Cast<MethodBase>().Concat(t.GetConstructors())).DistinctBy(static m => (m.DeclaringType, m.Name, m.GetParameters().Length)).Select(Closed).OfType<MethodBase>())
            {
                Type owner = method.DeclaringType!;
                Type[] takes = [.. method.IsStatic || method.IsConstructor ? [] : (Type[])[owner.IsValueType ? owner.MakeByRefType() : owner], .. method.GetParameters().Select(static p => p.ParameterType)];
                object call = method is ConstructorInfo made ? (OpCodes.Newobj, made) : (method.IsVirtual && !owner.IsValueType ? OpCodes.Callvirt : OpCodes.Call, (MethodInfo)method);
                bool gives = method is not MethodInfo { ReturnType: var type } || type != typeof(void);
                // Nothing is there, or only the last value is missing.
                foreach (int there in new[] { 0, takes.Length - 1 }.Where(n => n >= 0 && n < takes.Length).Distinct())
                {
                    Method(users[calls.Count % Parts], $"Call{calls.Count}", Shared, typeof(void), takes[..there], [.. Enumerable.Range(0, there).Select(static i => (object)(OpCodes.Ldarg, i)), call, .. gives ? [OpCodes.Pop] : (object[])[]]);
                    calls.Add($"{owner}: {method} with {there}");
                }
            }
            foreach (TypeBuilder user in users) user.CreateType();
        }, (path, loaded) =>
        {
            var wrong = new ConcurrentBag<string>();
            Parallel.For(0, Parts, part =>
            {
                using CodeLibrary library = CodeLibrary.Beside(path);
                foreach (CilMethod method in CodeModels.Find(library.Open(path), $"User{part}"))
                {
                    string ends = "a model";
                    try
                    {
                        _ = new CodeModels().Add(method);
                    }
                    catch (NotModeledException)
                    {
                        continue;
                    }
                    catch (Exception problem)
                    {
                        ends = problem.GetType().Name;
                    }
                    wrong.Add($"{calls[int.Parse(method.Name.AsSpan(4), CultureInfo.InvariantCulture)]}: {ends}");
                }
            });
            Assert.True(calls.Count > 1000, $"only {calls.Count} calls");
            Assert.True(wrong.IsEmpty, string.Join('\n', wrong.Order(StringComparer.Ordinal)));
        });

        static MethodBase? Closed(MethodBase method)
        {
            if (!method.IsGenericMethodDefinition) return method;
            foreach (Type type in (Type[])[typeof(int), typeof(string), typeof(char)])
            {
                try
                {
                    return ((MethodInfo)method).MakeGenericMethod([.. method.GetGenericArguments().Select(_ => type)]);
                }
                catch (ArgumentException)
                {
                    // It asks for another type.
                }
            }
            return null;
        }
    }

    /// <summary>
    /// The compiler makes a number small enough for its type before anybody takes it, and CIL can hand over 256 for a <c>byte</c>. A method that is called finds the lower bits of it. The model has to say the same, also of a
    /// method of .NET that has a model of its own, or there is none.
    /// </summary>
    [Theory]
    [InlineData(typeof(byte), 256)]
    [InlineData(typeof(byte), -1)]
    [InlineData(typeof(byte), 200)]
    [InlineData(typeof(sbyte), 128)]
    [InlineData(typeof(sbyte), -128)]
    [InlineData(typeof(short), 65536)]
    [InlineData(typeof(short), 40000)]
    [InlineData(typeof(ushort), -1)]
    [InlineData(typeof(ushort), 65601)]
    public void A_number_that_does_not_fit_loses_its_upper_bits_where_it_is_taken(Type type, int number)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            foreach ((string name, Type wide) in Wide)
            {
                MethodInfo into = (wide.GetMethod("op_Implicit", [type]) ?? wide.GetMethod("op_Explicit", [type]))!, back = wide.GetMethods().Single(m => m.Name == "op_Explicit" && m.ReturnType == typeof(int) && m.GetParameters()[0].ParameterType == wide);
                Method(user, name, Shared, typeof(int), [], (OpCodes.Ldc_I4, number), (OpCodes.Call, into), (OpCodes.Call, back));
                Method(user, name + "Given", Shared, typeof(int), [typeof(int)], OpCodes.Ldarg_0, (OpCodes.Call, into), (OpCodes.Call, back));
            }
            Method(user, "Least", Shared, typeof(int), [], (OpCodes.Ldc_I4, number), OpCodes.Ldc_I4_1, (OpCodes.Call, typeof(Math).GetMethod("Min", [type, type])!));
            user.CreateType();
            // A static constructor with a block that always ends the same way is run ahead.
            TypeBuilder ahead = module.DefineType("Ahead", OnlyShared);
            FieldBuilder least = ahead.DefineField("s_least", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly), large = ahead.DefineField("s_large", typeof(BigInteger), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            ILGenerator code = ahead.DefineTypeInitializer().GetILGenerator();
            code.BeginExceptionBlock();
            Write(code, [(OpCodes.Ldc_I4, number), OpCodes.Ldc_I4_1, (OpCodes.Call, typeof(Math).GetMethod("Min", [type, type])!), (OpCodes.Stsfld, least), (OpCodes.Ldc_I4, number), (OpCodes.Call, typeof(BigInteger).GetMethod("op_Implicit", [type])!), (OpCodes.Stsfld, large)]);
            code.BeginFinallyBlock();
            code.EndExceptionBlock();
            code.Emit(OpCodes.Ret);
            Method(ahead, "Least", Shared, typeof(int), [], (OpCodes.Ldsfld, least));
            Method(ahead, "Large", Shared, typeof(int), [], (OpCodes.Ldsfld, large), (OpCodes.Call, typeof(BigInteger).GetMethods().Single(static m => m.Name == "op_Explicit" && m.ReturnType == typeof(int))));
            ahead.CreateType();
        }, (path, loaded) =>
        {
            foreach ((string name, _) in Wide)
            {
                SaysTheSame(path, loaded, "User." + name);
                SaysTheSame(path, loaded, $"User.{name}Given", number);
            }
            SaysTheSame(path, loaded, "User.Least");
            SaysTheSame(path, loaded, "Ahead.Least");
            SaysTheSame(path, loaded, "Ahead.Large");
        });

    /// <summary>The compiler makes no number smaller behind <c>&amp;</c>, <c>|</c>, <c>^</c> and <c>~</c> of an enum, since what they give fits when their numbers do. So it can be put into an object, and a number that may not fit cannot.</summary>
    [Theory]
    [InlineData(typeof(byte), typeof(byte), false)]
    [InlineData(typeof(byte), typeof(ushort), false)]
    [InlineData(typeof(byte), typeof(short), true)]
    [InlineData(typeof(byte), typeof(sbyte), true, false)]
    [InlineData(typeof(ushort), typeof(short), true, false)]
    [InlineData(typeof(sbyte), typeof(short), true)]
    [InlineData(typeof(sbyte), typeof(sbyte), true)]
    [InlineData(typeof(sbyte), typeof(byte), false, false)]
    [InlineData(typeof(short), typeof(char), false, false)]
    public void What_is_made_of_numbers_that_fit_fits(Type given, Type type, bool isSigned, bool fits = true)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            void One(string name, params object[] code) => Method(user, name, Shared, typeof(int), [given, given, typeof(int)], [.. code, (OpCodes.Box, type), (OpCodes.Unbox_Any, type)]);
            One("And", OpCodes.Ldarg_0, OpCodes.Ldarg_1, OpCodes.And);
            One("Or", OpCodes.Ldarg_0, OpCodes.Ldarg_1, OpCodes.Or);
            One("Xor", OpCodes.Ldarg_0, OpCodes.Ldarg_1, OpCodes.Xor);
            One("AndNot", OpCodes.Ldarg_0, OpCodes.Ldarg_1, OpCodes.Not, OpCodes.And);
            One("AndAny", OpCodes.Ldarg_0, OpCodes.Ldarg_2, OpCodes.And);
            One("AnyAnd", OpCodes.Ldarg_2, OpCodes.Ldarg_0, OpCodes.And);
            One("Not", OpCodes.Ldarg_0, OpCodes.Not);
            One("OrNot", OpCodes.Ldarg_0, OpCodes.Ldarg_1, OpCodes.Not, OpCodes.Or);
            One("OrAny", OpCodes.Ldarg_0, OpCodes.Ldarg_2, OpCodes.Or);
            One("XorAny", OpCodes.Ldarg_2, OpCodes.Ldarg_0, OpCodes.Xor);
            One("Sum", OpCodes.Ldarg_0, OpCodes.Ldarg_1, OpCodes.Add);
            // Each of these numbers is there twice in the next one.
            One("Often", [OpCodes.Ldarg_0, .. Enumerable.Repeat<object[]>([OpCodes.Dup, OpCodes.Ldarg_1, OpCodes.Or, OpCodes.Xor], 60).SelectMany(static o => o)]);
            user.CreateType();
        }, (path, loaded) =>
        {
            string[] always = ["And", "Or", "Xor", "Often"], withSign = ["AndNot", "Not", "OrNot"], without = ["AndNot", "AndAny", "AnyAnd"];
            string[] good = !fits ? [] : [.. always, .. isSigned ? withSign : without];
            foreach (string name in (string[])[.. always, .. withSign, .. without, "OrAny", "XorAny", "Sum"])
            {
                if (!good.Contains(name))
                {
                    // Nothing is known of an object with such a number in it, so the number cannot be taken out.
                    Assert.Equal("the instruction unbox.any", Reason(path, "User." + name));
                    continue;
                }
                foreach ((int a, int b, int c) in (ReadOnlySpan<(int, int, int)>)[(0, 0, 0), (-1, 0, -1), (0x80, 0x7f, 0x12345678), (0x8001, 0x80, -2), (0x5a5a, -1, 0x10080)])
                    SaysTheSame(path, loaded, "User." + name, Small(a, given), Small(b, given), c);
            }
        });

    /// <summary>The lower bits of a number as one of a smaller type.</summary>
    private static object Small(int number, Type type)
    {
        var one = Array.CreateInstance(type, 1);
        Buffer.BlockCopy(new[] { number }, 0, one, 0, Buffer.ByteLength(one));
        return one.GetValue(0)!;
    }

    private static readonly (string Name, Type Type)[] Wide = [("Large", typeof(BigInteger)), ("Exact", typeof(decimal)), ("Signed", typeof(Int128)), ("Unsigned", typeof(UInt128))];

    /// <summary>When a number is taken out of an object right behind where it was put in, .NET leaves both out. So the number keeps its upper bits, and there is no model. One that fits has one.</summary>
    [Theory]
    [InlineData(typeof(byte), 256, 255)]
    [InlineData(typeof(sbyte), 128, -128)]
    [InlineData(typeof(short), 65536, 7)]
    [InlineData(typeof(ushort), 65536, 65535)]
    [InlineData(typeof(char), 65601, 65)]
    [InlineData(typeof(bool), 256, 1)]
    [InlineData(typeof(FileAccess), 65601, 65601)]
    public void A_number_that_does_not_fit_has_no_model_in_an_object(Type type, int large, int fits)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            foreach ((string name, int number) in (ReadOnlySpan<(string, int)>)[("Large", large), ("Fits", fits)])
            {
                Method(user, name, Shared, typeof(int), [], (OpCodes.Ldc_I4, number), (OpCodes.Box, type), (OpCodes.Unbox_Any, type));
                TypeBuilder one = module.DefineType("Ahead" + name, OnlyShared);
                FieldBuilder kept = one.DefineField("s_kept", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
                ILGenerator code = one.DefineTypeInitializer().GetILGenerator();
                code.BeginExceptionBlock();
                Write(code, [(OpCodes.Ldc_I4, number), (OpCodes.Box, type), (OpCodes.Unbox_Any, type), (OpCodes.Stsfld, kept)]);
                code.BeginFinallyBlock();
                code.EndExceptionBlock();
                code.Emit(OpCodes.Ret);
                Method(one, "Kept", Shared, typeof(int), [], (OpCodes.Ldsfld, kept));
                one.CreateType();
            }
            user.CreateType();
        }, (path, loaded) =>
        {
            SaysTheSame(path, loaded, "User.Fits");
            SaysTheSame(path, loaded, "AheadFits.Kept");
            if (large == fits) return;
            Assert.Equal(large, loaded.GetType("User")!.GetMethod("Large")!.Invoke(null, null));
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Large"));
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "AheadLarge.Kept"));
        });

    /// <summary>A <c>bool</c> that is 2 is <c>true</c> for .NET, and one that is 256 is <c>false</c>. No model says something else, so there is none.</summary>
    [Theory]
    [InlineData(0, true)]
    [InlineData(1, true)]
    [InlineData(2, false)]
    [InlineData(256, false)]
    [InlineData(-1, false)]
    public void A_bool_that_is_another_number_is_handed_to_no_method_of_NET(int number, bool hasModel)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            MethodBuilder count = user.DefineMethod("Count", Shared, typeof(int), [typeof(int)]);
            ILGenerator code = count.GetILGenerator();
            LocalBuilder large = code.DeclareLocal(typeof(BigInteger));
            Write(code, [OpCodes.Ldarg_0, (OpCodes.Call, typeof(BigInteger).GetMethod("op_Implicit", [typeof(int)])!), (OpCodes.Stloc, large), (OpCodes.Ldloca, large), (OpCodes.Ldc_I4, number),
                (OpCodes.Call, typeof(BigInteger).GetMethod("GetByteCount")!), OpCodes.Ret]);
            Method(user, "Exact", Shared, typeof(int), [], OpCodes.Ldc_I4_1, OpCodes.Ldc_I4_0, OpCodes.Ldc_I4_0, (OpCodes.Ldc_I4, number), OpCodes.Ldc_I4_0,
                (OpCodes.Newobj, typeof(decimal).GetConstructor([typeof(int), typeof(int), typeof(int), typeof(bool), typeof(byte)])!), (OpCodes.Call, typeof(decimal).GetMethod("ToInt32", [typeof(decimal)])!));
            user.CreateType();
        }, (path, loaded) =>
        {
            Assert.Equal(unchecked((byte)number) == 0 ? 2 : 1, loaded.GetType("User")!.GetMethod("Count")!.Invoke(null, [128]));
            Assert.Equal(unchecked((byte)number) == 0 ? 1 : -1, loaded.GetType("User")!.GetMethod("Exact")!.Invoke(null, null));
            if (hasModel)
            {
                SaysTheSame(path, loaded, "User.Count", 128);
                SaysTheSame(path, loaded, "User.Exact");
                return;
            }
            Assert.Equal("a number that is used as a bool", Reason(path, "User.Count"));
            Assert.Equal("a number that is used as a bool", Reason(path, "User.Exact"));
        });

    /// <summary>A <c>long</c> that is given for a smaller number, or a number of 32 bits for a larger one. What .NET does with it differs from one type to the next, and it may also refuse the method. So there is no model.</summary>
    [Theory]
    [InlineData(typeof(byte), true)]
    [InlineData(typeof(sbyte), true)]
    [InlineData(typeof(short), true)]
    [InlineData(typeof(ushort), true)]
    [InlineData(typeof(char), true)]
    [InlineData(typeof(int), true)]
    [InlineData(typeof(uint), true)]
    [InlineData(typeof(long), false)]
    [InlineData(typeof(ulong), false)]
    public void A_number_of_another_width_than_its_parameter_has_no_model(Type type, bool isLong)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            MethodBuilder own = Method(user, "Own", Shared, typeof(int), [type], OpCodes.Ldarg_0, OpCodes.Conv_I4);
            MethodInfo Into(Type wide) => wide.GetMethod("op_Implicit", [type]) ?? wide.GetMethod("op_Explicit", [type])!;
            object constant = isLong ? (OpCodes.Ldc_I8, 256L) : OpCodes.Ldc_I4_M1;
            void One(string name, object call)
            {
                Method(user, name + "Constant", Shared, typeof(void), [], constant, call, OpCodes.Pop);
                Method(user, name, Shared, typeof(void), [isLong ? typeof(long) : typeof(int)], OpCodes.Ldarg_0, call, OpCodes.Pop);
            }
            One("Large", (OpCodes.Call, Into(typeof(BigInteger))));
            One("Exact", (OpCodes.Call, Into(typeof(decimal))));
            One("Signed", (OpCodes.Call, Into(typeof(Int128))));
            One("Unsigned", (OpCodes.Call, Into(typeof(UInt128))));
            One("Mine", (OpCodes.Call, own));
            // `Math` has one of the two for each of these types but `char`.
            MethodInfo? two = typeof(Math).GetMethods().FirstOrDefault(m => m.Name is "BigMul" or "Max" && m.GetParameters() is [var a, var b] && a.ParameterType == type && b.ParameterType == type);
            Method(user, "Product", Shared, typeof(void), [], constant, OpCodes.Dup, (OpCodes.Call, two ?? own), OpCodes.Pop, two is null ? OpCodes.Pop : OpCodes.Nop);
            user.CreateType();
        }, (path, _) =>
        {
            foreach (string name in (string[])["Large", "Exact", "Signed", "Unsigned", "Mine", "LargeConstant", "ExactConstant", "SignedConstant", "UnsignedConstant", "MineConstant", "Product"])
                Assert.Equal("a value of another type than its place", Reason(path, "User." + name));
        });

    /// <summary>The same where a static constructor is run ahead, and a method of .NET is asked there.</summary>
    [Theory]
    [InlineData("PopCount", typeof(uint), 0x1_0000_0000L)]
    [InlineData("PopCount", typeof(ulong), null)]
    [InlineData("LeadingZeroCount", typeof(uint), 0x1_0000_0000L)]
    [InlineData("TrailingZeroCount", typeof(uint), 0x2_0000_0000L)]
    [InlineData("Log2", typeof(uint), 0x1_0000_0000L)]
    public void A_number_of_another_width_has_no_model_in_a_constructor_that_is_run_ahead(string method, Type type, long? number)
        => Check(module =>
        {
            foreach ((string name, object given) in (ReadOnlySpan<(string, object)>)[("Other", number is { } wide ? (OpCodes.Ldc_I8, wide) : OpCodes.Ldc_I4_M1), ("Same", number is null ? (OpCodes.Ldc_I8, -1L) : OpCodes.Ldc_I4_7)])
            {
                TypeBuilder one = module.DefineType(name, OnlyShared);
                FieldBuilder kept = one.DefineField("s_kept", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
                ILGenerator code = one.DefineTypeInitializer().GetILGenerator();
                code.BeginExceptionBlock();
                Write(code, [given, (OpCodes.Call, typeof(BitOperations).GetMethod(method, [type])!), (OpCodes.Stsfld, kept)]);
                code.BeginFinallyBlock();
                code.EndExceptionBlock();
                code.Emit(OpCodes.Ret);
                Method(one, "Kept", Shared, typeof(int), [], (OpCodes.Ldsfld, kept));
                one.CreateType();
            }
        }, (path, loaded) =>
        {
            SaysTheSame(path, loaded, "Same.Kept");
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "Other.Kept"));
        });

    /// <summary>.NET makes a number of 64 bits of an <c>int</c> that is given for a <c>nuint</c>, and runs no method in which a number is given for a text or an object.</summary>
    [Fact]
    public void A_number_for_a_nuint_a_text_or_an_object_has_no_model_in_a_constructor_that_is_run_ahead()
    {
        (string Name, int? Gives, object[] Code)[] all =
        [
            .. new (string, int)[] { ("PopCount", 64), ("LeadingZeroCount", 0), ("Log2", 63) }
                .Select(static m => ($"{m.Item1}OfAnInt", (int?)m.Item2, (object[])[OpCodes.Ldc_I4_M1, (OpCodes.Call, typeof(BitOperations).GetMethod(m.Item1, [typeof(nuint)])!)])),
            ("NoNull", null, [OpCodes.Ldc_I4_1, (OpCodes.Ldstr, "p"), (OpCodes.Call, typeof(ArgumentNullException).GetMethod("ThrowIfNull", [typeof(object), typeof(string)])!), OpCodes.Ldc_I4_5]),
            ("InAList", null, [OpCodes.Ldc_I4_4, (OpCodes.Newobj, typeof(List<string>).GetConstructor([typeof(int)])!), OpCodes.Ldc_I4_1, (OpCodes.Callvirt, typeof(List<string>).GetMethod("Add")!), OpCodes.Ldc_I4_5]),
            ("InADictionary", null, [(OpCodes.Newobj, typeof(Dictionary<int, string>).GetConstructor([])!), OpCodes.Ldc_I4_1, OpCodes.Ldc_I4_2, (OpCodes.Callvirt, typeof(Dictionary<int, string>).GetMethod("Add")!), OpCodes.Ldc_I4_5]),
            ("InAListOfNumbers", 5, [OpCodes.Ldc_I4_4, (OpCodes.Newobj, typeof(List<int>).GetConstructor([typeof(int)])!), OpCodes.Ldc_I4_1, (OpCodes.Callvirt, typeof(List<int>).GetMethod("Add")!), OpCodes.Ldc_I4_5]),
        ];
        Check(module =>
        {
            foreach ((string name, _, object[] given) in all)
            {
                TypeBuilder one = module.DefineType(name, OnlyShared);
                FieldBuilder kept = one.DefineField("s_kept", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
                Write(one.DefineTypeInitializer().GetILGenerator(), [.. given, (OpCodes.Stsfld, kept), OpCodes.Ret]);
                Method(one, "Kept", Shared, typeof(int), [], (OpCodes.Ldsfld, kept));
                one.CreateType();
            }
        }, (path, loaded) =>
        {
            foreach ((string name, int? gives, _) in all)
            {
                MethodInfo kept = loaded.GetType(name)!.GetMethod("Kept")!;
                if (gives is not null) Assert.Equal(gives, kept.Invoke(null, null));
                else Assert.IsType<InvalidProgramException>(Assert.IsType<TypeInitializationException>(Assert.Throws<TargetInvocationException>(() => kept.Invoke(null, null)).InnerException).InnerException);
                if (name == "InAListOfNumbers") SaysTheSame(path, loaded, $"{name}.Kept");
                else Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, $"{name}.Kept"));
            }
        });
    }

    /// <summary>More that .NET refuses, or does in its own way: a number of 64 bits for an <c>Int128</c>, a place in a text or a <c>bool</c>.</summary>
    [Fact]
    public void A_long_is_no_Int128_no_place_in_a_text_and_no_bool()
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            TypeBuilder thing = module.DefineType("Thing", TypeAttributes.Public);
            MethodBuilder take = Method(thing, "Take", MethodAttributes.Public, typeof(void), [typeof(Int128)]);
            thing.CreateType();
            // .NET refuses the whole method, and does not come to the question about null.
            Method(user, "OnNull", Shared, typeof(void), [], OpCodes.Ldnull, (OpCodes.Ldc_I8, -1L), (OpCodes.Callvirt, take));
            Method(user, "OfAStruct", Shared, typeof(double), [], (OpCodes.Call, typeof(Int128).GetProperty("One")!.GetMethod!), OpCodes.Conv_R8);
            Method(user, "OfAStructShort", Shared, typeof(float), [], (OpCodes.Call, typeof(Int128).GetProperty("One")!.GetMethod!), OpCodes.Conv_R4);
            Method(user, "OfAStructUnsigned", Shared, typeof(double), [], (OpCodes.Call, typeof(UInt128).GetProperty("One")!.GetMethod!), OpCodes.Conv_R_Un);
            Method(user, "InParts", Shared, typeof(string), [], OpCodes.Ldc_I4_2, (OpCodes.Newarr, typeof(string)), OpCodes.Dup, (OpCodes.Ldc_I8, 0L), (OpCodes.Ldstr, "a"), OpCodes.Stelem_Ref,
                OpCodes.Dup, OpCodes.Ldc_I4_1, (OpCodes.Ldstr, "b"), OpCodes.Stelem_Ref, (OpCodes.Call, typeof(string).GetMethod("Concat", [typeof(string[])])!));
            Method(user, "Wide", Shared, typeof(void), [], (OpCodes.Ldc_I8, -1L), (OpCodes.Call, typeof(BigInteger).GetMethod("op_Implicit", [typeof(Int128)])!), OpCodes.Pop);
            Method(user, "Text", Shared, typeof(void), [], (OpCodes.Ldstr, "ABCD"), (OpCodes.Ldc_I8, 0x1_0000_0001L), (OpCodes.Call, typeof(string).GetMethod("Substring", [typeof(int)])!), OpCodes.Pop);
            Method(user, "Exact", Shared, typeof(void), [], OpCodes.Ldc_I4_1, OpCodes.Ldc_I4_0, OpCodes.Ldc_I4_0, (OpCodes.Ldc_I8, 256L), OpCodes.Ldc_I4_0,
                (OpCodes.Newobj, typeof(decimal).GetConstructor([typeof(int), typeof(int), typeof(int), typeof(bool), typeof(byte)])!), OpCodes.Pop);
            Method(user, "Root", Shared, typeof(void), [typeof(float)], OpCodes.Ldarg_0, (OpCodes.Call, typeof(Math).GetMethod("Abs", [typeof(double)])!), OpCodes.Pop);
            user.CreateType();
        }, (path, loaded) =>
        {
            foreach (string name in (string[])["Text", "Exact", "Root"]) Assert.Equal("a value of another type than its place", Reason(path, "User." + name));
            foreach (string name in (string[])["Wide", "OnNull", "OfAStruct", "OfAStructShort", "OfAStructUnsigned"]) Assert.Equal("a value of another type than its variable", Reason(path, "User." + name));
            // On x64 .NET refuses the three numbers that are made of an Int128 as well. On Arm64 it runs them, so what they give depends on the processor.
            foreach (string name in (string[])["OnNull", "OfAStruct", "OfAStructShort", "OfAStructUnsigned"])
            {
                Exception? thrown = Record.Exception(() => loaded.GetType("User")!.GetMethod(name)!.Invoke(null, null));
                if (name != "OnNull" && RuntimeInformation.ProcessArchitecture == Architecture.Arm64) Assert.Null(thrown);
                else Assert.IsType<InvalidProgramException>(Assert.IsType<TargetInvocationException>(thrown).InnerException);
            }
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.InParts"));
        });

    /// <summary>When a <c>double</c> is put into an object as a <c>float</c> and taken out right behind it, .NET leaves both out, and nothing is rounded.</summary>
    [Theory]
    [InlineData(1.0000000000000002)]
    [InlineData(1.5)]
    public void A_double_that_is_put_into_an_object_as_a_float_has_no_model(double number)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            FieldBuilder kept = user.DefineField("s_kept", typeof(double), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            ILGenerator code = user.DefineTypeInitializer().GetILGenerator();
            code.BeginExceptionBlock();
            Write(code, [(OpCodes.Ldc_R8, number), (OpCodes.Box, typeof(float)), (OpCodes.Unbox_Any, typeof(float)), OpCodes.Conv_R8, (OpCodes.Stsfld, kept)]);
            code.BeginFinallyBlock();
            code.EndExceptionBlock();
            code.Emit(OpCodes.Ret);
            Method(user, "Kept", Shared, typeof(double), [], (OpCodes.Ldsfld, kept));
            user.CreateType();
        }, (path, loaded) =>
        {
            Assert.Equal(number, loaded.GetType("User")!.GetMethod("Kept")!.Invoke(null, null));
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Kept"));
        });

    /// <summary>The compiler writes a constant into the code that reads it, so it has no place while the program runs. An instruction that asks for one ends with an exception.</summary>
    [Theory]
    [InlineData("Read", false)]
    [InlineData("Write", false)]
    [InlineData("Place", false)]
    [InlineData("Read", true)]
    [InlineData("Write", true)]
    [InlineData("Place", true)]
    public void A_constant_that_is_used_as_a_field_has_no_model(string use, bool isInABlock)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            FieldBuilder constant = user.DefineField("Most", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.Literal), kept = user.DefineField("s_kept", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            constant.SetConstant(5);
            ILGenerator code = user.DefineTypeInitializer().GetILGenerator();
            if (isInABlock) code.BeginExceptionBlock();
            Write(code, use switch
            {
                "Read" => [(OpCodes.Ldsfld, constant), (OpCodes.Stsfld, kept)],
                "Write" => [OpCodes.Ldc_I4_7, (OpCodes.Stsfld, constant), OpCodes.Ldc_I4_7, (OpCodes.Stsfld, kept)],
                _ => [(OpCodes.Ldsflda, constant), OpCodes.Ldind_I4, (OpCodes.Stsfld, kept)],
            });
            if (isInABlock)
            {
                code.BeginFinallyBlock();
                code.EndExceptionBlock();
            }
            code.Emit(OpCodes.Ret);
            Method(user, "Kept", Shared, typeof(int), [], (OpCodes.Ldsfld, kept));
            user.CreateType();
        }, (path, loaded) =>
        {
            Exception problem = Assert.Throws<TargetInvocationException>(() => loaded.GetType("User")!.GetMethod("Kept")!.Invoke(null, null)).InnerException!;
            Assert.IsType<MissingFieldException>(Assert.IsType<TypeInitializationException>(problem).InnerException);
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "User.Kept"));
        });

    /// <summary>Code that nobody calls does not matter to another method.</summary>
    [Fact]
    public void A_constant_that_other_code_uses_as_a_field_takes_no_model_away()
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared), other = module.DefineType("Other", OnlyShared);
            FieldBuilder constant = other.DefineField("Most", typeof(int), FieldAttributes.Assembly | FieldAttributes.Static | FieldAttributes.Literal), kept = user.DefineField("s_kept", typeof(int), FieldAttributes.Private | FieldAttributes.Static | FieldAttributes.InitOnly);
            constant.SetConstant(5);
            Method(other, "Read", Shared, typeof(int), [], (OpCodes.Ldsfld, constant));
            other.CreateType();
            Write(user.DefineTypeInitializer().GetILGenerator(), [OpCodes.Ldc_I4_7, (OpCodes.Stsfld, kept), OpCodes.Ret]);
            Method(user, "Kept", Shared, typeof(int), [], (OpCodes.Ldsfld, kept));
            user.CreateType();
        }, (path, loaded) =>
        {
            SaysTheSame(path, loaded, "User.Kept");
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, "Other.Read"));
        });

    /// <summary>In CIL a field of an object can be a constant. .NET loads its type, and every use of the field ends with an exception.</summary>
    [Fact]
    public void An_object_with_a_constant_in_it_has_no_model()
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout, typeof(ValueType));
            FieldBuilder constant = user.DefineField("Most", typeof(int), FieldAttributes.Public | FieldAttributes.Literal), number = user.DefineField("Number", typeof(int), FieldAttributes.Public);
            Method(user, "Read", Shared, typeof(int), [user], (OpCodes.Ldarga, 0), (OpCodes.Ldfld, constant));
            Method(user, "Other", Shared, typeof(int), [user], (OpCodes.Ldarga, 0), (OpCodes.Ldfld, number));
            user.CreateType();
        }, (path, loaded) =>
        {
            Type user = loaded.GetType("User")!;
            Assert.IsType<MissingFieldException>(Assert.Throws<TargetInvocationException>(() => user.GetMethod("Read")!.Invoke(null, [Activator.CreateInstance(user)])).InnerException);
            foreach (string name in (string[])["Read", "Other"]) Assert.Equal("a type that .NET may not load", Reason(path, "User." + name));
        });

    /// <summary>The compiler writes a constant into the code that reads it. A field that is one and <c>readonly</c> is in no program, and .NET does not load its type.</summary>
    [Theory]
    [InlineData(FieldAttributes.InitOnly, true)]
    [InlineData(FieldAttributes.InitOnly | FieldAttributes.Literal, false)]
    public void A_field_is_a_constant_or_readonly_and_not_both(FieldAttributes attributes, bool isLoaded)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", OnlyShared);
            FieldBuilder number = user.DefineField("s_number", typeof(int), FieldAttributes.Private | FieldAttributes.Static | attributes);
            Method(user, "Use", Shared, typeof(int), [], (OpCodes.Ldsfld, number));
            user.CreateType();
        }, (path, loaded) =>
        {
            if (isLoaded) SaysTheSame(path, loaded, "User.Use");
            else
            {
                Assert.Throws<TypeLoadException>(() => loaded.GetType("User", throwOnError: true)!.GetMethod("Use")!.Invoke(null, null));
                Assert.Equal("a type that .NET may not load", Reason(path, "User.Use"));
            }
        });

    private static void SaysTheSame(string path, Assembly loaded, string name, params object?[] input)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(path, name);
        MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Name == name[(name.IndexOf('.') + 1)..] && m.Method.Assembly.Name == "Written");
        (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, CompiledCodeSupport.Loaded(loaded, model.Method), input, static place => Assert.Fail($"it changes {place}"));
        Assert.True(new ModelRunner(models).Agrees(model, given, result, exception, out string ends), $"{name}({string.Join(", ", input)}): the model {ends}, and .NET {exception ?? result?.ToString()}");
    }

    /// <summary>.NET runs a method that does not look at its object also without one, when the call does not ask for it. No compiler writes that.</summary>
    [Fact]
    public void A_method_that_does_not_look_at_its_object_is_not_called_on_null()
        => Check(module =>
        {
            TypeBuilder lambda = module.DefineType("Lambda", TypeAttributes.Sealed);
            lambda.SetCustomAttribute(new CustomAttributeBuilder(typeof(System.Runtime.CompilerServices.CompilerGeneratedAttribute).GetConstructor([])!, []));
            MethodBuilder next = Method(lambda, "Next", MethodAttributes.Assembly, typeof(int), [typeof(int)], OpCodes.Ldarg_1, OpCodes.Ldc_I4_1, OpCodes.Add);
            TypeBuilder user = module.DefineType("User");
            Method(user, "Called", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [], OpCodes.Ldnull, OpCodes.Ldc_I4_5, (OpCodes.Call, (MethodInfo)next));
            Method(user, "Asked", MethodAttributes.Public | MethodAttributes.Static, typeof(int), [], OpCodes.Ldnull, OpCodes.Ldc_I4_5, (OpCodes.Callvirt, (MethodInfo)next));
            lambda.CreateType();
            user.CreateType();
        }, (path, loaded) =>
        {
            Assert.Equal(6, Run(loaded, "Called"));
            Assert.Equal(typeof(NullReferenceException), Run(loaded, "Asked"));
            Assert.Equal("an argument that is null", Reason(path, "User.Called"));
            Assert.Equal("System.NullReferenceException", Assert.IsType<ThrowStep>(CompiledCodeTests.ModelsOf(path, "User.Asked").Methods.Single().Model.Root.Step).Exception);
        });

    /// <summary>What the code of an assembly shows about null is looked for in all of it. Code that nobody can read, or that names one of two fields, shows nothing, and takes no model from the rest.</summary>
    [Fact]
    public void Code_that_cannot_be_read_takes_no_model_from_other_classes()
        => Check(module =>
        {
            TypeBuilder two = module.DefineType("Two`1");
            two.DefineGenericParameters("T");
            FieldBuilder number = two.DefineField("X", typeof(int), FieldAttributes.Public);
            two.DefineField("X", typeof(string), FieldAttributes.Public);
            TypeBuilder other = module.DefineType("Other");
            Type closed = two.MakeGenericType(typeof(int));
            Method(other, "OneOfTwo", MethodAttributes.Public | MethodAttributes.Static, typeof(bool), [closed], OpCodes.Ldarg_0, (OpCodes.Ldfld, TypeBuilder.GetField(closed, number)), OpCodes.Ldnull, OpCodes.Ceq);
            Method(other, "TooFew", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [], OpCodes.Ldnull, OpCodes.Pop, OpCodes.Pop);
            // It has a body, and nothing in it.
            other.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator();
            TypeBuilder user = module.DefineType("User");
            FieldBuilder items = user.DefineField("Items", typeof(int[]), FieldAttributes.Private);
            ConstructorBuilder made = user.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            Write(made.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Call, typeof(object).GetConstructor([])!), OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Newarr, typeof(int)), (OpCodes.Stfld, items), OpCodes.Ret]);
            // No constructor, whatever its name says.
            Method(user, ".ctor", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []);
            Method(user, "Length", MethodAttributes.Public, typeof(int), [], OpCodes.Ldarg_0, (OpCodes.Ldfld, items), OpCodes.Ldlen, OpCodes.Conv_I4);
            two.CreateType();
            other.CreateType();
            user.CreateType();
        }, (path, _) =>
        {
            MethodModel model = CompiledCodeTests.ModelsOf(path, "User.Length").Methods.Single().Model;
            Assert.All(model.Parameters[0].Type.Parts, static field => Assert.False(field.Type.IsOptional));
        });

    /// <summary>A method that nobody can read does the worst with what it names: it writes null to a field, and calls a method with null. And a method that a constructor calls shows the object when it gives away the place of the argument that holds it.</summary>
    [Theory]
    [InlineData("nothing", false)]
    [InlineData("writes", true)]
    [InlineData("calls", true)]
    [InlineData("shows", true)]
    public void A_field_may_be_null_when_code_that_cannot_be_read_names_it(string what, bool isNull)
        => Check(module =>
        {
            TypeBuilder user = module.DefineType("User", TypeAttributes.Public);
            FieldBuilder items = user.DefineField("_items", typeof(int[]), FieldAttributes.Private);
            MethodBuilder length = Method(user, "Length", MethodAttributes.Public, typeof(int), [], OpCodes.Ldarg_0, (OpCodes.Ldfld, items), OpCodes.Ldlen, OpCodes.Conv_I4);
            MethodBuilder look = Method(user, "Look", MethodAttributes.Private | MethodAttributes.Static, typeof(void), [user.MakeByRefType()], OpCodes.Ldarg_0, OpCodes.Ldind_Ref, (OpCodes.Call, length), OpCodes.Pop);
            MethodBuilder set = Method(user, "Set", MethodAttributes.Private, typeof(void), [typeof(int[])], OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Stfld, items));
            ConstructorBuilder made = user.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            MethodBuilder show = Method(user, "Show", MethodAttributes.Private, typeof(void), [], (OpCodes.Ldarga_S, (byte)0), (OpCodes.Call, look));
            object[] first = what == "shows" ? [OpCodes.Ldarg_0, (OpCodes.Call, show)] : [];
            Write(made.GetILGenerator(), [OpCodes.Ldarg_0, (OpCodes.Call, typeof(object).GetConstructor([])!), .. first, OpCodes.Ldarg_0, OpCodes.Ldarg_1, (OpCodes.Newarr, typeof(int)), (OpCodes.Stfld, items), OpCodes.Ret]);
            object[] code = what switch { "writes" => [OpCodes.Ldarg_0, OpCodes.Ldnull, (OpCodes.Stfld, items)], "calls" => [OpCodes.Ldarg_0, OpCodes.Ldnull, (OpCodes.Call, set)], _ => [] };
            // The first instruction takes a value that is not there.
            Method(user, "Unreadable", Shared, typeof(void), [user], [OpCodes.Pop, .. code]);
            user.CreateType();
        }, (path, loaded) =>
        {
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly read = library.Open(path);
            Assert.True(read.TryFindType("User", out TypeDefinitionHandle type));
            Assert.Equal(isNull ? 2 : 0, read.NullMarkOf(read.Metadata.GetTypeDefinition(type).GetFields().Single()));
            Exception? thrown = Record.Exception(() => Activator.CreateInstance(loaded.GetType("User")!, 3));
            if (what == "shows") Assert.IsType<NullReferenceException>(Assert.IsType<TargetInvocationException>(thrown).InnerException);
            else Assert.Null(thrown);
        });

    /// <summary>A name of an enum has no more than 1,023 characters in C#, and as many as one likes in CIL. In code, such a value is a number, which is short.</summary>
    [Theory]
    [InlineData(20, null)]
    [InlineData((1 << 20) + 1, "a new text of any length where the end of the memory is caught")]
    public void A_number_is_as_long_as_the_enum_with_which_it_is_written(int length, string? construct)
        => Check(module =>
        {
            EnumBuilder names = module.DefineEnum("Names", TypeAttributes.Public, typeof(int));
            names.DefineLiteral(new string('n', length), 1);
            Type created = names.CreateType();
            MethodInfo append = typeof(DefaultInterpolatedStringHandler).GetMethods().Single(static m => m is { Name: "AppendFormatted", IsGenericMethodDefinition: true } && m.GetParameters().Length == 1).MakeGenericMethod(created);

            TypeBuilder fault = module.DefineType("Fault", TypeAttributes.Public | TypeAttributes.Sealed, typeof(Exception));
            ConstructorBuilder constructor = fault.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            ILGenerator code = constructor.GetILGenerator();
            LocalBuilder text = code.DeclareLocal(typeof(DefaultInterpolatedStringHandler));
            code.Emit(OpCodes.Ldarg_0);
            WriteName(code, text, OpCodes.Ldarg_1);
            code.Emit(OpCodes.Call, typeof(Exception).GetConstructor([typeof(string)])!);
            code.Emit(OpCodes.Ret);
            fault.CreateType();

            TypeBuilder user = module.DefineType("User", OnlyShared);
            Catch(user, "Use", typeof(int), code =>
            {
                WriteName(code, code.DeclareLocal(typeof(DefaultInterpolatedStringHandler)), OpCodes.Ldarg_0);
                Write(code, [(OpCodes.Newobj, typeof(ArgumentException).GetConstructor([typeof(string)])!), OpCodes.Throw]);
            });
            Catch(user, "UseInAnException", typeof(int), code => Write(code, [OpCodes.Ldarg_0, (OpCodes.Newobj, constructor), OpCodes.Throw]));
            user.CreateType();

            void WriteName(ILGenerator code, LocalBuilder text, OpCode number)
                => Write(code, [(OpCodes.Ldloca, text), OpCodes.Ldc_I4_0, OpCodes.Ldc_I4_1, (OpCodes.Call, typeof(DefaultInterpolatedStringHandler).GetConstructor([typeof(int), typeof(int)])!),
                    (OpCodes.Ldloca, text), number, (OpCodes.Call, append), (OpCodes.Ldloca, text), (OpCodes.Call, typeof(DefaultInterpolatedStringHandler).GetMethod("ToStringAndClear")!)]);
        }, (path, loaded) =>
        {
            foreach (string method in (string[])["Use", "UseInAnException"])
            {
                Assert.Equal(1, Run(loaded, method, 1));
                if (construct is null) Assert.NotEmpty(CompiledCodeTests.ModelsOf(path, "User." + method).Methods);
                else Assert.Equal(construct, Reason(path, "User." + method));
            }
        });

    /// <summary>So <c>ToString()</c> of an enum, and of one that can be missing, asks for room too. Its 64 flags can have names that are together longer than a text may be.</summary>
    [Theory]
    [InlineData(20, false)]
    [InlineData((1 << 20) + 1, true)]
    public void The_text_of_an_enum_asks_for_room_when_its_names_can_be_long(int length, bool isRefused)
        => Check(module =>
        {
            EnumBuilder names = module.DefineEnum("Names", TypeAttributes.Public, typeof(int));
            names.DefineLiteral(new string('n', length), 1);
            Type created = names.CreateType(), perhaps = typeof(Nullable<>).MakeGenericType(created);
            MethodInfo ofAnObject = typeof(object).GetMethod("ToString")!, ofOneThatCanBeMissing = TypeBuilder.GetMethod(perhaps, typeof(Nullable<>).GetMethod("ToString")!);

            TypeBuilder user = module.DefineType("User", OnlyShared);
            AddAll("", created, (OpCodes.Ldarga, 0), (OpCodes.Constrained, created), (OpCodes.Callvirt, ofAnObject));
            AddAll("Perhaps", perhaps, (OpCodes.Ldarga, 0), (OpCodes.Call, ofOneThatCanBeMissing));
            AddAll("PerhapsByObject", perhaps, (OpCodes.Ldarga, 0), (OpCodes.Constrained, perhaps), (OpCodes.Callvirt, ofAnObject));
            user.CreateType();

            void AddAll(string name, Type takes, params object[] text)
            {
                MethodBuilder say = Method(user, "Say" + name, Shared, typeof(string), [takes], text);
                Catch(user, "Use" + name, takes, code => Write(code, [.. text, OpCodes.Pop, OpCodes.Ldc_I4_3, OpCodes.Stloc_0]));
                Catch(user, "Throw" + name, takes, code => Write(code, [.. text, (OpCodes.Newobj, typeof(ArgumentException).GetConstructor([typeof(string)])!), OpCodes.Throw]));
                Catch(user, "Call" + name, takes, code => Write(code, [OpCodes.Ldarg_0, (OpCodes.Call, say), OpCodes.Pop, OpCodes.Ldc_I4_3, OpCodes.Stloc_0]));
            }
        }, (path, loaded) =>
        {
            object one = Enum.ToObject(loaded.GetType("Names", throwOnError: true)!, 1);
            foreach (string name in (string[])["", "Perhaps", "PerhapsByObject"])
            {
                foreach ((string method, int gives, string what) in ((string, int, string)[])[("Use", 3, "a new text"), ("Throw", 1, "a new text"), ("Call", 3, "a call that makes a text or an array")])
                {
                    Assert.Equal(gives, Run(loaded, method + name, one));
                    if (isRefused) Assert.Equal(what + " of any length where the end of the memory is caught", Reason(path, $"User.{method}{name}"));
                    else Assert.Contains($".value {gives}#32", CompiledCodeTests.ModelsOf(path, $"User.{method}{name}").Write(), StringComparison.Ordinal);
                }
            }
        });

    /// <summary>A method that makes something, and catches the end of the memory with 2 and everything else with 1. What it gives is in its first variable.</summary>
    private static void Catch(TypeBuilder user, string name, Type takes, Action<ILGenerator> make)
    {
        ILGenerator code = user.DefineMethod(name, Shared, typeof(int), [takes]).GetILGenerator();
        LocalBuilder result = code.DeclareLocal(typeof(int));
        code.BeginExceptionBlock();
        make(code);
        foreach ((Type type, OpCode number) in ((Type, OpCode)[])[(typeof(OutOfMemoryException), OpCodes.Ldc_I4_2), (typeof(Exception), OpCodes.Ldc_I4_1)])
        {
            code.BeginCatchBlock(type);
            Write(code, [OpCodes.Pop, number, (OpCodes.Stloc, result)]);
        }
        code.EndExceptionBlock();
        Write(code, [(OpCodes.Ldloc, result), OpCodes.Ret]);
    }

    private static MethodBuilder Method(TypeBuilder type, string name, MethodAttributes attributes, Type gives, Type[] takes, params object[] code)
    {
        MethodBuilder method = type.DefineMethod(name, attributes, gives, takes);
        Write(method.GetILGenerator(), code is [.., OpCode last] && last == OpCodes.Throw ? code : [.. code, OpCodes.Ret]);
        return method;
    }

    internal static void Write(ILGenerator code, IEnumerable<object> instructions)
    {
        foreach (object one in instructions)
        {
            switch (one)
            {
                case OpCode alone: code.Emit(alone); break;
                case Label here: code.MarkLabel(here); break;
                case (OpCode operation, byte number): code.Emit(operation, number); break;
                case (OpCode operation, int number): code.Emit(operation, number); break;
                case (OpCode operation, long number): code.Emit(operation, number); break;
                case (OpCode operation, double number): code.Emit(operation, number); break;
                case (OpCode operation, string text): code.Emit(operation, text); break;
                case (OpCode operation, Label target): code.Emit(operation, target); break;
                case (OpCode operation, LocalBuilder local): code.Emit(operation, local); break;
                case (OpCode operation, FieldInfo field): code.Emit(operation, field); break;
                case (OpCode operation, ConstructorInfo constructor): code.Emit(operation, constructor); break;
                case (OpCode operation, MethodInfo method): code.Emit(operation, method); break;
                case (OpCode operation, Type type): code.Emit(operation, type); break;
                default: throw new ArgumentException($"{one} is no instruction.", nameof(instructions));
            }
        }
    }

    /// <summary>What a method of <c>User</c> gives, or the type of the exception.</summary>
    private static object Run(Assembly loaded, string method, params object[] given)
    {
        try
        {
            return loaded.GetType("User", throwOnError: true)!.GetMethod(method)!.Invoke(null, given)!;
        }
        catch (TargetInvocationException problem)
        {
            return problem.InnerException!.GetType();
        }
    }

    /// <summary>C# has no call for a method with a name that it cannot write, and none for one of two that differ only in what they give. A property that is read with a list has one only where it is that of the whole type.</summary>
    [Fact]
    public void What_CSharp_cannot_name_is_told_in_words()
        => Check(module =>
        {
            TypeBuilder box = module.DefineType("Box", TypeAttributes.Public | TypeAttributes.Sealed);
            FieldBuilder field = box.DefineField("a b", typeof(int), FieldAttributes.Public);
            box.DefineDefaultConstructor(MethodAttributes.Public);
            box.CreateType();
            // C# can name this one, with a sign before it.
            TypeBuilder word = module.DefineType("class", TypeAttributes.Public | TypeAttributes.Sealed);
            FieldBuilder number = word.DefineField("X", typeof(int), FieldAttributes.Public);
            word.DefineDefaultConstructor(MethodAttributes.Public);
            word.CreateType();
            // A parameter without a name gets one from us, and not that of a type or of a namespace.
            TypeBuilder[] named = [module.DefineType("argument1", TypeAttributes.Public | TypeAttributes.Sealed), module.DefineType("argument2.Thing", TypeAttributes.Public | TypeAttributes.Sealed)];
            FieldBuilder[] fields = [.. named.Select(static t => t.DefineField("X", typeof(int), FieldAttributes.Public))];
            foreach (TypeBuilder one in named)
            {
                one.DefineDefaultConstructor(MethodAttributes.Public);
                one.CreateType();
            }
            TypeBuilder odd = module.DefineType("Odd", OnlyShared);
            Method(odd, "Once", Shared, typeof(int), [typeof(int)], OpCodes.Ldarg_0);
            Method(odd, "Twice", Shared, typeof(int), [typeof(int)], OpCodes.Ldarg_0);
            Method(odd, "Twice", Shared, typeof(uint), [typeof(int)], OpCodes.Ldarg_0);
            Method(odd, "c d", Shared, typeof(int), [typeof(int)], OpCodes.Ldarg_0);
            odd.DefineProperty("e f", PropertyAttributes.None, typeof(int), []).SetGetMethod(Method(odd, "get_e f", Shared | MethodAttributes.SpecialName, typeof(int), [], OpCodes.Ldc_I4_1));
            odd.DefineProperty("At", PropertyAttributes.None, typeof(int), [typeof(int)]).SetGetMethod(Method(odd, "get_At", Shared | MethodAttributes.SpecialName, typeof(int), [typeof(int)], OpCodes.Ldarg_0));
            Method(odd, "IsNotZero", Shared, typeof(bool), [box], OpCodes.Ldarg_0, (OpCodes.Ldfld, field), OpCodes.Ldc_I4_0, OpCodes.Cgt_Un);
            Method(odd, "HasX", Shared, typeof(bool), [word], OpCodes.Ldarg_0, (OpCodes.Ldfld, number), OpCodes.Ldc_I4_0, OpCodes.Cgt_Un);
            Method(odd, "HasBoth", Shared, typeof(bool), named, OpCodes.Ldarg_0, (OpCodes.Ldfld, fields[0]), OpCodes.Ldarg_1, (OpCodes.Ldfld, fields[1]), OpCodes.Or, OpCodes.Ldc_I4_0, OpCodes.Cgt_Un);
            odd.CreateType();
        }, (path, _) =>
        {
            using (CodeLibrary library = CodeLibrary.Beside(path))
            {
                CodeAssembly own = library.Open(path);
                Assert.Equal([("Once", "Odd.Once(x)"), ("Twice", null), ("Twice", null), ("c d", null), ("get_e f", null), ("get_At", null), ("IsNotZero", "Odd.IsNotZero(x)"), ("HasX", "Odd.HasX(x)"), ("HasBoth", "Odd.HasBoth(x, x)")],
                    CodeModels.Find(own, "Odd").Select(static m => (m.Name, CallText.Of(m, [.. m.Parameters.Select(static _ => "x")]))));
            }
            foreach ((string method, string says) in ((string, string)[])[("Odd.IsNotZero", "NO: Odd.IsNotZero(a Box with a b = 0) returns false"), ("Odd.HasX", "NO: Odd.HasX(new @class { X = 0 }) returns false"),
                ("Odd.HasBoth", "For every argument1 argument1_, argument2.Thing argument2_: Odd.HasBoth(argument1_, argument2_) returns true.")])
            {
                var text = new StringWriter();
                Assert.Equal(CheckExport.ExitRejected, ConsoleOfTest.Run(() => ProposeCommand.Run([path, method], static (_, run) => run()), text, both: true));
                Assert.Contains(says, text.ToString(), StringComparison.Ordinal);
            }
        });

    private static string Reason(string path, string method) => Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, method)).Construct;

    /// <param name="write">Writes the types.</param>
    /// <param name="check">Gets the file, and the library loaded from a copy of it.</param>
    /// <param name="isLoadedFrom">Whether the check loads the library from the file itself, as the comparison with .NET does.</param>
    private static void Check(Action<ModuleBuilder> write, Action<string, Assembly> check, bool isLoadedFrom = false)
        => TwinTypesTests.InAFolder(folder =>
        {
            TwinTypesTests.Save(folder, new AssemblyName("Written"), write);
            string path = Path.Combine(folder, "Written.dll");
            check(path, CompiledCodeSupport.LoadCopy(LoadedCopies.New("Written"), path));
        }, isLoadedFrom);
}
