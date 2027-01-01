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
            else Assert.Equal("a result that is null", Reason(path, "User.None"));
        });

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
            Assert.Equal("a value of another type than its place", Reason(path, "User.Use"));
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

    private static MethodBuilder Method(TypeBuilder type, string name, MethodAttributes attributes, Type gives, Type[] takes, params object[] code)
    {
        MethodBuilder method = type.DefineMethod(name, attributes, gives, takes);
        Write(method.GetILGenerator(), code is [.., OpCode last] && last == OpCodes.Throw ? code : [.. code, OpCodes.Ret]);
        return method;
    }

    private static void Write(ILGenerator code, IEnumerable<object> instructions)
    {
        foreach (object one in instructions)
        {
            switch (one)
            {
                case OpCode alone: code.Emit(alone); break;
                case (OpCode operation, int number): code.Emit(operation, number); break;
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

    private static string Reason(string path, string method) => Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, method)).Construct;

    private static void Check(Action<ModuleBuilder> write, Action<string, Assembly> check)
    {
        var written = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
        write(written.DefineDynamicModule("Written"));
        string path = Path.Combine(Directory.CreateTempSubdirectory().FullName, "Written.dll");
        var context = LoadedCopies.New("Written");
        try
        {
            written.Save(path);
            check(path, CompiledCodeSupport.LoadCopy(context, path));
        }
        finally
        {
            Directory.Delete(Path.GetDirectoryName(path)!, recursive: true);
        }
    }
}
