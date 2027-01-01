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
using Xunit.Abstractions;

namespace Diesis.Proving.Tests;

/// <summary>
/// An array that an object made for a private field of its own, and never gives away, is in no other place. The model of a method that writes to it asks for nothing then. <c>samples/Diesis.Samples.Ways</c> has classes
/// for which that is so, and one class for each way in which it is not.
/// </summary>
public sealed class OwnArraysTests(ITestOutputHelper output)
{
    private const string Own = "Diesis.Samples.Ways.Own", NotOwn = "Diesis.Samples.Ways.NotOwn";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_model_asks_for_nothing_about_arrays_that_only_one_object_has(bool optimized)
        => ForEach(optimized, Own, 8, static (models, method, compiled, arguments) =>
        {
            models.Add(method);
            return Differs(models, method, compiled, arguments) is { } problem ? $"the model {problem}" : null;
        });

    /// <summary>Each of these classes is one for which a rule that knows less would leave the condition out. So the call that it gives shows that the model is wrong without.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_array_that_can_be_in_two_places_is_asked_for(bool optimized)
        => ForEach(optimized, NotOwn, 50, static (models, method, compiled, arguments) =>
        {
            try
            {
                models.Add(method);
                return $"has a model for all calls, and it {Differs(models, method, compiled, arguments) ?? "is right for this one"}";
            }
            catch (NotModeledException problem) when (problem.Construct == MethodTranslator.OnePlace)
            {
                try
                {
                    models.AddWithCondition(method);
                }
                catch (NotModeledException again) when (again.Construct == MethodTranslator.OnePlace)
                {
                    // Nobody can call it with different places.
                    return null;
                }
                return Differs(models, method, compiled, arguments) is null ? "has nothing in two places in this call" : null;
            }
            catch (NotModeledException problem) when (problem.Construct is "a copy of a struct that has an array or object" or "a type with a layout of its own")
            {
                return null;
            }
        });

    /// <summary>
    /// The address of an element leads to the array, and that of a field to the object. In .NET a write through it is a write to what is in the field, so a field from which one gets out has nothing of its own, and the model of
    /// a method that writes to both has its condition.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_address_that_gets_out_gives_the_array_away(bool optimized)
    {
        string path = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(optimized))!, "Diesis.Samples.Ways.dll");
        var context = LoadedCopies.New("addresses");
        Type[] types = [.. context.LoadFromAssemblyPath(path).GetTypes().Where(static t => t.Namespace == "Diesis.Samples.Ways.Addresses" && t.GetMethod("Seen") is not null)];
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var wrong = new List<string>();
        int seen = 0;
        foreach (Type type in types)
        {
            bool isSeen = (bool)type.GetMethod("Seen")!.Invoke(null, null)!;
            if (isSeen) seen++;
            TypeDefinitionHandle there = samples.Metadata.TypeDefinitions.Single(t => samples.NameOf(t) == type.FullName);
            foreach (FieldDefinitionHandle field in samples.Metadata.GetTypeDefinition(there).GetFields())
                if (samples.OwnFields.IsOwn(field) == isSeen) wrong.Add($"{type.Name}.{samples.Metadata.GetString(samples.Metadata.GetFieldDefinition(field).Name)} {(isSeen ? "counts as its own, and others write to it" : "does not count as its own")}");
            CilMethod method = CilMethod.OfType(samples, there).Single(static m => m.Name == "Write");
            var models = new CodeModels();
            models.AddWithCondition(method);
            bool hasCondition = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display).HasConditions;
            if (hasCondition != isSeen) wrong.Add($"the model of {type.Name}.Write {(isSeen ? "asks for nothing" : "asks for different places")}");
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(seen >= 16 && seen < types.Length, $"{seen} of {types.Length}");
    }

    /// <summary>
    /// A method of one of these structs that is called on an element of an array counts as one that lets nobody have the address. A struct may only hand on a reference to itself when it says so with <c>UnscopedRef</c>, and a reference
    /// or a span can only come back in the result. So neither may be there in the .NET that runs, in any method that can be called.
    /// </summary>
    [Fact]
    public void The_structs_whose_methods_only_look_hand_no_address_on()
    {
        Assert.Contains("System.Guid", OwnFields.PlainStructs);
        string[] wrong = [.. OwnFields.PlainStructs.Order(StringComparer.Ordinal).SelectMany(static name => HandsOn(typeof(object).Assembly.GetType(name, throwOnError: true)!).Select(why => $"{name}: {why}"))];
        Assert.True(wrong.Length == 0, string.Join("\n", wrong));
        // The question finds what it asks for.
        Assert.Contains(HandsOn(typeof(GivesItself)), static w => w.Contains(nameof(GivesItself.One), StringComparison.Ordinal));
        Assert.Contains(HandsOn(typeof(GivesItself)), static w => w.Contains(nameof(GivesItself.All), StringComparison.Ordinal));
        Assert.Contains(HandsOn(typeof(ArraySegment<int>)), static w => w.Contains("field", StringComparison.Ordinal));
        Assert.DoesNotContain(HandsOn(typeof(GivesItself)), static w => w.Contains(nameof(GivesItself.Number), StringComparison.Ordinal));
    }

    private static IEnumerable<string> HandsOn(Type type)
    {
        const BindingFlags OfObjects = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
        if (!type.IsValueType) yield return "no struct";
        foreach (FieldInfo field in type.GetFields(OfObjects))
            if (!IsPlain(field.FieldType)) yield return $"the field {field.Name} is no number";
        foreach (MethodInfo method in type.GetMethods(OfObjects))
        {
            // The rule refuses a pointer by itself, such as the one that an IntPtr has for its number.
            if (method.ReturnType.IsByRef || method.ReturnType.IsByRefLike) yield return $"{method.Name} gives a reference or a span";
            // It stands at the method, or at the property that the method belongs to.
            bool says = method.IsDefined(typeof(System.Diagnostics.CodeAnalysis.UnscopedRefAttribute), false)
                || type.GetProperties(OfObjects).Any(p => p.GetAccessors(true).Contains(method) && p.IsDefined(typeof(System.Diagnostics.CodeAnalysis.UnscopedRefAttribute), false));
            if (says) yield return $"{method.Name} may hand a reference to its struct on";
        }

        static bool IsPlain(Type type) => type.IsPrimitive || type.IsEnum
            || (type.IsValueType && !type.IsByRefLike && type.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic) is { Length: > 0 } fields && fields.All(static f => IsPlain(f.FieldType)));
    }

    private struct GivesItself
    {
        private int _one;

        [System.Diagnostics.CodeAnalysis.UnscopedRef]
        public ref int One() => ref _one;

        [System.Diagnostics.CodeAnalysis.UnscopedRef]
        public Span<int> All => new(ref _one);

        public readonly int Number() => _one;
    }

    /// <summary>These are the methods of .NET that count as handing an array on to nobody. When it had one of them, the array is gone as soon as its variable is.</summary>
    [Theory]
    [InlineData("copy")]
    [InlineData("clear")]
    [InlineData("length")]
    [InlineData("first values")]
    [InlineData("nothing")]
    public void What_NET_is_handed_here_it_does_not_keep(string call)
    {
        WeakReference[] arrays = Used(call);
        GC.Collect();
        GC.WaitForPendingFinalizers();
        GC.Collect();
        Assert.All(arrays, static a => Assert.False(a.IsAlive));
        Assert.Empty(Array.Empty<int>());

        [MethodImpl(MethodImplOptions.NoInlining)]
        static WeakReference[] Used(string call)
        {
            int[] one = [1, 2, 3, 4, 5, 6, 7, 8], other = new int[8];
            if (call == "copy") Array.Copy(one, other, 8);
            if (call == "clear") Array.Clear(one);
            if (call == "length") Assert.Equal(8, ((Array)one).Length);
            // The compiler writes a call of RuntimeHelpers.InitializeArray for this one.
            if (call == "first values") other = [8, 7, 6, 5, 4, 3, 2, 1];
            return [new WeakReference(one), new WeakReference(other)];
        }
    }

    /// <summary>With such a method, code of any assembly has a reference to a private field, and no instruction names the field.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_method_that_reaches_private_fields_makes_all_of_them_unknown(bool isThere)
    {
        var written = new PersistedAssemblyBuilder(new AssemblyName("Reached"), typeof(object).Assembly);
        ModuleBuilder module = written.DefineDynamicModule("Reached");
        TypeBuilder type = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        FieldBuilder field = type.DefineField("_one", typeof(int[]), FieldAttributes.Private);
        ILGenerator code = type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldc_I4_2);
        code.Emit(OpCodes.Newarr, typeof(int));
        code.Emit(OpCodes.Stfld, field);
        code.Emit(OpCodes.Ret);
        type.CreateType();
        if (isThere)
        {
            TypeBuilder other = module.DefineType("Other", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract);
            MethodBuilder reach = other.DefineMethod("Reach", MethodAttributes.Public | MethodAttributes.Static, typeof(int[]).MakeByRefType(), [type]);
            reach.SetImplementationFlags(MethodImplAttributes.InternalCall);
            reach.SetCustomAttribute(new CustomAttributeBuilder(typeof(UnsafeAccessorAttribute).GetConstructor([typeof(UnsafeAccessorKind)])!, [UnsafeAccessorKind.Field],
                [typeof(UnsafeAccessorAttribute).GetProperty(nameof(UnsafeAccessorAttribute.Name))!], ["_one"]));
            other.CreateType();
        }

        string path = Path.Combine(Directory.CreateTempSubdirectory().FullName, "Reached.dll");
        try
        {
            written.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly read = library.Open(path);
            Assert.Equal(!isThere, read.OwnFields.IsOwn(read.Metadata.FieldDefinitions.Single()));
        }
        finally
        {
            Directory.Delete(Path.GetDirectoryName(path)!, recursive: true);
        }
    }

    /// <summary>C# writes no <c>fault</c> block here. It runs when there is an exception, after the condition further out was asked.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_fault_block_has_what_a_condition_further_out_took(bool isTaken) => Assert.Equal(!isTaken, IsOwn("_one", module =>
    {
        TypeBuilder type = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        FieldBuilder one = type.DefineField("_one", typeof(int[]), FieldAttributes.Private);
        FieldBuilder box = type.DefineField("Box", typeof(int[]), FieldAttributes.Public | FieldAttributes.Static);
        ILGenerator code = type.DefineMethod("Give", MethodAttributes.Public, typeof(void), [typeof(int)]).GetILGenerator();
        LocalBuilder next = code.DeclareLocal(typeof(int[]));
        code.BeginExceptionBlock();
        code.BeginExceptionBlock();
        code.Emit(OpCodes.Ldc_I4_1);
        code.Emit(OpCodes.Ldarg_1);
        code.Emit(OpCodes.Div);
        code.Emit(OpCodes.Pop);
        code.BeginFaultBlock();
        code.Emit(OpCodes.Ldloc, next);
        code.Emit(OpCodes.Stsfld, box);
        code.EndExceptionBlock();
        code.BeginExceptFilterBlock();
        code.Emit(OpCodes.Pop);
        if (isTaken)
        {
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldfld, one);
            code.Emit(OpCodes.Stloc, next);
        }
        code.Emit(OpCodes.Ldc_I4_0);
        code.BeginCatchBlock(null!);
        code.Emit(OpCodes.Pop);
        code.EndExceptionBlock();
        code.Emit(OpCodes.Ret);
        type.CreateType();
    }));

    /// <summary>In CIL a method with any name can be the finalizer, which has the object when nobody else has it any more.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_finalizer_with_another_name_is_one(bool isFinalizer) => Assert.Equal(!isFinalizer, IsOwn("_part", module =>
    {
        TypeBuilder part = module.DefineType("Part", TypeAttributes.Public | TypeAttributes.Sealed);
        ConstructorBuilder made = part.DefineDefaultConstructor(MethodAttributes.Public);
        FieldBuilder last = part.DefineField("Last", part, FieldAttributes.Public | FieldAttributes.Static);
        MethodBuilder end = part.DefineMethod("End", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.NewSlot | MethodAttributes.HideBySig, typeof(void), []);
        ILGenerator code = end.GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Stsfld, last);
        code.Emit(OpCodes.Ret);
        if (isFinalizer) part.DefineMethodOverride(end, typeof(object).GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic)!);
        part.CreateType();

        TypeBuilder type = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        FieldBuilder field = type.DefineField("_part", part, FieldAttributes.Private);
        code = type.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, []).GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Newobj, made);
        code.Emit(OpCodes.Stfld, field);
        code.Emit(OpCodes.Ret);
        type.CreateType();
    }));

    /// <summary>What tells only people and tools about a field gives the array to nobody. A serializer reads the others, and can put one array into two fields.</summary>
    [Theory]
    [InlineData(typeof(System.ComponentModel.DescriptionAttribute), true)]
    [InlineData(typeof(System.Runtime.Versioning.SupportedOSPlatformAttribute), true)]
    [InlineData(typeof(System.Runtime.Versioning.UnsupportedOSPlatformAttribute), true)]
    [InlineData(typeof(ObsoleteAttribute), true)]
    [InlineData(typeof(System.ComponentModel.DefaultValueAttribute), false)]
    [InlineData(typeof(System.Xml.Serialization.XmlElementAttribute), false)]
    public void An_attribute_for_tools_leaves_an_array_alone(Type attribute, bool isLeftAlone) => Assert.Equal(isLeftAlone, IsOwn("_one", module =>
    {
        TypeBuilder type = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        FieldBuilder one = type.DefineField("_one", typeof(int[]), FieldAttributes.Private);
        one.SetCustomAttribute(new CustomAttributeBuilder(attribute.GetConstructor([typeof(string)])!, ["linux"]));
        type.CreateType();
    }));

    /// <summary>In CIL the fields of a type can have one name and different types, and a name that does not say which definition is meant is one for both.</summary>
    [Theory]
    [InlineData("_other")]
    [InlineData("_one")]
    public void One_of_two_fields_with_the_same_name_is_not_known(string other) => Assert.Equal(other != "_one", IsOwn("_one", module =>
    {
        TypeBuilder type = module.DefineType("Owner", TypeAttributes.Public | TypeAttributes.Sealed);
        GenericTypeParameterBuilder[] of = type.DefineGenericParameters("T");
        type.DefineField(other, typeof(string), FieldAttributes.Private);
        FieldBuilder one = type.DefineField("_one", typeof(int[]), FieldAttributes.Private);
        FieldBuilder plain = type.DefineField("_plain", typeof(int[]), FieldAttributes.Private);
        ILGenerator code = type.DefineMethod("All", MethodAttributes.Public, typeof(int[]), []).GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        // With two of them, a method gives one away. With one, it gives another field away.
        code.Emit(OpCodes.Ldfld, TypeBuilder.GetField(type.MakeGenericType(of), other == "_one" ? one : plain));
        code.Emit(OpCodes.Ret);
        type.CreateType();
    }));

    /// <summary>Whether a field with an array or an object counts as one of which nobody else has it, in an assembly that is written here.</summary>
    private static bool IsOwn(string field, Action<ModuleBuilder> write)
    {
        var written = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
        write(written.DefineDynamicModule("Written"));
        string path = Path.Combine(Directory.CreateTempSubdirectory().FullName, "Written.dll");
        try
        {
            written.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly read = library.Open(path);
            return read.OwnFields.IsOwn(read.Metadata.FieldDefinitions.Last(f => read.Metadata.StringComparer.Equals(read.Metadata.GetFieldDefinition(f).Name, field)));
        }
        finally
        {
            Directory.Delete(Path.GetDirectoryName(path)!, recursive: true);
        }
    }

    private void ForEach(bool optimized, string kind, int atLeast, Func<CodeModels, CilMethod, MethodInfo, object[], string?> problemOf)
    {
        string path = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(optimized))!, "Diesis.Samples.Ways.dll");
        var context = LoadedCopies.New("own");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var wrong = new List<string>();
        int count = 0;
        foreach (Type type in loaded.GetTypes().Where(t => t.Namespace == kind && t.GetMethod("Call", BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly) is not null && !t.IsGenericType))
        {
            count++;
            CilMethod method = CilMethod.OfType(samples, samples.Metadata.TypeDefinitions.Single(t => samples.NameOf(t) == type.FullName)).Single(static m => m.Name == "Write");
            string? problem;
            try
            {
                problem = problemOf(new CodeModels(), method, type.GetMethod("Write")!, (object[])type.GetMethod("Call")!.Invoke(null, null)!);
            }
            catch (NotModeledException refused)
            {
                problem = $"has no model: {refused.Construct}";
            }
            output.WriteLine($"{type.Name}: {problem ?? "as it should be"}");
            if (problem is not null) wrong.Add($"{type.Name}: {problem}");
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assert.True(count >= atLeast, $"{count} classes");
    }

    /// <summary>What the model says and the compiled method does not do, for one call.</summary>
    private static string? Differs(CodeModels models, CilMethod method, MethodInfo compiled, object[] arguments)
    {
        MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
        object?[] some = CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(1), 1).First();
        int next = 0;
        string? changed = null;
        (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, some, place => changed = place, instead: _ => arguments[next++]);
        if (new ModelRunner(models).Agrees(model, given, result, exception, out string ends)) return changed is null ? null : $"does not say that {changed} changes";
        return $"{ends}, and the method {exception ?? "gives something else"}";
    }
}
