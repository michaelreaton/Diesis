// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;

// Code that nobody has seen can derive from the samples here and write to their fields as well. What a model may say of an assembly with such a friend is less.
[assembly: InternalsVisibleTo("MadeUp")]

namespace Diesis.Proving.Tests;

/// <summary>Classes that are written while the tests run. So no model can have heard of them, and one for any class has to be right for them as well.</summary>
public sealed class MadeUpClasses : IDisposable
{
    private const string Space = "MadeUp";

    private readonly string _folder = Directory.CreateTempSubdirectory("diesis-classes-").FullName;

    public MadeUpClasses()
    {
        File = Path.Combine(_folder, Space + ".dll");
        var written = new PersistedAssemblyBuilder(new AssemblyName(Space), typeof(object).Assembly);
        ModuleBuilder module = written.DefineDynamicModule(Space);
        TypeBuilder plain = Class("Plain", typeof(object));
        plain.DefineField("One", typeof(int), FieldAttributes.Public);
        // `where T : struct, IJoins<int>`, in an assembly without such a struct.
        MethodBuilder joining = plain.DefineMethod(ForJoining, MethodAttributes.Public | MethodAttributes.Static, typeof(void), Type.EmptyTypes);
        GenericTypeParameterBuilder asked = joining.DefineGenericParameters("T")[0];
        asked.SetGenericParameterAttributes(GenericParameterAttributes.NotNullableValueTypeConstraint | GenericParameterAttributes.DefaultConstructorConstraint);
        asked.SetInterfaceConstraints(typeof(AnyStructSamples.IJoins<int>));
        joining.GetILGenerator().Emit(OpCodes.Ret);
        plain.CreateType();
        Class("BelowPlain", plain, TypeAttributes.Sealed).CreateType();
        // It is written like a class of the samples, and is another one.
        module.DefineType(typeof(AnyClassSamples.Small).FullName!.Replace('+', '.'), TypeAttributes.Public, typeof(object)).CreateType();
        EqualToAll(Class("EqualToAll", typeof(object)));
        Thing(Class("Thing", typeof(object)));
        written.Save(File);
        // From its bytes, so that the folder can go again.
        Loaded = Assembly.Load(System.IO.File.ReadAllBytes(File));
        Types = Loaded.GetTypes();
        Library = CodeLibrary.Beside(typeof(AnyClassSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));
        Library.Open(File);

        TypeBuilder Class(string name, Type above, TypeAttributes more = 0)
        {
            TypeBuilder made = module.DefineType($"{Space}.{name}", TypeAttributes.Public | more, above);
            made.DefineDefaultConstructor(MethodAttributes.Public);
            return made;
        }
    }

    /// <summary>The name of a method that asks for a struct with an interface of the samples.</summary>
    public const string ForJoining = "ForJoining";

    public string File { get; }

    /// <summary>The code of the samples and of these classes.</summary>
    internal CodeLibrary Library { get; }

    /// <summary>The assembly of the samples. A file that is opened again is read again, and its methods are other ones then, of which nothing is known yet.</summary>
    internal CodeAssembly Samples => field ??= Library.Open(typeof(AnyClassSamples).Assembly.Location);

    public Assembly Loaded { get; }

    public Type[] Types { get; }

    /// <summary>It says of any two that they are equal, by the interface and as an object.</summary>
    private static void EqualToAll(TypeBuilder made)
    {
        Type own = typeof(IEquatable<>).MakeGenericType(made);
        made.AddInterfaceImplementation(own);
        MethodBuilder equals = Returning(made, nameof(IEquatable<>.Equals), 1, MethodAttributes.Public | MethodAttributes.NewSlot, typeof(bool), made);
        made.DefineMethodOverride(equals, TypeBuilder.GetMethod(own, typeof(IEquatable<>).GetMethod(nameof(IEquatable<>.Equals))!));
        Returning(made, nameof(Equals), 1, MethodAttributes.Public, typeof(bool), typeof(object));
        Returning(made, nameof(GetHashCode), 0, MethodAttributes.Public, typeof(int));
        made.CreateType();
    }

    /// <summary>
    /// It has two interfaces of the samples. For one method of the first it has the body that stands there, and the other one gives another number each time. By the second one it keeps what it is given, and changes it later.
    /// </summary>
    private static void Thing(TypeBuilder made)
    {
        made.AddInterfaceImplementation(typeof(AnyClassSamples.IThing));
        FieldBuilder asked = made.DefineField("Asked", typeof(int), FieldAttributes.Public);
        ILGenerator code = Written(made, nameof(AnyClassSamples.IThing.Size), typeof(int));
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldfld, asked);
        code.Emit(OpCodes.Ldc_I4_1);
        code.Emit(OpCodes.Add);
        code.Emit(OpCodes.Stfld, asked);
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldfld, asked);
        code.Emit(OpCodes.Ret);

        made.AddInterfaceImplementation(typeof(AnyClassSamples.IKeeper));
        FieldBuilder kept = made.DefineField("Kept", typeof(int[]), FieldAttributes.Public);
        code = Written(made, nameof(AnyClassSamples.IKeeper.Keep), typeof(void), typeof(int[]));
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldarg_1);
        code.Emit(OpCodes.Stfld, kept);
        code.Emit(OpCodes.Ret);
        code = Written(made, nameof(AnyClassSamples.IKeeper.Use), typeof(void));
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldfld, kept);
        code.Emit(OpCodes.Ldc_I4_0);
        code.Emit(OpCodes.Ldc_I4, 9);
        code.Emit(OpCodes.Stelem_I4);
        code.Emit(OpCodes.Ret);
        made.CreateType();
    }

    private static ILGenerator Written(TypeBuilder on, string name, Type result, params Type[] parameters)
        => on.DefineMethod(name, MethodAttributes.Public | MethodAttributes.NewSlot | MethodAttributes.Virtual | MethodAttributes.HideBySig, result, parameters).GetILGenerator();

    private static MethodBuilder Returning(TypeBuilder on, string name, int number, MethodAttributes attributes, Type result, params Type[] parameters)
    {
        MethodBuilder made = on.DefineMethod(name, attributes | MethodAttributes.Virtual | MethodAttributes.HideBySig, result, parameters);
        ILGenerator code = made.GetILGenerator();
        code.Emit(OpCodes.Ldc_I4, number);
        code.Emit(OpCodes.Ret);
        return made;
    }

    public void Dispose()
    {
        Library.Dispose();
        Directory.Delete(_folder, recursive: true);
    }
}
