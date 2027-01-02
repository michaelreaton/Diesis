// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;

namespace Diesis.Samples.OldTests;

/// <summary>Old tests that look at something of the project for which no method of it runs.</summary>
internal static class ByName
{
    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;

    private static Type NeverWritten => Type.GetType("Diesis.Samples.NeverWritten, Diesis.Samples", throwOnError: true)!;

    public static void StaticField() => Is(0, NeverWritten.InvokeMember("Number", BindingFlags.GetField | BindingFlags.Public | BindingFlags.Static, null, null, null));

    public static void NamesOfAnEnum() => Is(2, Enum.GetNames(Type.GetType("Diesis.Samples.Grade, Diesis.Samples", throwOnError: true)!).Length);

    /// <summary>The method that reads the field stands beside this one, and no code leads there.</summary>
    public static void FieldBeside() => Is(0, typeof(ByName).GetMethod(nameof(Read), All)!.Invoke(null, []));

    private static int Read() => Samples.NeverWritten.Number;

    /// <summary>.NET makes the attribute of a type when somebody asks for it.</summary>
    public static void Attribute() => Is(1, typeof(ILabelled).GetCustomAttributes(inherit: false).Length);

    public static void OfAnotherFile()
        => Is(0, new AssemblyLoadContext("another file").LoadFromAssemblyPath(Path.Combine(AppContext.BaseDirectory, "samples", "plain", "Diesis.Samples.dll")).GetType("Diesis.Samples.NeverWritten")!.GetField("Number")!.GetValue(null));

    public static void OfBytes() => Is(1, Assembly.Load(File.ReadAllBytes(Assembly.Load("Diesis.Samples").Location)).GetType("Diesis.Samples.NeverWritten")!.GetFields().Length);

    /// <summary>.NET forgets these types when nobody has them any more, and there is no file that could be missing.</summary>
    public static void WrittenAndUnloaded()
    {
        ModuleBuilder written = AssemblyBuilder.DefineDynamicAssembly(new AssemblyName("Written"), AssemblyBuilderAccess.RunAndCollect).DefineDynamicModule("Written");
        foreach (int i in Enumerable.Range(0, 20)) OldTests.Require(Activator.CreateInstance(written.DefineType($"Type{i}", TypeAttributes.Public).CreateType()) is not null);
        OldTests.Sign();
    }

    // In each of these the code names a type of the project, and .NET loads it for that. Nothing of it runs, and nothing looks at it.

    /// <summary>With the exception it loads the one above it.</summary>
    public static void TypeInACatch()
    {
        try
        {
            throw new InvalidOperationException();
        }
        catch (LeakException)
        {
            return;
        }
        catch (InvalidOperationException)
        {
            OldTests.Sign();
        }
    }

    public static void TypeOfALocal()
    {
        Grade grade = Grade.Low;
        foreach (int i in Enumerable.Range(0, 3))
            if (i == 2) grade = Grade.High;
        Is(7, (int)grade);
    }

    public static void TypeOfAParameter() => Is(0, typeof(ByName).GetMethod(nameof(NumberOf), All)!.Invoke(null, [null]));

    private static int NumberOf(Grade grade) => (int)grade;

    public static void TypeOfAField() => Is(3, new Graded(3).Number);

    public static void CallThatIsNotMade() => Is(0, typeof(ByName).GetMethod(nameof(MidpointOrNot), All)!.Invoke(null, [false]));

    private static int MidpointOrNot(bool calls) => calls ? Integers.Midpoint(1, 2) : 0;

    // In each of these a method of the class runs, so its name says nothing more.

    public static void FieldOfAnObject() => OfACounter(static counter => counter.GetType().GetField("Count")!.GetValue(counter));

    public static void FieldAsAMember() => OfACounter(static counter => counter.GetType().InvokeMember("Count", BindingFlags.GetField | BindingFlags.Public | BindingFlags.Instance, null, counter, null));

    public static void FieldOfAnAccessor() => OfACounter(static counter => Count(counter));

    public static void FieldInWrittenCode() => OfACounter(static counter =>
    {
        var read = new DynamicMethod("read", typeof(int), [typeof(object)]);
        ILGenerator code = read.GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ldfld, counter.GetType().GetField("Count")!);
        code.Emit(OpCodes.Ret);
        return read.Invoke(null, [counter]);
    });

    public static void NoFieldInWrittenCode() => OfACounter(static _ =>
    {
        var one = new DynamicMethod("one", typeof(int), []);
        ILGenerator code = one.GetILGenerator();
        code.Emit(OpCodes.Ldc_I4_1);
        code.Emit(OpCodes.Ret);
        return one.Invoke(null, []);
    });

    /// <summary>The compiler makes a class with a field for the function in there.</summary>
    public static void FieldBesideAFunction() => OfACounter(static counter =>
    {
        object added = counter.GetType().Assembly.GetType("Diesis.Samples.Queries")!.GetMethod("Added")!.Invoke(null, [new int[1]])!;
        return (int)added + (int)counter.GetType().GetField("Count")!.GetValue(counter)!;
    });

    /// <summary>To compare these two, .NET reads their fields and no others.</summary>
    public static void FieldsOfTwoStructs() => OfACounter(static _ => new Two(1, "text").Equals(new Two(1, "text")) ? 1 : 0);

    /// <summary>An accessor for a method runs it.</summary>
    public static void MethodOfAnAccessor() => OfACounter(static counter => Next(counter) - 1);

    private static void OfACounter(Func<object, object?> one)
    {
        object counter = Activator.CreateInstance(Type.GetType("Diesis.Samples.Counter, Diesis.Samples", throwOnError: true)!)!;
        counter.GetType().GetMethod("Next")!.Invoke(counter, []);
        Is(1, one(counter));
    }

    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "Count")]
    private static extern ref int Count([UnsafeAccessorType("Diesis.Samples.Counter, Diesis.Samples")] object of);

    [UnsafeAccessor(UnsafeAccessorKind.Method, Name = "Next")]
    private static extern int Next([UnsafeAccessorType("Diesis.Samples.Counter, Diesis.Samples")] object of);

    private static void Is(int expected, object? found)
    {
        OldTests.Sign();
        OldTests.Require(found is int number && number == expected);
    }

    [Label("for a test")]
    private interface ILabelled;

    private sealed class Graded(int number)
    {
        public int Number => number;

        /// <summary>No code that runs names the type of it. For the size of the object .NET loads it.</summary>
        public Grade Grade { get; set; }
    }

    private readonly struct Two(int number, string text)
    {
        private readonly int _number = number;
        private readonly string _text = text;

        public override string ToString() => $"{_number} {_text}";
    }
}
