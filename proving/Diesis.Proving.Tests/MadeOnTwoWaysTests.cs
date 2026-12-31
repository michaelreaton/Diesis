// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that make one object on one way and another one on another way. Both get the same number, since both are the next object of the same memory. What the first one is says nothing of the second.</summary>
internal static class MadeOnTwoWaysSamples
{
    public abstract class Animal
    {
        public abstract int Legs();
    }

    public sealed class Dog : Animal
    {
        public override int Legs() => 4;
    }

    public sealed class Bird : Animal
    {
        public override int Legs() => 2;
    }

    public static int CallsTheOneOrTheOther(bool isDog)
    {
        Animal animal = isDog ? new Dog() : new Bird();
        return animal.Legs();
    }

    public static int AsksWhichItIs(bool isDog)
    {
        object animal = isDog ? new Dog() : new Bird();
        return animal is Dog ? 1 : animal is Bird ? 2 : 3;
    }

    public static bool AsksForTheType(bool isDog)
    {
        object animal = isDog ? new Dog() : new Bird();
        return animal.GetType() == typeof(Dog);
    }

    public static int CallsOnEachWay(int number)
    {
        int legs = 0;
        for (int i = 0; i < (number & 3); i++)
        {
            Animal dog = new Dog();
            legs += dog.Legs();
        }
        Animal bird = new Bird();
        return (legs * 10) + bird.Legs();
    }

    public static int CountsAnArrayAndThenAList(int number)
    {
        int count = 0;
        for (int i = 0; i < 3; i++)
        {
            IReadOnlyList<int> array = new int[2];
            count += array.Count;
        }
        var list = new List<int> { number, 1, 2 };
        return (count * 10) + list.Count;
    }

    public static int CatchesTheOneOrTheOther(int number)
    {
        try
        {
            if (number < 0) throw new ArgumentException("too small");
            return 10 / number;
        }
        catch (Exception e)
        {
            return e is ArgumentException ? -1 : e is DivideByZeroException ? -2 : -3;
        }
    }

    public static int RunsTheOneOrTheOther(int number)
    {
        int more = number / 2;
        Func<int, int> chosen = number > 5 ? n => n + more : n => n - more;
        return chosen(100);
    }
}

/// <summary>What a model with one memory knows of an object that a method has made on one of its ways. It is known on that way, and where ways meet only when all of them say the same.</summary>
public sealed class MadeOnTwoWaysTests : IDisposable
{
    private readonly Assembly _loaded = typeof(MadeOnTwoWaysSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(MadeOnTwoWaysSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. Methods().Select(static m => m.Name)];

    private static IEnumerable<MethodInfo> Methods() => typeof(MadeOnTwoWaysSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    [Theory, MemberData(nameof(Names))]
    public void An_object_is_of_the_class_that_its_own_way_has_made(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        CodeAssembly assembly = _library.Open(_loaded.Location);
        CilMethod compiled = CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);
        CodeModels.InMemoryWithCallees(compiled);
        MethodModel model = CodeModels.InMemoryOf(compiled);
        var runs = new MemoryRuns(_library, _loaded);
        foreach (object given in method.GetParameters()[0].ParameterType == typeof(bool) ? new object[] { false, true } : [-3, 0, 1, 2, 3, 5, 6, 7, 100])
        {
            (MemoryRunOutcome outcome, string about) = runs.Compare(model, new RealCall(method), [given]);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}({given}): {outcome} {about}");
        }
    }
}
