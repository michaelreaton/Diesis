// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Proving;

/// <summary>
/// What a test framework runs around a test, such as a method with <c>[SetUp]</c>. In a process of its own the old test runs without the framework. So <c>Otherwise</c> has to call each of these, or nobody knows whether the test
/// does the same there.
/// </summary>
/// <param name="test">The old test.</param>
/// <param name="ran">Whether a method ran.</param>
/// <param name="code">The code that is loaded here.</param>
internal sealed class AroundATest(Action<string> test, Func<MethodBase, bool> ran, LoadedCode code)
{
    // A method with one of these is a test, and no part of another one.
    private static readonly string[] s_tests = ["Xunit.FactAttribute", "Xunit.v3.IFactAttribute", "NUnit.Framework.Interfaces.ITestBuilder", "NUnit.Framework.Interfaces.ISimpleTestBuilder",
        "Microsoft.VisualStudio.TestTools.UnitTesting.TestMethodAttribute", "TUnit.Core.BaseTestAttribute"];

    // A mark of one of these kinds is asked before and after a test.
    private static readonly string[] s_around = ["Xunit.Sdk.BeforeAfterTestAttribute", "Xunit.v3.IBeforeAfterTestAttribute", "NUnit.Framework.ITestAction", "NUnit.Framework.Interfaces.ICommandWrapper"];

    // These stand in one class and count for the tests of all.
    private static readonly string[] s_forAll = ["AssemblyInitializeAttribute", "AssemblyCleanupAttribute", "GlobalTestInitializeAttribute", "GlobalTestCleanupAttribute", "BeforeEveryAttribute", "AfterEveryAttribute"];

    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    private readonly Type _home = Written(test.Method.DeclaringType!);

    /// <exception cref="CodeNotReadException">There is something that did not run.</exception>
    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public void RequireNothing()
    {
        if (Missing().FirstOrDefault() is { } missing)
            throw new CodeNotReadException($"Otherwise does not run {missing}. A test framework does that around a test, so nobody knows whether the old test does the same without it. Let Otherwise do that too, "
                + "as in static _ => { var tests = new PricingTests(); tests.SetUp(); tests.OldTest(); }, or put the claim and the old test into a class without it.");
    }

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private IEnumerable<string> Missing()
    {
        // The class of the object can stand in another project than the test that it has from a class above it.
        Assembly[] tests = [.. new[] { test.Target?.GetType().Assembly, test.Method.Module.Assembly }.OfType<Assembly>().Distinct()];
        Type[] all = [.. tests.SelectMany(static a => a.GetTypes())];
        CustomAttributeData[] forAll = [.. tests.SelectMany(static a => a.CustomAttributes)];
        MethodInfo[] called = [.. all.SelectMany(static t => t.GetMethods(All | BindingFlags.DeclaredOnly)).Where(m => ran(m))];
        // The framework makes an object of the class with the claim. Which of the others are test classes cannot be seen when the old tests have lost their marks, so all count.
        Type[] classes = [.. called.Select(static m => Written(m.DeclaringType!)).Append(_home).Append(test.Target is { } self ? Written(self.GetType()) : _home).Distinct()];

        foreach (Type type in all)
        {
            bool isForOthers = type.CustomAttributes.Any(static a => a.AttributeType.FullName == "NUnit.Framework.SetUpFixtureAttribute") && classes.Any(c => $"{c.Namespace}.".StartsWith(type.Namespace + ".", StringComparison.Ordinal));
            foreach (MethodInfo method in type.GetMethods(All | BindingFlags.DeclaredOnly))
                if (!ran(method) && (isForOthers ? IsForAFramework(method) : method.CustomAttributes.Any(static a => s_forAll.Contains(a.AttributeType.Name) && !IsOfDotnet(a.AttributeType)))) yield return Name(method);
        }
        foreach (Type type in classes)
        {
            // One that is overridden is not among these, and the framework does not call it either.
            foreach (MethodInfo method in type.GetMethods(All | BindingFlags.FlattenHierarchy))
                if (!ran(method) && IsForAFramework(method)) yield return Name(method);
            foreach (Type one in type.IsInterface ? [] : type.GetInterfaces().Where(i => i == typeof(IDisposable) || i == typeof(IAsyncDisposable) || IsOfAPackage(i, type)))
                foreach (MethodInfo method in type.GetInterfaceMap(one).TargetMethods)
                    if (!ran(method)) yield return Name(method);
        }
        foreach (Type fixture in classes.SelectMany(Fixtures).Concat(forAll.Where(static a => a.AttributeType.FullName == "Xunit.AssemblyFixtureAttribute").SelectMany(static a => a.ConstructorArguments).Select(static a => a.Value).OfType<Type>()))
            if (!fixture.GetConstructors(All).Any(c => ran(c))) yield return $"the constructor of {fixture.Name}";
        // The compiler gives a lambda the name of the method around it.
        IEnumerable<MemberInfo> marked = [.. classes, .. called, .. _home.GetMethods(All).Where(m => test.Method.Name.StartsWith($"<{m.Name}>", StringComparison.Ordinal))];
        foreach (Type mark in marked.SelectMany(static m => m.GetCustomAttributesData()).Concat(forAll).Select(static a => a.AttributeType))
            if (Above(mark).Any(static t => s_around.Contains(t.FullName))) yield return $"[{mark.Name}]";
        // xUnit has no [SetUp]: the constructor of a test class is one.
        for (Type? type = _home; type is not null && !IsOfDotnet(type); type = type.BaseType)
        {
            ConstructorInfo[] constructors = type.GetConstructors(All & ~BindingFlags.Static);
            if (constructors.Length > 0 && !constructors.Any(c => ran(c)) && !constructors.All(OnlyKeeps)) yield return $"the constructor of {type.Name}";
        }
    }

    /// <summary>
    /// Whether a method that ran only makes the object of the test. Its class can stand in another project than the test that it has from a class above it, and is no more a part of what is tested there.
    /// </summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public bool OnlyMakesTheObject(CilMethod method)
    {
        Type? type = test.Target?.GetType();
        return type is not null && type.Module.ModuleVersionId == method.Assembly.ModuleId && type.GetConstructors(All).FirstOrDefault(c => c.MetadataToken == MetadataTokens.GetToken(method.Handle)) is { } made && OnlyKeeps(made);
    }

    /// <summary>Whether a constructor only fills the fields of its object, with what it is given and with objects of .NET. An old test that does not have this object sees nothing of that.</summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private bool OnlyKeeps(ConstructorInfo constructor)
    {
        CilMethod read = code.MethodOf(constructor);
        return read.Address != 0 && CilCode.Read(read.Assembly.BodyAt(read.Address).GetILReader(), read.Display).All(i => i.Operation switch
        {
            ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Dup or ILOpCode.Ldnull or ILOpCode.Ldstr or ILOpCode.Stfld or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3) or ILOpCode.Ldarg_s or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8) => true,
            // The classes above this one are looked at by themselves.
            ILOpCode.Call or ILOpCode.Newobj => constructor.Module.ResolveMethod(unchecked((int)i.Operand), constructor.DeclaringType!.GetGenericArguments(), []) is ConstructorInfo other && (i.Operation == ILOpCode.Call || IsOfDotnet(other.DeclaringType!)),
            _ => false,
        });
    }

    private static string Name(MethodInfo method) => $"{method.DeclaringType!.Name}.{method.Name}";

    /// <summary>The class that a person has written, for one that the compiler has made for a lambda or an iterator in it.</summary>
    private static Type Written(Type type)
    {
        while (type.DeclaringType is { } around && (type.Name.StartsWith('<') || type.IsDefined(typeof(CompilerGeneratedAttribute), inherit: false))) type = around;
        return type;
    }

    /// <summary>Whether a method has a mark of a package and is no test itself. Nobody asks whether that package is a test framework.</summary>
    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static bool IsForAFramework(MethodInfo method)
    {
        // A method that overrides another has its marks, too.
        Type[] marks = [.. method.CustomAttributes.Concat(method.GetBaseDefinition().CustomAttributes).SelectMany(static a => Above(a.AttributeType))];
        return marks.Any(m => IsOfAPackage(m, method.DeclaringType!)) && !marks.Any(static m => s_tests.Contains(m.FullName));
    }

    /// <summary>What xUnit makes once for a class: for <c>IClassFixture</c>, and for the collection that it names.</summary>
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static IEnumerable<Type> Fixtures(Type type)
    {
        IEnumerable<Type> from = [type];
        if (type.GetCustomAttributesData().FirstOrDefault(static a => a.AttributeType.FullName?.StartsWith("Xunit.CollectionAttribute", StringComparison.Ordinal) == true) is { } collection)
        {
            object?[] named = [.. collection.ConstructorArguments.Select(static a => a.Value), .. collection.AttributeType.GetGenericArguments()];
            from = from.Concat(type.Assembly.GetTypes().Where(t => named.Contains(t)
                || t.CustomAttributes.Any(a => a.AttributeType.FullName == "Xunit.CollectionDefinitionAttribute" && a.ConstructorArguments.Any(n => named.Contains(n.Value)))));
        }
        return from.SelectMany(static t => t.GetInterfaces()).Where(static i => i is { Namespace: "Xunit", Name: "IClassFixture`1" or "ICollectionFixture`1" }).Select(static i => i.GetGenericArguments()[0]);
    }

    /// <summary>A type with all above it.</summary>
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static IEnumerable<Type> Above(Type type)
    {
        for (Type? at = type; at is not null; at = at.BaseType) yield return at;
        foreach (Type one in type.GetInterfaces()) yield return one;
    }

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    private static bool IsOfAPackage(Type type, Type user) => type.Assembly != user.Assembly && !IsOfDotnet(type);

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    private static bool IsOfDotnet(Type type) => type.Assembly.Location.StartsWith(RuntimeEnvironment.GetRuntimeDirectory(), StringComparison.Ordinal);
}
