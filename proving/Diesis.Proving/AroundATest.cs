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
/// What a test framework runs around a test, such as a method with <c>[SetUp]</c>. Neither the code of the old test says that, nor does it happen in a process of its own. So <c>Otherwise</c> has to call each of these, or nobody
/// knows whether the test does the same there.
/// </summary>
/// <param name="test">The method of the old test.</param>
/// <param name="self">The class of its object, or null without one.</param>
/// <param name="ran">Whether a method ran, or has been followed in the code.</param>
/// <param name="code">The code that is loaded here.</param>
/// <param name="isProject">Whether an assembly is part of the project. No framework knows an interface of that.</param>
internal sealed class AroundATest(MethodInfo test, Type? self, Func<MethodBase, bool> ran, LoadedCode code, Func<Assembly, bool>? isProject = null)
{
    /// <param name="test">The old test.</param>
    /// <param name="ran">Whether a method ran.</param>
    /// <param name="code">The code that is loaded here.</param>
    public AroundATest(Action<string> test, Func<MethodBase, bool> ran, LoadedCode code) : this(test.Method, test.Target?.GetType(), ran, code)
    {
    }

    // What a framework does for a mark. BringsData is for a test with data from a member that the mark names. IsCalled is for a method that runs for the tests of its class, and IsCalledForAll for those of all classes.
    // OnlySays is for something that nothing runs for, such as when to leave a test out. And Unknown is every mark that the list below does not have.
    private enum Mark { Unknown, OnlySays, IsTest, BringsData, IsCalled, IsCalledForAll }

    // What is known of each framework. A mark stands here only for itself: one that is derived from it can do anything.
    private static readonly Dictionary<string, Mark> s_known = new (string Framework, Mark Mark, string Names)[]
    {
        ("Xunit", Mark.IsTest, "Fact Theory"), ("Xunit", Mark.BringsData, "MemberData"),
        ("Xunit", Mark.OnlySays, "InlineData Trait AssemblyTrait Collection CollectionDefinition CollectionBehavior AssemblyFixture CaptureConsole CaptureTrace"),
        ("NUnit.Framework", Mark.IsTest, "Test TestCase"), ("NUnit.Framework", Mark.BringsData, "TestCaseSource ValueSource"), ("NUnit.Framework", Mark.IsCalled, "SetUp TearDown OneTimeSetUp OneTimeTearDown"),
        ("NUnit.Framework", Mark.OnlySays, "TestFixture SetUpFixture Category Author Description Property TestOf Order Explicit Ignore Culture Platform Parallelizable NonParallelizable LevelOfParallelism FixtureLifeCycle Values Range Random Combinatorial Pairwise Sequential"),
        ("Microsoft.VisualStudio.TestTools.UnitTesting", Mark.IsTest, "TestMethod DataTestMethod"), ("Microsoft.VisualStudio.TestTools.UnitTesting", Mark.BringsData, "DynamicData"),
        ("Microsoft.VisualStudio.TestTools.UnitTesting", Mark.IsCalled, "TestInitialize TestCleanup ClassInitialize ClassCleanup"),
        ("Microsoft.VisualStudio.TestTools.UnitTesting", Mark.IsCalledForAll, "AssemblyInitialize AssemblyCleanup GlobalTestInitialize GlobalTestCleanup"),
        ("Microsoft.VisualStudio.TestTools.UnitTesting", Mark.OnlySays, "TestClass DataRow TestCategory TestProperty Description Owner Priority WorkItem Ignore OSCondition CICondition Parallelize DoNotParallelize DiscoverInternals"),
        // xUnit writes these into each test project, for the ways in which its runner reports.
        ("Xunit.Runner.Common", Mark.OnlySays, "RegisterRunnerReporter RegisterResultWriter RegisterConsoleResultWriter"),
        ("TUnit.Core", Mark.IsTest, "Test"), ("TUnit.Core", Mark.OnlySays, "Arguments Explicit"),
    }.SelectMany(static f => f.Names.Split(' ').Select(n => ($"{f.Framework}.{n}Attribute", f.Mark))).ToDictionary();

    /// <summary>Types of .NET whose objects only keep something. The collections are others.</summary>
    internal static readonly string[] OnlyKeep = ["System.Object", "System.DateOnly", "System.DateTime", "System.DateTimeOffset", "System.Decimal", "System.Guid", "System.IO.MemoryStream", "System.IO.StringWriter", "System.Random", "System.Text.StringBuilder",
        "System.Threading.Lock", "System.Threading.SemaphoreSlim", "System.TimeOnly", "System.TimeSpan", "System.Version"];

    /// <summary>What a list says of something that only a framework does.</summary>
    public const string Around = ", which a test framework runs around a test and Otherwise does not";

    public const string Advice = "Let Otherwise do what the framework does, as in static _ => { var tests = new PricingTests(); tests.SetUp(); tests.OldTest(); }, or put the claim and the old test into a class without it.";

    private const BindingFlags All = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    private readonly Type _home = Written(test.DeclaringType!);

    /// <exception cref="CodeNotReadException">There is something that did not run.</exception>
    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public void RequireNothing()
    {
        if (Missing().FirstOrDefault() is { } missing)
            throw new CodeNotReadException($"Otherwise does not run {missing}. A test framework does that around a test, so nobody knows whether the old test does the same without it. {Advice}"
                + (missing.Contains('.') ? " When its class only helps the test, Otherwise has to call it, too: nobody can tell such a class from one with tests." : ""));
    }

    /// <summary>What a framework runs around the test, and did not run here.</summary>
    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public IEnumerable<string> Missing()
    {
        // The class of the object can stand in another project than the test that it has from a class above it.
        Assembly[] tests = [.. new[] { self?.Assembly, test.Module.Assembly }.OfType<Assembly>().Distinct()];
        Type[] all = [.. tests.SelectMany(static a => a.GetTypes())];
        CustomAttributeData[] forAll = [.. tests.SelectMany(static a => a.CustomAttributes)];
        MethodInfo[] called = [.. all.SelectMany(static t => t.GetMethods(All | BindingFlags.DeclaredOnly)).Where(m => ran(m))];
        // The framework makes an object of the class with the claim. Which of the others are test classes cannot be seen when the old tests have lost their marks, so all count.
        Type[] classes = [.. called.Select(static m => Written(m.DeclaringType!)).Append(_home).Append(self is null ? _home : Written(self)).Distinct()];
        Type[] setUps = [.. all.Where(t => IsSetUp(t) && (t.Namespace is null || classes.Any(c => $"{c.Namespace}.".StartsWith($"{t.Namespace}.", StringComparison.Ordinal))))];
        Type[] collections = [.. classes.SelectMany(static c => Above(c)).SelectMany(c => CollectionsOf(c, all)).Distinct()];
        // What xUnit makes once: for a class, for a collection, and for all.
        Type[] fixtures = [.. classes.Concat(collections).SelectMany(static t => t.GetInterfaces()).Where(static i => i is { Namespace: "Xunit", Name: "IClassFixture`1" or "ICollectionFixture`1" }).SelectMany(static i => i.GetGenericArguments())
            .Concat(forAll.Where(static a => Above(a.AttributeType).Any(static t => t.FullName == "Xunit.AssemblyFixtureAttribute")).SelectMany(static a => a.ConstructorArguments.Select(static v => v.Value).OfType<Type>().Concat(a.AttributeType.GetGenericArguments())))];

        foreach (MethodInfo method in all.SelectMany(static t => t.GetMethods(All | BindingFlags.DeclaredOnly)))
            if (!ran(method) && IsForAll(method)) yield return Name(method);
        foreach (Type type in classes.Concat(setUps).Concat(fixtures).Distinct())
        {
            // One that is overridden is not among these, and the framework does not call it either.
            foreach (MethodInfo method in type.GetMethods(All | BindingFlags.FlattenHierarchy))
                if (!ran(method) && !IsTest(method) && MarksOf(method).Any()) yield return Name(method);
            foreach (Type one in type.IsInterface ? [] : type.GetInterfaces().Where(i => i == typeof(IDisposable) || i == typeof(IAsyncDisposable) || (IsOfAPackage(i, type.Assembly) && isProject?.Invoke(i.Assembly) != true)))
                foreach (MethodInfo method in type.GetInterfaceMap(one).TargetMethods)
                    if (!ran(method)) yield return Name(method);
        }
        foreach (Type fixture in fixtures)
            if (!fixture.GetConstructors(All & ~BindingFlags.Static).Any(c => ran(c))) yield return $"the constructor of {fixture.Name}";
        // The compiler gives a lambda the name of the method around it.
        MethodInfo[] methods = [.. called, .. _home.GetMethods(All).Where(m => test.Name.StartsWith($"<{m.Name}>", StringComparison.Ordinal))];
        IEnumerable<(CustomAttributeData Mark, Type At)> marks = [.. classes.Concat(setUps).Concat(collections).SelectMany(static c => Above(c)).Distinct().SelectMany(static t => OfPackages(t.CustomAttributes, t.Assembly).Select(a => (a, t))),
            .. methods.SelectMany(static m => MarksOf(m).Concat(m.GetParameters().SelectMany(p => OfPackages(p.CustomAttributes, m.Module.Assembly))).Select(a => (a, m.DeclaringType!))),
            .. tests.SelectMany(static t => OfPackages(t.CustomAttributes, t)).Select(a => (a, _home))];
        foreach ((CustomAttributeData mark, Type at) in marks)
            if (LeftOutBy(mark, at) is { } left) yield return left;
        // xUnit has no [SetUp]: the constructor of a test class is one.
        foreach (Type made in setUps.Append(_home))
        {
            for (Type? type = made; type is not null && !IsOfDotnet(type); type = type.BaseType)
            {
                ConstructorInfo[] constructors = type.GetConstructors(All & ~BindingFlags.Static);
                if (constructors.Length > 0 && !constructors.Any(c => ran(c)) && !constructors.All(OnlyKeeps)) yield return $"the constructor of {type.Name}";
            }
        }
    }

    /// <summary>What the framework runs for a mark and the old test does not. Or null.</summary>
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private string? LeftOutBy(CustomAttributeData mark, Type at)
    {
        string name = $"[{mark.AttributeType.Name}]";
        if (KindOf(mark) != Mark.BringsData) return KindOf(mark) == Mark.Unknown ? name : null;
        Type place = mark.ConstructorArguments.Concat(mark.NamedArguments.Select(static a => a.TypedValue)).Select(static a => a.Value).OfType<Type>().FirstOrDefault() ?? at;
        string[] members = [.. mark.ConstructorArguments.Select(static a => a.Value).OfType<string>()];
        if (members.Length == 0 || mark.NamedArguments.Any(static a => a.TypedValue.Value is string)) return name;
        return members.FirstOrDefault(m => !place.GetMember(m, All | BindingFlags.FlattenHierarchy).Any(HasRun)) is { } left ? $"{place.Name}.{left}" : null;
    }

    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private bool HasRun(MemberInfo member) => member switch
    {
        // One with yield runs when somebody takes what it gives.
        MethodInfo method => ran(method) && (method.GetCustomAttribute<StateMachineAttribute>() is not { } steps || steps.StateMachineType.GetMethods(All).Any(m => m.Name == "MoveNext" && ran(m))),
        PropertyInfo { GetMethod: { } get } => HasRun(get),
        FieldInfo => member.DeclaringType!.TypeInitializer is not { } first || ran(first),
        _ => false,
    };

    /// <summary>
    /// Whether a method that ran only makes the object of the test. Its class can stand in another project than the test that it has from a class above it, and is no more a part of what is tested there.
    /// </summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public bool OnlyMakesTheObject(CilMethod method)
    {
        return self is not null && self.Module.ModuleVersionId == method.Assembly.ModuleId && self.GetConstructors(All).FirstOrDefault(c => c.MetadataToken == MetadataTokens.GetToken(method.Handle)) is { } made && OnlyKeeps(made);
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
            ILOpCode.Call or ILOpCode.Newobj => constructor.Module.ResolveMethod(unchecked((int)i.Operand), constructor.DeclaringType!.GetGenericArguments(), []) is ConstructorInfo other && (IsOfDotnet(other.DeclaringType!) ? MakesWhatKeeps(other) : i.Operation == ILOpCode.Call),
            _ => false,
        });
    }

    /// <summary>Whether .NET only keeps what it is given there. Of an object that a collection is made from, nobody knows what runs when it is read, and a date asks the calendar that it is given. So it may only get numbers and texts.</summary>
    private static bool MakesWhatKeeps(ConstructorInfo constructor)
        => constructor.DeclaringType!.Namespace is { } place && constructor.GetParameters().All(static p => p.ParameterType is { IsValueType: true } or { IsArray: true } && (p.ParameterType.GetElementType() ?? p.ParameterType).IsValueType || p.ParameterType == typeof(string))
            && (place.StartsWith("System.Collections", StringComparison.Ordinal) || OnlyKeep.Contains($"{place}.{constructor.DeclaringType.Name}"));

    private static string Name(MethodInfo method) => $"{method.DeclaringType!.Name}.{method.Name}";

    /// <summary>The class that a person has written, for one that the compiler has made for a lambda or an iterator in it.</summary>
    private static Type Written(Type type)
    {
        while (type.DeclaringType is { } around && (type.Name.StartsWith('<') || type.IsDefined(typeof(CompilerGeneratedAttribute), inherit: false))) type = around;
        return type;
    }

    /// <summary>The marks of a method that a package knows, with those of the methods that it overrides. Nobody asks whether that package is a test framework.</summary>
    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static IEnumerable<CustomAttributeData> MarksOf(MethodInfo method)
    {
        IEnumerable<MethodInfo> all = !method.IsVirtual ? [method] : Above(method.DeclaringType!).SelectMany(static t => t.GetMethods(All | BindingFlags.DeclaredOnly)).Where(m => m.GetBaseDefinition().HasSameMetadataDefinitionAs(method.GetBaseDefinition()));
        return all.SelectMany(static m => OfPackages(m.CustomAttributes, m.Module.Assembly));
    }

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static IEnumerable<CustomAttributeData> OfPackages(IEnumerable<CustomAttributeData> marks, Assembly user) => marks.Where(a => Above(a.AttributeType).Any(t => IsOfAPackage(t, user)));

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static bool IsTest(MethodInfo method) => MarksOf(method).SelectMany(static a => Above(a.AttributeType)).Any(static t => s_known.GetValueOrDefault(Key(t)) is Mark.IsTest or Mark.BringsData);

    /// <summary>Whether a framework can call a method for every test, wherever it stands. Each test of a program asks that of all methods, so the answers are kept.</summary>
    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private bool IsForAll(MethodInfo method)
    {
        if (!code.CalledForAll.TryGetValue(method, out bool known)) code.CalledForAll.Add(method, known = MarksOf(method).Any(static m => KindOf(m) is Mark.Unknown or Mark.IsCalledForAll) && !IsTest(method));
        return known;
    }

    private bool IsSetUp(Type type)
    {
        if (!code.CalledForAll.TryGetValue(type, out bool known)) code.CalledForAll.Add(type, known = type.CustomAttributes.Any(static a => a.AttributeType.FullName == "NUnit.Framework.SetUpFixtureAttribute"));
        return known;
    }

    private static Mark KindOf(CustomAttributeData mark)
    {
        Type type = mark.AttributeType;
        // These name code of the project: whether a test runs, how the collections are made, and a report of somebody else.
        bool asks = (type.Namespace == "Xunit.Runner.Common" && mark.ConstructorArguments.Any(a => a.Value is Type named && named.Assembly != type.Assembly)) || mark.NamedArguments.Any(static a => a.MemberName is "SkipUnless" or "SkipWhen") || (type.Name.StartsWith("CollectionBehavior", StringComparison.Ordinal) && (type.IsGenericType || mark.ConstructorArguments.Any(static a => !a.ArgumentType.IsEnum)));
        return asks ? Mark.Unknown : s_known.GetValueOrDefault(Key(type));
    }

    private static string Key(Type mark) => $"{mark.Namespace}.{mark.Name.Split('`')[0]}";

    /// <summary>The collection definitions that a class names, for xUnit.</summary>
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static IEnumerable<Type> CollectionsOf(Type type, Type[] all)
    {
        object?[] named = [.. type.CustomAttributes.Where(static a => Key(a.AttributeType) == "Xunit.CollectionAttribute").SelectMany(static a => a.ConstructorArguments.Select(static v => v.Value).Concat(a.AttributeType.GetGenericArguments()))];
        return named.Length == 0 ? [] : named.OfType<Type>().Concat(all.Where(t => t.CustomAttributes.Any(a => Key(a.AttributeType) == "Xunit.CollectionDefinitionAttribute" && a.ConstructorArguments.Any(n => named.Contains(n.Value)))));
    }

    /// <summary>A type with all above it.</summary>
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    private static IEnumerable<Type> Above(Type type)
    {
        for (Type? at = type; at is not null; at = at.BaseType) yield return at;
        foreach (Type one in type.GetInterfaces()) yield return one;
    }

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    private static bool IsOfAPackage(Type type, Assembly user) => type.Assembly != user && !IsOfDotnet(type);

    [RequiresAssemblyFiles("The files of .NET tell its own classes from others.")]
    private static bool IsOfDotnet(Type type) => type.Assembly.Location.StartsWith(RuntimeEnvironment.GetRuntimeDirectory(), StringComparison.Ordinal);
}
