// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What is known of a method that does not belong to the project.</summary>
internal enum OutsideCall
{
    /// <summary>Nobody has looked at it. It may run any method of the project.</summary>
    Unknown,

    /// <summary>It runs nothing of the project but what it is given: a delegate, or a method of an object.</summary>
    RunsWhatItGets,

    /// <summary>It runs nothing of an object that it is given. It asks only which one it is, or keeps it.</summary>
    RunsNothing,
}

/// <summary>
/// The methods of .NET and of test frameworks that somebody has looked at. None of them looks for code by itself, as reflection, a serializer or a component model does. So a method of the project can run there only when something
/// leads to it that the test has handed over.
/// </summary>
/// <remarks>A type that is not here is unknown, and so is every method that a later version adds to one of those with a list of names.</remarks>
internal static class KnownCode
{
    private const string Collections = "System.Collections.", Generic = "System.Collections.Generic.", Compiler = "System.Runtime.CompilerServices.", Tasks = "System.Threading.Tasks.";

    /// <summary>The types of .NET of which all methods are known.</summary>
    internal static readonly HashSet<string> All =
    [
        // Numbers, texts and times.
        .. In("System.", "Boolean Byte SByte Int16 UInt16 Int32 UInt32 Int64 UInt64 Int128 UInt128 IntPtr UIntPtr Half Single Double Decimal Char String Math MathF BitConverter Convert DateTime DateTimeOffset DateOnly TimeOnly TimeSpan "
            + "Guid Index Range Version TimeZoneInfo OperatingSystem Enum Nullable Nullable`1 HashCode Random ArraySegment`1 Span`1 ReadOnlySpan`1 MemoryExtensions StringComparer Memory`1 ReadOnlyMemory`1 FormattableString"),
        .. In("System.Numerics.", "BigInteger BitOperations Complex"),
        .. In("System.Globalization.", "CultureInfo NumberFormatInfo DateTimeFormatInfo CompareInfo TextInfo Calendar GregorianCalendar HebrewCalendar HijriCalendar JulianCalendar PersianCalendar UmAlQuraCalendar"),
        .. In("System.Net.", "IPAddress IPEndPoint"),
        .. In("System.Text.", "StringBuilder Rune"),
        // Interfaces through which objects are asked for something.
        .. In("System.", "IComparable IComparable`1 IEquatable`1 IDisposable IAsyncDisposable IFormattable ISpanFormattable ICloneable"),
        .. In(Collections, "IEnumerable IEnumerator ICollection IList IDictionary IDictionaryEnumerator IComparer IEqualityComparer IStructuralComparable IStructuralEquatable"),
        .. In(Generic, "IEnumerable`1 IEnumerator`1 ICollection`1 IList`1 ISet`1 IDictionary`2 IReadOnlyCollection`1 IReadOnlyList`1 IReadOnlySet`1 IReadOnlyDictionary`2 IComparer`1 IEqualityComparer`1 IAsyncEnumerable`1 IAsyncEnumerator`1"),
        // What keeps objects, and what goes through them.
        .. In("System.", "Tuple ValueTuple"), .. Enumerable.Range(1, 8).SelectMany(static n => In("System.", $"Tuple`{n} ValueTuple`{n}")),
        .. In(Collections, "ArrayList BitArray Hashtable Queue Stack SortedList DictionaryEntry Comparer"),
        .. In(Generic, "List`1 LinkedList`1 LinkedListNode`1 Queue`1 Stack`1 HashSet`1 SortedSet`1 Dictionary`2 SortedDictionary`2 SortedList`2 PriorityQueue`2 KeyValuePair KeyValuePair`2 Comparer`1 EqualityComparer`1 CollectionExtensions"),
        .. In(Collections, "ObjectModel.Collection`1 ObjectModel.ReadOnlyCollection`1 ObjectModel.ReadOnlyDictionary`2"),
        .. In(Collections + "Concurrent.", "ConcurrentBag`1 ConcurrentDictionary`2 ConcurrentQueue`1 ConcurrentStack`1"),
        .. In(Collections + "Immutable.", "ImmutableArray ImmutableArray`1 ImmutableList ImmutableList`1 ImmutableHashSet ImmutableHashSet`1 ImmutableDictionary ImmutableDictionary`2"),
        .. In("System.Linq.", "Enumerable IGrouping`2 ILookup`2 Lookup`2 IOrderedEnumerable`1"),
        // What the compiler calls for an async method, a `lock` or a text with holes.
        .. In(Compiler, "AsyncTaskMethodBuilder AsyncTaskMethodBuilder`1 AsyncValueTaskMethodBuilder AsyncValueTaskMethodBuilder`1 AsyncVoidMethodBuilder AsyncIteratorMethodBuilder TaskAwaiter TaskAwaiter`1 ValueTaskAwaiter ValueTaskAwaiter`1 "
            + "ConfiguredTaskAwaitable ConfiguredTaskAwaitable`1 ConfiguredValueTaskAwaitable ConfiguredValueTaskAwaitable`1 YieldAwaitable IAsyncStateMachine DefaultInterpolatedStringHandler FormattableStringFactory"),
        .. In(Tasks, "Task`1 ValueTask ValueTask`1 TaskCompletionSource TaskCompletionSource`1 TaskFactory TaskFactory`1 Parallel ParallelOptions ParallelLoopResult"),
        .. In("System.Threading.", "Interlocked Volatile Lock SemaphoreSlim ManualResetEvent ManualResetEventSlim AutoResetEvent EventWaitHandle WaitHandle CountdownEvent Barrier CancellationToken CancellationTokenRegistration"),
        .. In("System.Diagnostics.", "Stopwatch"),
        .. In("System.Runtime.InteropServices.", "OSPlatform RuntimeInformation"),
        .. In("System.IO.", "MemoryStream StringReader StringWriter StreamReader StreamWriter BinaryReader BinaryWriter Stream FileStream TextReader TextWriter Path"),
    ];

    /// <summary>The types of .NET of which only some methods are known.</summary>
    internal static readonly Dictionary<string, HashSet<string>> Some = new()
    {
        ["System.Object"] = [".ctor", "Equals", "GetHashCode", "ToString", "ReferenceEquals", "GetType", "MemberwiseClone"],
        // Not `Initialize`, which calls the constructor of a struct for each element.
        ["System.Array"] = ["AsReadOnly", "BinarySearch", "Clear", "Clone", "ConvertAll", "Copy", "CopyTo", "Empty", "Exists", "Fill", "Find", "FindAll", "FindIndex", "FindLast", "FindLastIndex", "ForEach", "GetEnumerator", "GetLength",
            "GetLowerBound", "GetUpperBound", "GetValue", "IndexOf", "LastIndexOf", "Resize", "Reverse", "SetValue", "Sort", "TrueForAll", "get_Length", "get_LongLength", "get_Rank"],
        ["System.Buffer"] = ["BlockCopy", "ByteLength", "GetByte", "SetByte"],
        ["System.Delegate"] = ["Combine", "DynamicInvoke", "GetInvocationList", "Remove", "op_Equality", "op_Inequality"],
        ["System.Environment"] = ["get_CurrentManagedThreadId", "get_NewLine", "get_OSVersion", "get_ProcessorCount", "get_TickCount", "get_TickCount64"],
        ["System.GC"] = ["GetAllocatedBytesForCurrentThread", "GetTotalAllocatedBytes", "KeepAlive", "SuppressFinalize"],
        ["System.Type"] = ["GetTypeFromHandle", "get_Assembly", "get_FullName", "get_IsValueType", "get_Namespace", "op_Equality", "op_Inequality"],
        ["System.Reflection.MemberInfo"] = ["get_Name"],
        ["System.Reflection.Assembly"] = ["GetManifestResourceNames", "GetManifestResourceStream"],
        ["System.Resources.ResourceManager"] = ["GetString"],
        ["System.IO.File"] = ["Copy", "Create", "Delete", "Exists", "Move", "Open", "OpenRead", "OpenText", "OpenWrite", "ReadAllBytes", "ReadAllLines", "ReadAllText", "ReadLines", "WriteAllBytes", "WriteAllLines", "WriteAllText"],
        ["System.Net.ServicePointManager"] = ["set_Expect100Continue", "set_SecurityProtocol"],
        ["System.RuntimeTypeHandle"] = [],
        // Not `Start`: what an unknown task has to do is not known either.
        [Tasks + "Task"] = [".ctor", "ConfigureAwait", "ContinueWith", "Delay", "Dispose", "FromCanceled", "FromException", "FromResult", "GetAwaiter", "Run", "Wait", "WaitAll", "WaitAny", "WaitAsync", "WhenAll", "WhenAny", "WhenEach", "Yield",
            "get_CompletedTask", "get_Exception", "get_Factory", "get_Id", "get_IsCanceled", "get_IsCompleted", "get_IsCompletedSuccessfully", "get_IsFaulted", "get_Status"],
        // Not `Cancel`: whoever has the token can have said what runs then.
        ["System.Threading.CancellationTokenSource"] = [".ctor", "Dispose", "get_IsCancellationRequested", "get_Token"],
        ["System.Threading.Monitor"] = ["Enter", "Exit"],
        ["System.Threading.Thread"] = [".ctor", "Join", "Sleep", "SpinWait", "Start", "Yield", "get_CurrentCulture", "get_CurrentThread", "get_CurrentUICulture", "set_CurrentCulture", "set_CurrentUICulture", "set_IsBackground"],
        [Compiler + "RuntimeHelpers"] = ["CreateSpan", "EnsureSufficientExecutionStack", "GetHashCode", "GetSubArray", "InitializeArray", "IsReferenceOrContainsReferences"],
        ["System.Runtime.InteropServices.CollectionsMarshal"] = ["AsSpan", "SetCount"],
        ["System.Text.Encoding"] = ["GetByteCount", "GetBytes", "GetChars", "GetString", "get_ASCII", "get_BigEndianUnicode", "get_Latin1", "get_UTF32", "get_UTF8", "get_Unicode"],
    };

    /// <summary>What every exception of .NET has.</summary>
    private static readonly HashSet<string> s_ofExceptions = [".ctor", "GetBaseException", "GetType", "ToString", "get_HResult", "get_InnerException", "get_InnerExceptions", "get_Message", "get_ParamName", "get_Source", "get_StackTrace"];

    /// <summary>The methods that run nothing of what they are given.</summary>
    private static readonly HashSet<string> s_nothing =
    [
        "System.Object.ReferenceEquals", "System.Object.GetType", "System.Delegate.Combine", "System.Delegate.Remove", "System.Delegate.op_Equality", "System.Delegate.op_Inequality", "System.GC.KeepAlive", "System.GC.SuppressFinalize",
        .. In(Compiler, "AsyncTaskMethodBuilder AsyncTaskMethodBuilder`1 AsyncValueTaskMethodBuilder AsyncValueTaskMethodBuilder`1 AsyncVoidMethodBuilder").SelectMany(static b => In(b, ".SetStateMachine .SetException")),
        "System.Type.GetTypeFromHandle", "System.Type.op_Equality", "System.Type.op_Inequality", "System.Threading.Monitor.Enter", "System.Threading.Monitor.Exit",
        Compiler + "RuntimeHelpers.CreateSpan", Compiler + "RuntimeHelpers.GetHashCode", Compiler + "RuntimeHelpers.InitializeArray", "System.ArgumentNullException.ThrowIfNull",
        "Xunit.Assert.NotNull", "Xunit.Assert.NotSame", "Xunit.Assert.Null", "Xunit.Assert.Same", "Xunit.Assert.IsType", "Xunit.Assert.IsNotType", "Xunit.Assert.IsAssignableFrom",
        "NUnit.Framework.Assert.AreNotSame", "NUnit.Framework.Assert.AreSame", "NUnit.Framework.Assert.IsNotNull", "NUnit.Framework.Assert.IsNull", "NUnit.Framework.Assert.NotNull", "NUnit.Framework.Assert.Null",
        "NUnit.Framework.Assert.IsInstanceOf", "NUnit.Framework.Assert.IsNotInstanceOf",
        "Microsoft.VisualStudio.TestTools.UnitTesting.Assert.AreNotSame", "Microsoft.VisualStudio.TestTools.UnitTesting.Assert.AreSame", "Microsoft.VisualStudio.TestTools.UnitTesting.Assert.IsInstanceOfType",
        "Microsoft.VisualStudio.TestTools.UnitTesting.Assert.IsNotNull", "Microsoft.VisualStudio.TestTools.UnitTesting.Assert.IsNull",
    ];

    /// <summary>
    /// The same for test frameworks and libraries with assertions: the key with which one is signed, then types, or all those with a beginning, and the methods of these that are known. One is not here when it looks for a member by its
    /// name, as <c>Is.Empty</c> of NUnit does for <c>Count</c>, or compares the members of two objects. What writes the message of a test that fails is left out: a test that is to go does not fail.
    /// </summary>
    private static readonly Dictionary<string, (string Types, HashSet<string> Names)[]> s_frameworks = new()
    {
        ["8d05b1bb7a6fdb6c"] =
        [
            ("Xunit.*", Names("All AllAsync Collection CollectionAsync Contains Distinct DoesNotContain DoesNotMatch Empty EndsWith Equal Exception ExceptionAsync Fail False InRange IsAssignableFrom IsNotAssignableFrom IsNotType IsType Matches Multiple "
                + "MultipleAsync NotEmpty NotEqual NotInRange NotNull NotSame NotStrictEqual Null ProperSubset ProperSuperset Raises RaisesAny RaisesAnyAsync RaisesAsync Same Single StartsWith StrictEqual Subset Superset Throws ThrowsAny ThrowsAnyAsync "
                + "ThrowsAsync True Write WriteLine")),
        ],
        ["2638cd05610744eb"] =
        [
            ("NUnit.Framework.*", Names("AllItemsAreInstancesOfType AllItemsAreNotNull AllItemsAreUnique AreEqual AreEqualIgnoringCase AreEquivalent AreNotEqual AreNotEqualIgnoringCase AreNotEquivalent AreNotSame AreSame AssignableFrom AssignableTo "
                + "Catch CatchAsync Contain Contains DoesNotContain DoesNotEndWith DoesNotMatch DoesNotStartWith DoesNotThrow DoesNotThrowAsync EndsWith EndWith EnterMultipleScope EqualTo EquivalentTo Fail False Greater GreaterOrEqual Ignore InstanceOf "
                + "IsAssignableFrom IsFalse IsInstanceOf IsMatch IsNaN IsNotAssignableFrom IsNotInstanceOf IsNotNull IsNotSubsetOf IsNull IsSubsetOf IsTrue Less LessOrEqual Match Matches Member Multiple MultipleAsync NotNull Null Pass SameAs StartsWith "
                + "StartWith That Throws ThrowsAsync True TypeOf Warn Within get_All get_And get_ArgumentException get_ArgumentNullException get_Exception get_False get_IgnoreCase get_InvalidOperationException get_NaN get_No get_None get_Not "
                + "get_Nothing get_Null get_Or get_Percent get_Some get_True get_Ulps get_Unique get_With get_Zero op_BitwiseAnd op_BitwiseOr op_Implicit op_LogicalNot")),
            ("NUnit.Framework.TestCaseData", Names(".ctor Returns SetCategory SetDescription SetName")),
        ],
        ["b03f5f7f11d50a3a"] =
        [
            ("Microsoft.VisualStudio.TestTools.UnitTesting.*", Names("AllItemsAreNotNull AreEqual AreNotEqual AreNotSame AreSame Contains DoesNotContain DoesNotMatch EndsWith Fail Inconclusive IsFalse IsInstanceOfType "
                + "IsNotInstanceOfType IsNotNull IsNull IsSubsetOf IsTrue Matches StartsWith Throws ThrowsAsync ThrowsException ThrowsExceptionAsync ThrowsExactly ThrowsExactlyAsync")),
            // `Assert` has a method with this name, too, and that one reads the properties of the objects by reflection.
            ("Microsoft.VisualStudio.TestTools.UnitTesting.CollectionAssert", Names("AreEquivalent AreNotEquivalent")),
        ],
        ["33f2691a05b67b6a"] =
        [
            ("FluentAssertions.*", Names("As Awaiting Be BeAfter BeApproximately BeAssignableTo BeBefore BeCloseTo BeEmpty BeFalse BeGreaterThan BeGreaterThanOrEqualTo BeInRange BeLessThan BeLessThanOrEqualTo BeNaN BeNegative BeNull BeNullOrEmpty "
                + "BeNullOrWhiteSpace BeOfType BeOnOrAfter BeOnOrBefore BeOneOf BePositive BeSameAs BeTrue BeZero Contain ContainAll ContainAny ContainInOrder ContainKey ContainKeys ContainSingle ContainValue EndWith Enumerating Equal HaveCount "
                + "HaveCountGreaterThan HaveCountGreaterThanOrEqualTo HaveCountLessThan HaveCountLessThanOrEqualTo HaveLength HaveValue Invoking Match MatchRegex NotBe NotBeApproximately NotBeAssignableTo NotBeCloseTo NotBeEmpty NotBeFalse "
                + "NotBeInRange NotBeNaN NotBeNull NotBeNullOrEmpty NotBeNullOrWhiteSpace NotBeOfType NotBeSameAs NotBeTrue NotContain NotContainKey NotContainValue NotEndWith NotEqual NotHaveCount NotHaveValue NotMatch NotMatchRegex NotStartWith "
                + "NotThrow NotThrowAsync OnlyContain OnlyHaveUniqueItems Should StartWith Throw ThrowAsync ThrowExactly ThrowExactlyAsync Where WithInnerException WithInnerExceptionExactly WithMessage get_And get_Subject get_Which get_WhoseValue")),
        ],
        ["b8d4030011dbd70c"] =
        [
            ("TUnit.Assertions.*", Names("Contains DoesNotContain DoesNotStartWith EndsWith Fail GetAwaiter HasCount IsBetween IsCloseTo IsDefault IsEmpty IsEqualTo IsFalse IsGreaterThan IsGreaterThanOrEqualTo IsLessThan IsLessThanOrEqualTo "
                + "IsNegative IsNotDefault IsNotEmpty IsNotEqualTo IsNotNull IsNotSameReferenceAs IsNotTypeOf IsNotZero IsNull IsPositive IsSameReferenceAs IsTrue IsTypeOf IsZero StartsWith That Throws ThrowsAsync ThrowsExactly ThrowsExactlyAsync "
                + "ThrowsNothing WithMessage WithMessageContaining get_And get_Or op_Implicit")),
            ("TUnit.Core.*", Names("get_Current get_OutputWriter")),
        ],
    };

    /// <summary>A library that runs methods for the marks that an assembly has as a whole, when it is asked for the first time.</summary>
    private const string FluentAssertions = "33f2691a05b67b6a";

    private static HashSet<string> Names(string names) => [.. names.Split(' ')];

    private static readonly string[] s_ofTasks = [.. In(Tasks, "Task Task`1 ValueTask ValueTask`1 TaskCompletionSource TaskCompletionSource`1"), .. In(Compiler, "TaskAwaiter TaskAwaiter`1 ValueTaskAwaiter ValueTaskAwaiter`1 ConfiguredTaskAwaitable "
        + "ConfiguredTaskAwaitable`1 ConfiguredValueTaskAwaitable ConfiguredValueTaskAwaitable`1 AsyncTaskMethodBuilder AsyncTaskMethodBuilder`1 AsyncValueTaskMethodBuilder AsyncValueTaskMethodBuilder`1 AsyncVoidMethodBuilder")];

    private static readonly string[] s_ofCultures = [.. In("System.Globalization.", "CultureInfo NumberFormatInfo DateTimeFormatInfo CompareInfo TextInfo Calendar")];

    /// <summary>
    /// Types of .NET behind which there can be an object of another type that the type itself does not say. What a task runs belongs to the method that has begun it, but a class can say itself how a task ends, or where it runs.
    /// </summary>
    private static readonly Dictionary<string, string[]> s_behind = new([
        .. s_ofTasks.Select(static t => KeyValuePair.Create(t, (string[])[.. In(Tasks, "Task TaskScheduler Sources.IValueTaskSource Sources.IValueTaskSource`1"), "System.Threading.SynchronizationContext"])),
        .. s_ofCultures.Select(static t => KeyValuePair.Create(t, (string[])[.. In("System.Globalization.", "CultureInfo Calendar")])),
        .. In("System.", "Memory`1 ReadOnlyMemory`1").Select(static t => KeyValuePair.Create(t, (string[])["System.Buffers.MemoryManager`1"])),
        KeyValuePair.Create("System.Resources.ResourceManager", (string[])[.. In("System.Resources.", "ResourceSet IResourceReader")]),
    ]);

    /// <summary>
    /// The types that hold nothing but what their type arguments say, whoever has made the object. So nothing else than these can run. A class that the program derives from one of them is another question.
    /// </summary>
    private static readonly HashSet<string> s_holdsWhatItSays =
    [
        .. In("System.", "Nullable`1 ArraySegment`1 Span`1 ReadOnlySpan`1 Memory`1 ReadOnlyMemory`1 Version"), .. Enumerable.Range(1, 8).SelectMany(static n => In("System.", $"Tuple`{n} ValueTuple`{n}")),
        .. In("System.Text.", "StringBuilder"), .. In(Collections, "BitArray Immutable.ImmutableArray`1 Immutable.ImmutableList`1"), .. In(Generic, "List`1 LinkedList`1 LinkedListNode`1 Queue`1 Stack`1 KeyValuePair`2"),
        .. In("Xunit.", "Abstractions.ITestOutputHelper ITestOutputHelper"), .. s_ofTasks, .. s_ofCultures, .. In("System.", "Random TimeZoneInfo OperatingSystem Type RuntimeTypeHandle"), .. In("System.Diagnostics.", "Stopwatch"),
        "System.Reflection.MemberInfo", "System.Reflection.Assembly", "System.Resources.ResourceManager", "FluentAssertions.Specialized.ExceptionAssertions`1",
    ];

    /// <summary>The types without type arguments into which nobody can put an object that comes out again, or runs.</summary>
    private static readonly HashSet<string> s_takesNothingIn =
    [
        .. s_ofTasks, .. s_ofCultures, .. In("System.", "Random TimeZoneInfo OperatingSystem StringComparer Type RuntimeTypeHandle"), .. In("System.Text.", "Encoding StringBuilder"), .. In("System.Diagnostics.", "Stopwatch"), "System.Reflection.MemberInfo", "System.Reflection.Assembly", "System.Resources.ResourceManager",
        .. In("System.IO.", "MemoryStream StringReader StringWriter StreamReader StreamWriter BinaryReader BinaryWriter Stream FileStream TextReader TextWriter"),
        .. In("System.Threading.", "CancellationToken CancellationTokenSource CancellationTokenRegistration Lock SemaphoreSlim ManualResetEvent ManualResetEventSlim AutoResetEvent EventWaitHandle WaitHandle CountdownEvent Barrier Thread"), Tasks + "TaskCompletionSource",
        Collections + "IEnumerator", "System.Net.IPAddress", "NUnit.Framework.TestCaseData",
    ];

    private static IEnumerable<string> In(string space, string names) => names.Split(' ').Select(n => space + n);

    /// <summary>What is known of a method of another library.</summary>
    /// <param name="called">The method.</param>
    /// <param name="isException">Whether it belongs to an exception.</param>
    public static OutsideCall Of(CilMethod called, bool isException)
    {
        string name = NameOf(called.Assembly, called.DeclaringType);
        // For these an object says itself what number it is.
        if (called.IsStatic && name is "System.Convert" or "System.Enum" && called.Signature.ParameterTypes.Any(static p => p.Is(PrimitiveTypeCode.Object))) return OutsideCall.Unknown;
        // Between two types TUnit looks for a conversion that one of them has, by reflection.
        if (called.Name is "IsEqualTo" or "IsNotEqualTo" && called.Signature.GenericParameterCount > 1) return OutsideCall.Unknown;
        bool isKnown = called.Assembly.IsPartOfDotnet
            ? All.Contains(name) || name.StartsWith("System.Runtime.Intrinsics.", StringComparison.Ordinal) || Some.GetValueOrDefault(name)?.Contains(called.Name) == true || (isException && (s_ofExceptions.Contains(called.Name) || called.Name.StartsWith("ThrowIf", StringComparison.Ordinal)))
            : FrameworkOf(called.Assembly).Any(f => IsIn(f.Types, name) && f.Names.Contains(called.Name));
        return !isKnown ? OutsideCall.Unknown : s_nothing.Contains($"{name}.{called.Name}") ? OutsideCall.RunsNothing : OutsideCall.RunsWhatItGets;
    }

    /// <summary>The name under which a type is in the lists. An enumerator belongs to its list.</summary>
    private static string NameOf(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        while (assembly.Metadata.GetTypeDefinition(type).GetDeclaringType() is { IsNil: false } around) type = around;
        return assembly.NameOf(type);
    }

    private static string KeyOf(CodeAssembly assembly) => Convert.ToHexStringLower(assembly.Metadata.GetAssemblyDefinition().GetAssemblyName().GetPublicKeyToken() ?? []);

    private static (string Types, HashSet<string> Names)[] FrameworkOf(CodeAssembly assembly) => s_frameworks.GetValueOrDefault(KeyOf(assembly)) ?? [];

    private static bool IsIn(string types, string type) => types[^1] == '*' ? type.StartsWith(types[..^1], StringComparison.Ordinal) : type == types;

    /// <summary>Whether a library looks for marks that an assembly of the program has as a whole, and runs what they name.</summary>
    public static bool AsksAssemblies(CodeAssembly assembly) => KeyOf(assembly) == FluentAssertions;

    /// <summary>Whether an object of a type has nothing behind it but objects of its type arguments, when its class is none of the program, and what <see cref="Behind"/> says.</summary>
    public static bool HoldsWhatItSays(CodeAssembly assembly, TypeDefinitionHandle type) => s_holdsWhatItSays.Contains(assembly.NameOf(type)) && IsKnown(assembly, type);

    /// <summary>Whether an object has nothing behind it but objects of its type arguments, when it is of this class itself and was made from data alone. Made from more, a <c>HashSet</c> has a comparer that nobody sees.</summary>
    public static bool HoldsWhatItGets(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.IsPartOfDotnet && assembly.NameOf(type) is var name && All.Contains(name) && (s_takesNothingIn.Contains(name) || assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count > 0);

    /// <summary>The other types of .NET of which an object can be behind one of a type.</summary>
    public static IReadOnlyList<string> Behind(string type) => s_behind.GetValueOrDefault(type) ?? [];

    /// <summary>Whether whoever gets an object of a type can put nothing into it that is not there. Of a type with type arguments these say what can go in.</summary>
    public static bool TakesNothingIn(CodeAssembly assembly, string type) => s_takesNothingIn.Contains(type) && IsOfDotnetOrTests(assembly);

    /// <summary>Whether the code here can know the types of a library: .NET and test frameworks know their own ones, and none of a package.</summary>
    public static bool IsOfDotnetOrTests(CodeAssembly assembly) => assembly.IsPartOfDotnet || FrameworkOf(assembly).Length > 0;

    /// <summary>Whether no method that is known looks for an interface of .NET in an object: only a serializer does, or <c>Convert</c> for an object, or code with a type parameter that asks for it.</summary>
    public static bool IsAskedByTypesOnly(string type) => type.StartsWith("System.Numerics.I", StringComparison.Ordinal)
        || type is "System.IConvertible" or "System.Xml.Serialization.IXmlSerializable" or "System.Runtime.Serialization.ISerializable" or "System.Runtime.Serialization.IDeserializationCallback" or "System.Runtime.Serialization.IObjectReference";

    /// <summary>Whether objects of a type are known when a known method gives them. Of every other one, such as a <c>Type</c>, nobody has looked at what it can lead to.</summary>
    public static bool IsKnown(CodeAssembly assembly, TypeDefinitionHandle type)
        => NameOf(assembly, type) is var name && assembly.IsPartOfDotnet ? All.Contains(name) || (Some.ContainsKey(name) && name != "System.Delegate") : FrameworkOf(assembly).Any(f => IsIn(f.Types, name));
}
