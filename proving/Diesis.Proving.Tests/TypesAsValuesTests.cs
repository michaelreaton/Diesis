// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>What a method does with a type that it is given as an object.</summary>
public sealed class TypesAsValuesTests : IDisposable
{
    private readonly Assembly _loaded = typeof(ArrayOfTypeSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(ArrayOfTypeSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    /// <summary>One of each kind of type that .NET treats in a way of its own. The runs have no value for an address, so the types of pointers are not among them.</summary>
    private static readonly object?[] s_types =
    [
        null, typeof(void), typeof(object), typeof(string), typeof(int), typeof(char), typeof(bool), typeof(double), typeof(nint), typeof(nuint), typeof(decimal), typeof(DateTime), typeof(Guid), typeof(int?), typeof(Nullable<>), typeof((int, string)),
        typeof((byte, long)), typeof(DayOfWeek), typeof(DayOfWeek?), typeof(Enum), typeof(ValueType), typeof(Array), typeof(Delegate), typeof(Action), typeof(IDisposable), typeof(IEnumerable<>), typeof(IEnumerable<string>), typeof(List<>), typeof(List<int>),
        typeof(List<>).GetGenericArguments()[0], typeof(Dictionary<,>).MakeGenericType(typeof(int), typeof(List<>).GetGenericArguments()[0]), typeof(List<>.Enumerator), typeof(Span<int>), typeof(Span<>), typeof(int[]), typeof(int[,]), typeof(string[][]),
        typeof(int).MakeByRefType(), typeof(TypedReference), typeof(Math), typeof(Exception), typeof(ArgumentNullException), typeof(AttributeUsageAttribute), typeof(MadeTextSamples.NamedNumber),
    ];

    private static readonly object?[] s_objects = ["a", 5, 'c', 2.5, DayOfWeek.Friday, new object(), new int[2], new string[1], new int[1, 1], new List<int> { 1 }, (1, "b"), new ArgumentNullException("c"), new Version(1, 2), new DayOfWeek[1], new uint[1]];

    private static readonly object?[] s_exceptions = [new InvalidOperationException("a"), new ArgumentNullException("b"), new ArgumentException("c")];

    private static object?[] ValuesOf(Type type)
        => type == typeof(Type) ? s_types : type == typeof(object) ? s_objects : type == typeof(Exception) ? s_exceptions : type == typeof(string) ? ["", "ab"]
            : type == typeof(sbyte) ? [(sbyte)0, (sbyte)3, (sbyte)-1] : type == typeof(byte) ? [(byte)0, (byte)5] : type == typeof(bool) ? [false, true] : type == typeof(int) ? [0, 1, 2, -1] : throw new NotSupportedException(type.Name);

    public static TheoryData<string> Samples => [.. typeof(ArrayOfTypeSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Select(static m => m.Name)];

    /// <summary>The model of each method says all that it does, and ends as .NET does for each kind of type.</summary>
    [Theory, MemberData(nameof(Samples))]
    public void A_model_does_with_a_given_type_what_Dotnet_does(string name)
    {
        MethodInfo method = typeof(ArrayOfTypeSamples).GetMethod(name)!;
        CilMethod compiled = CilMethod.OfType(_library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);
        MethodModel model = CodeModels.InMemoryOf(compiled);
        var models = new CodeModels();
        models.AddInMemory(compiled);
        Assert.DoesNotContain(".unknown ", models.Write(), StringComparison.Ordinal);
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true };
        Type[] parameters = [.. method.GetParameters().Select(static p => p.ParameterType)];
        foreach (object?[] given in parameters.Aggregate(new List<object?[]> { Array.Empty<object?>() }, static (all, p) => [.. all.SelectMany(one => ValuesOf(p).Select(v => (object?[])[.. one, v]))]))
        {
            (MemoryRunOutcome outcome, string about) = runs.Compare(model, new RealCall(method), given);
            Assert.True(outcome == MemoryRunOutcome.Same, string.Create(CultureInfo.InvariantCulture, $"{name}({string.Join(", ", given.Select(static g => g ?? "null"))}): {outcome}, {about}"));
        }
    }
}
