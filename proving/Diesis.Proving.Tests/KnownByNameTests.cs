// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The framework has the models of many methods of .NET by their names, and does not read their code. Here every public method of the types with such names is called, and what
/// the models of the callers give is compared with .NET, for the numbers and texts where methods differ. The list comes from .NET, so that a new name is in it by itself.
/// </summary>
public sealed class KnownByNameTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const long Steps = 200_000;

    private static readonly Type[] Numbers = [typeof(int), typeof(double), typeof(string), typeof(byte), typeof(long), typeof(decimal), typeof(char), typeof(ulong), typeof(Int128), typeof(BigInteger), typeof(bool)];

    /// <summary>What is looked at together, and how many callers have a model at least.</summary>
    private static readonly Dictionary<string, (Type[] Types, int Models)> Groups = new()
    {
        ["double"] = ([typeof(double), typeof(float), typeof(Half), typeof(MathF)], 1477),
        ["decimal"] = ([typeof(decimal)], 899),
        ["Math"] = ([typeof(Math)], 1126),
        ["BigInteger"] = ([typeof(BigInteger)], 341),
        ["Int128"] = ([typeof(Int128), typeof(UInt128)], 421),
        ["int"] = ([typeof(int), typeof(uint)], 2258),
        ["long"] = ([typeof(long), typeof(ulong)], 2006),
        ["short"] = ([typeof(short), typeof(ushort)], 1787),
        ["byte"] = ([typeof(byte), typeof(sbyte)], 1780),
        ["nint"] = ([typeof(nint), typeof(nuint)], 3),
        ["char"] = ([typeof(char), typeof(bool), typeof(System.Globalization.CharUnicodeInfo)], 993),
        ["string"] = ([typeof(string)], 467),
        ["bits"] = ([typeof(BitOperations), typeof(BitConverter), typeof(BinaryPrimitives)], 349),
        // On Windows, a DateTime with a time of day asks the system whether it counts leap seconds, and that is refused.
        ["dates"] = ([typeof(TimeSpan), typeof(DateTime), typeof(DateOnly), typeof(TimeOnly)], OperatingSystem.IsWindows() ? 881 : 1005),
        ["Nullable"] = ([typeof(Nullable), typeof(int?), typeof(double?), typeof(decimal?), typeof(bool?), typeof(Enum), typeof(object), typeof(DayOfWeek)], 509),
        ["lists"] = ([typeof(Array), typeof(List<int>), typeof(List<double>), typeof(List<string>), typeof(EqualityComparer<double>), typeof(EqualityComparer<int>), typeof(EqualityComparer<string>), typeof(EqualityComparer<decimal>), typeof(Comparer<double>)], 742),
        ["Dictionary"] = ([typeof(IDictionary<int, int>), typeof(IDictionary<string, double>), typeof(KeyValuePair<int, double>)], 35),
        ["Span"] = ([typeof(Span<int>), typeof(ReadOnlySpan<char>), typeof(ReadOnlySpan<double>), typeof(Memory<int>), typeof(ReadOnlyMemory<char>), typeof(Index), typeof(Range)], 230),
        ["exceptions"] = ([typeof(ArgumentNullException), typeof(ArgumentException), typeof(ArgumentOutOfRangeException), typeof(ObjectDisposedException), typeof(System.Runtime.CompilerServices.RuntimeHelpers)], 909),
        // Most of what these do is only modeled in the text of an exception, which ThrowMessageTests has.
        ["texts"] = ([typeof(DateTimeOffset), typeof(FormattableString), typeof(System.Runtime.CompilerServices.FormattableStringFactory), typeof(System.Globalization.CultureInfo),
            typeof(System.Runtime.CompilerServices.DefaultInterpolatedStringHandler)], 0),
        ["Convert"] = ([typeof(Convert)], 555),
        ["MemoryExtensions"] = ([typeof(MemoryExtensions)], 1389),
        ["Enumerable"] = ([typeof(Enumerable)], 197),
        ["Ascii"] = ([typeof(Ascii)], 40),
        ["Path"] = ([typeof(Path)], OperatingSystem.IsWindows() ? 0 : 60),
    };

    public static TheoryData<string> Names => [.. Groups.Keys];

    [Theory]
    [MemberData(nameof(Names))]
    public async Task Every_method_that_is_called_does_what_dotnet_does(string group)
    {
        string path = Path.Combine(Path.GetTempPath(), $"diesis-{Guid.NewGuid():N}.dll");
        var writer = new CallerWriter("Callers");
        foreach (Type type in Groups[group].Types) writer.AddAll(type, type == typeof(MemoryExtensions) ? Numbers[..4] : Numbers);
        var wrong = new ConcurrentBag<string>();
        var refused = new ConcurrentDictionary<string, int>();
        int models = 0;
        long runs = 0;
        try
        {
            writer.Save(path);
            Assembly compiled = Load(path);
            // Each of them opens the file for itself. Some models go down deeper than the threads of the pool have room for.
            int next = -1;
            Task[] all = [.. Enumerable.Range(0, Math.Max(2, Environment.ProcessorCount / 4)).Select(_ => Task.Factory.StartNew(() => OnLargeStack(() =>
            {
                using CodeLibrary library = CodeLibrary.Beside(path);
                CodeAssembly assembly = library.Open(path);
                while (Interlocked.Increment(ref next) is var at && at < writer.Callers.Count)
                {
                    bool isRefused = false;
                    // What a method calls has its model once for all its callers. A refusal may leave a part of it there.
                    var known = new CodeModels();
                    foreach (CallerWriter.Caller caller in writer.Callers[at])
                    {
                        if (isRefused && !caller.Chooses) continue;
                        string? problem = Compare(known, CodeModels.Find(assembly, $"{caller.Type}.{caller.Name}")[0], compiled.GetType(caller.Type)!.GetMethod(caller.Name)!, caller.Called, caller == writer.Callers[at][0], refused, out int ran);
                        if (ran == 0) known = new CodeModels();
                        isRefused |= ran == 0 && caller == writer.Callers[at][0];
                        if (ran > 0) Interlocked.Increment(ref models);
                        Interlocked.Add(ref runs, ran);
                        if (problem is not null) wrong.Add(CallerWriter.Readable($"{caller.Text}: {problem}"));
                    }
                }
            }), CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default))];
            await Task.WhenAll(all);
        }
        finally
        {
            File.Delete(path);
        }
        output.WriteLine($"{group}: {writer.Callers.Sum(static c => c.Count)} callers of {writer.Callers.Count} methods, {models} with a model, {runs} runs; {writer.Without.Count} methods have no caller; {wrong.Count} wrong");
        foreach ((string why, int count) in refused.OrderByDescending(static r => r.Value).Take(40)) output.WriteLine($"  {count} {why}");
        Assert.True(wrong.IsEmpty, $"{wrong.Count} wrong:\n{string.Join('\n', wrong.Order(StringComparer.Ordinal).Take(20))}");
        Assert.True(models >= Groups[group].Models, $"only {models} callers have a model");
    }

    /// <summary>The types of .NET that the framework names and that are not looked at here, each with the reason.</summary>
    private static readonly Dictionary<string, string> Others = new()
    {
        ["System.Activator"] = "only what new T() makes, of which nobody knows the class: AnyClassTests",
        ["System.AppContext"] = "a setting that was made before the program began, which a model leaves open: MemoryRunTests, Asked.OfSwitch",
        ["System.Buffer"] = "only in a model with one memory: MemoryRunTests, Pointers.Overlap and others",
        ["System.Buffers.ArrayPool`1"] = "the same: MemoryRunTests, Pools",
        ["System.Buffers.Text.Base64"] = "only in a model with one memory: MadeTextTests, EncodingSamples",
        ["System.Buffers.Text.Base64Url"] = "the same",
        ["System.Collections.Generic.Dictionary`2"] = "a model has the pairs in the order in which they were written, so it is compared as the interface",
        ["System.Collections.Generic.GenericEqualityComparer`1"] = "the class behind EqualityComparer<T>.Default: MemoryRunTests, Calls.AreEqual",
        ["System.Collections.Generic.ReferenceEqualityComparer"] = "only in a model with one memory: MemoryRunTests, Machine.HasOne",
        ["System.DBNull"] = "only its number in TypeCode",
        ["System.Delegate"] = "what a delegate is",
        ["System.Delegate[]"] = "only the array that GetInvocationList makes: MemoryRunTests, DelegatesAsValues",
        ["System.Diagnostics.Debugger"] = "only that nobody knows what a debugger does",
        ["System.Diagnostics.Tracing.EventSource"] = "only that nobody knows who listens",
        ["System.Environment"] = "what the system says, which a model leaves open: MemoryRunTests, Machine.IsPage",
        ["System.Func`2"] = "what a delegate is",
        ["System.GC"] = "only in a model with one memory: MemoryRunTests, Machine",
        ["System.Globalization.CompareInfo"] = "only in a model with one memory, in some cultures: MadeTextTests",
        ["System.Globalization.DateTimeFormatInfo"] = "the same",
        ["System.Globalization.NumberFormatInfo"] = "the same, and that it runs no code of the program where a text is made: MemoryRunTests, Written.NumberByItsSigns",
        ["System.Globalization.TextInfo"] = "the same",
        ["System.Guid"] = "only that its methods let nobody have its address: OwnArraysTests",
        ["System.MulticastDelegate"] = "what a delegate is",
        ["System.Numerics.Complex"] = "only that its methods change nothing. What they give is left open",
        ["System.Numerics.Vector"] = "only in a model with one memory: MemoryRunTests, LongVectors",
        ["System.Numerics.Vector`1"] = "only how many bytes one can have: LoadedTypesTests",
        ["System.Object[]"] = "only that new does not make one this way",
        ["System.Random"] = "any value, which no run can confirm",
        ["System.Reflection.Assembly"] = "only where a class reads the text of an exception from its resources: ThrowMessageTests",
        ["System.Reflection.IntrospectionExtensions"] = "the same",
        ["System.Reflection.MemberInfo"] = "a type as an object: TypeTests",
        ["System.Reflection.TypeInfo"] = "only where a class reads the text of an exception from its resources: ThrowMessageTests",
        ["System.Resources.ResourceManager"] = "the same",
        ["System.Runtime.CompilerServices.IsExternalInit"] = "the mark of a setter with init, which has no method: UnfinishedObjectTests",
        ["System.Runtime.CompilerServices.Unsafe"] = "only that a reference which it is given can be written through: CompiledCodeTests",
        ["System.Runtime.DependentHandle"] = "only in a model with one memory: MemoryRunTests, Machine.Dependent",
        ["System.Runtime.GCSettings"] = "the same: MemoryRunTests, Machine.Compact",
        ["System.Runtime.InteropServices.GCHandle"] = "the same: MemoryRunTests, Machine.Pinned",
        ["System.Runtime.InteropServices.Marshal"] = "the same: MemoryRunTests, Machine.SizeOfOne",
        ["System.Runtime.InteropServices.MemoryMarshal"] = "the same: MemoryRunTests, Pointers and Layouts",
        ["System.Runtime.Intrinsics.Vector128`1"] = "the same: MemoryRunTests, Lanes",
        ["System.Runtime.Serialization.SerializationInfo"] = "a constructor that is not looked at",
        ["System.RuntimeFieldHandle"] = "that ldtoken gives it, so that it is not taken for a struct of the project, and in a model with one memory only the name of the field: OneMemoryTests",
        ["System.RuntimeMethodHandle"] = "the same for a method: OneMemoryTests",
        ["System.RuntimeTypeHandle"] = "a type as an object: TypeTests",
        ["System.StringComparer"] = "only which comparer a collection of a static field has, and none of its methods: InitializerTests",
        ["System.Text.ASCIIEncoding"] = "only in a model with one memory: MadeTextTests, EncodingSamples",
        ["System.Text.Encoding"] = "the same: MadeTextTests, EncodingSamples, and MemoryRunTests, Machine.InBytes and others",
        ["System.Text.Rune"] = "only that two are compared by their bytes: MemoryRunTests, Machine.AreSame",
        ["System.Text.StringBuilder"] = "only in a model with one memory: MadeTextTests",
        ["System.Text.UnicodeEncoding"] = "only in a model with one memory: MadeTextTests, EncodingSamples",
        ["System.Text.UTF8Encoding"] = "the class behind Encoding.UTF8: MemoryRunTests, Machine.InBytes and others",
        ["System.Threading.Interlocked"] = "only in a model with one memory: MemoryRunTests, Shared",
        ["System.Threading.Lock"] = "the same: MemoryRunTests, Shared",
        ["System.Threading.Monitor"] = "the same: MemoryRunTests, Shared",
        ["System.Threading.Tasks.Task"] = "only in a model with one memory: MemoryRunTests, Tasks",
        ["System.Threading.Tasks.Task`1"] = "the same",
        ["System.Threading.Tasks.ValueTask"] = "the same",
        ["System.Threading.Tasks.ValueTask`1"] = "the same",
        ["System.Threading.Thread"] = "only the object of the thread that runs: MemoryRunTests, Shared",
        ["System.Threading.Volatile"] = "only in a model with one memory: MemoryRunTests, Shared",
        ["System.Type"] = "a type as an object: TypeTests",
        ["System.ValueTuple"] = "only that one stays as it is when it is compared where it stands: CompiledCodeTests",
        ["System.ValueTuple`2"] = "only one of the types that a statement about any type is tried with: AnyClassTests",
        ["System.ValueType"] = "what a struct is",
        ["System.Void"] = "nothing",
    };

    /// <summary>A type that gets a name in the framework has to be looked at here too.</summary>
    [Fact]
    public void Every_type_that_the_framework_names_is_looked_at()
    {
        using var file = new PEReader(File.OpenRead(typeof(CodeModels).Assembly.Location));
        MetadataReader metadata = file.GetMetadataReader();
        var named = new HashSet<string>(StringComparer.Ordinal);
        // The command for changed tests has a list of its own of what a test can reach in .NET. No model comes from it.
        foreach (MethodDefinitionHandle method in metadata.MethodDefinitions)
            if (OutermostName(metadata, metadata.GetMethodDefinition(method).GetDeclaringType()) != nameof(OutsideWorld)) named.UnionWith(TextsIn(file, metadata, method));
        Assembly[] homes = [typeof(object).Assembly, typeof(BigInteger).Assembly, typeof(Enumerable).Assembly, typeof(Queue<>).Assembly];
        HashSet<string> lookedAt = [.. Groups.Values.SelectMany(static g => g.Types).Select(static t => (t.IsGenericType ? t.GetGenericTypeDefinition() : t).FullName!)];
        string[] missing = [.. named.Where(static n => n.StartsWith("System.", StringComparison.Ordinal)).Select(n => homes.Select(h => h.GetType(n)).FirstOrDefault(static t => t is not null))
            .Where(static t => t is { IsPublic: true, IsInterface: false } && !(t.IsEnum && t != typeof(Enum)) && !typeof(Exception).IsAssignableFrom(t) && !t.IsSubclassOf(typeof(Attribute)))
            .Select(static t => t!.FullName!).Where(n => !lookedAt.Contains(n) && !Others.ContainsKey(n)).Order(StringComparer.Ordinal)];
        Assert.True(missing.Length == 0, $"The framework knows methods of these by name, and no test compares them with .NET: {string.Join(", ", missing)}");
        Assert.True(named.Contains("System.Math") && named.Contains("System.String"), "the names were not found");
    }

    private static string OutermostName(MetadataReader metadata, TypeDefinitionHandle type)
    {
        while (metadata.GetTypeDefinition(type).GetDeclaringType() is { IsNil: false } outer) type = outer;
        return metadata.GetString(metadata.GetTypeDefinition(type).Name);
    }

    /// <summary>The texts that a method loads. The instruction is one byte, 0x72, and the token of the text after it. Another instruction may look like one, which only adds a text.</summary>
    private static IEnumerable<string> TextsIn(PEReader file, MetadataReader metadata, MethodDefinitionHandle method)
    {
        int address = metadata.GetMethodDefinition(method).RelativeVirtualAddress;
        if (address == 0) yield break;
        byte[] code = file.GetMethodBody(address).GetILBytes()!;
        int size = metadata.GetHeapSize(HeapIndex.UserString);
        for (int i = 0; i + 4 < code.Length; i++)
        {
            int token = BinaryPrimitives.ReadInt32LittleEndian(code.AsSpan(i + 1));
            if (code[i] == 0x72 && token >> 24 == 0x70 && (token & 0xFFFFFF) < size) yield return metadata.GetUserString(MetadataTokens.UserStringHandle(token & 0xFFFFFF));
        }
    }

    private static Assembly Load(string path)
    {
        using var file = new MemoryStream(File.ReadAllBytes(path));
        return LoadedCopies.New(null).LoadFromStream(file);
    }

    private static void OnLargeStack(Action work)
    {
        Exception? failure = null;
        var thread = new Thread(() =>
        {
            try
            {
                work();
            }
            catch (Exception problem)
            {
                failure = problem;
            }
        }, maxStackSize: 64 << 20);
        thread.Start();
        thread.Join();
        if (failure is not null) System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(failure);
    }

    /// <summary>Null when a caller has no model, or a model that gives what .NET gives.</summary>
    private static string? Compare(CodeModels models, CilMethod method, MethodInfo compiled, MethodBase called, bool isFirst, ConcurrentDictionary<string, int> refused, out int runs)
    {
        runs = 0;
        MethodModel model;
        try
        {
            models.AddWithCondition(method);
            model = models.Methods.First(m => m.Model.Method.Equals(method)).Model;
        }
        catch (NotModeledException problem)
        {
            refused.AddOrUpdate(problem.Construct.Split(['`', '(', '<'])[0], 1, static (_, n) => n + 1);
            return null;
        }
        catch (Exception problem)
        {
            return $"the translator ends with {problem.GetType().Name}: {problem.Message}";
        }
        // A text that nobody has written out, such as that of an exception.
        if (model.Result.Kind == ModelTypeKind.Opaque) return null;
        var runner = new ModelRunner(models);
        IReadOnlyList<Type> leaves = CompiledCodeSupport.LeavesOf(model, compiled);
        bool mayBeLong = CallerWriter.MayBeLong(called);
        var random = new Random(1);
        object?[][] inputs = [.. CompiledCodeSupport.Inputs(leaves, random, !isFirst ? 60 : leaves.Count < 3 ? 500 : 200)];
        foreach (object?[] values in leaves.Any(static l => l.IsArray) ? inputs.Concat(WithLongArrays(leaves, inputs, random, inputs.Length / 5)) : inputs)
        {
            if (mayBeLong && CallerWriter.IsLarge(values)) continue;
            string? changed = null;
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, values, place => changed ??= place);
            // How much memory there is stands in no model.
            if (exception == "System.OutOfMemoryException") continue;
            ModelEnd end;
            try
            {
                end = runner.Follow(model, [.. given.Select(ModelRunner.OfConstant)], Steps);
            }
            catch (Exception problem)
            {
                return $"for ({Shown(given)}) the model cannot be followed: {problem.GetType().Name}, .NET {exception ?? "returns"}";
            }
            if (!end.Ended) continue;
            runs++;
            string wanted = exception ?? ModelRunner.Text(result is null ? null : ModelRunner.OfConstant(result));
            string got = end.Exception ?? ModelRunner.Text(end.Result);
            if (wanted != got || changed is not null)
                return $"for ({Shown(given)}) the model gives {got}, .NET {wanted}{(changed is null ? "" : " and changes " + changed)}";
        }
        return null;
    }

    private static string Shown(IEnumerable<ModelValue> given) => string.Join(", ", given.Select(static g => ModelRunner.Text(ModelRunner.OfConstant(g))));

    /// <summary>The same with several of the arrays one after the other: some methods read 16 bytes, and others go through several elements at a time.</summary>
    private static IEnumerable<object?[]> WithLongArrays(IReadOnlyList<Type> leaves, object?[][] inputs, Random random, int count)
    {
        for (int k = 0; k < count; k++)
        {
            object?[] made = [.. inputs[random.Next(inputs.Length)]];
            for (int i = 0; i < made.Length; i++)
            {
                if (!leaves[i].IsArray) continue;
                Array[] parts = [.. Enumerable.Range(0, 1 + random.Next(12)).Select(_ => (Array)inputs[random.Next(inputs.Length)][i]!)];
                Array all = Array.CreateInstance(leaves[i].GetElementType()!, parts.Sum(static p => p.Length));
                int at = 0;
                foreach (Array part in parts)
                {
                    part.CopyTo(all, at);
                    at += part.Length;
                }
                made[i] = all;
            }
            yield return made;
        }
    }
}
