// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Diagnostics.Tracing;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using System.Security;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Proving;

/// <summary>
/// The process in which an old test runs, and nothing else. .NET compiles each method when it is called for the first time, and says so. So everything that the test calls is known, whoever calls it and however it was found:
/// the project, its packages and .NET itself. <see cref="OldTestProcess"/> starts it.
/// </summary>
/// <remarks>
/// Two settings of .NET make that complete. With <c>DOTNET_ReadyToRun=0</c> it takes no code that was compiled before, and with <c>DOTNET_JitNoInline=1</c> no method becomes a part of another. Neither is taken on trust.
/// </remarks>
internal static class OldTestRun
{
    /// <summary>The argument with which this program is started for it. The path for the answer follows, and the pipe with the question.</summary>
    public const string Command = "--old-test";

    private const string Changed = "It loads the assemblies of a project by their paths.";

    // How often to try before there is no answer.
    private const int Tries = 1000;

    /// <summary>Whether this program can load assemblies that it was not built with.</summary>
    [FeatureSwitchDefinition("Diesis.Proving.OldTestRun.IsSupported")]
    [FeatureGuard(typeof(RequiresUnreferencedCodeAttribute))]
    [FeatureGuard(typeof(RequiresDynamicCodeAttribute))]
    [FeatureGuard(typeof(RequiresAssemblyFilesAttribute))]
    private static bool IsSupported { get; } = RuntimeFeature.IsDynamicCodeSupported;

    /// <summary>Runs the test that the question names, and writes what ran.</summary>
    /// <param name="path">Where the answer belongs.</param>
    /// <param name="pipe">From where the question comes. It stays open as long as the one who asks is there.</param>
    public static int Start(string path, string pipe)
    {
        if (IsSupported) Run(path, pipe);
        Console.Error.WriteLine("This build of Diesis cannot run a test.");
        return 1;
    }

    [DoesNotReturn]
    [RequiresAssemblyFiles(Changed)]
    [RequiresDynamicCode(Changed)]
    [RequiresUnreferencedCode(Changed)]
    private static void Run(string path, string pipe)
    {
        // Not with a class for pipes: what .NET has compiled for that before the test would not be seen when the test uses it.
        var input = new FileStream(new SafeFileHandle(nint.Parse(pipe, CultureInfo.InvariantCulture), ownsHandle: true), FileAccess.Read, bufferSize: 0);
        OldTestQuestion question = OldTestQuestion.Read(input);
        // Nobody waits for the answer any more when the one who has asked is gone.
        new Thread(() =>
        {
            while (input.ReadByte() >= 0)
            {
            }
            Environment.Exit(1);
        })
        { IsBackground = true }.Start();
        Console.SetIn(TextReader.Null);

        Events? events = null;
        OldTestAnswer answer;
        try
        {
            string dotnet = RuntimeEnvironment.GetRuntimeDirectory();
            events = new Events();
            var goingOn = new StillGoingOn(events, events.Mark);
            goingOn.Begin();
            events.Begin();
            // The dynamic one has the methods with which this class listens.
            Assembly[] before = [.. AppDomain.CurrentDomain.GetAssemblies().Where(static a => !a.IsDynamic)];
            if (before.FirstOrDefault(a => a != typeof(OldTestRun).Assembly && !a.Location.StartsWith(dotnet, StringComparison.Ordinal)) is { } early)
                throw new CodeNotReadException($"{early.GetName().Name} was there before the old test. Nobody can tell what it has done.");
            string? failure = Call(question);
            if (failure is null) End(events, goingOn);
            answer = failure is null ? events.End(before) : new OldTestAnswer(OldTestOutcome.Failed, failure, dotnet, [], [], []);
        }
        catch (CodeNotReadException problem)
        {
            answer = new OldTestAnswer(OldTestOutcome.Refused, problem.Message, RuntimeEnvironment.GetRuntimeDirectory(), [], [], []);
        }
        answer.Write(path);
        // A thread of the test may still run.
        Environment.Exit(0);
    }

    /// <summary>Waits for what the test has begun. What an object does when nobody has it any more is part of that, and can begin something else.</summary>
    [RequiresDynamicCode("It compiles a method.")]
    private static void End(Events events, StillGoingOn goingOn)
    {
        for (int i = 0; i < Tries; i++)
        {
            (long, int) before = goingOn.Rest();
            events.Collect();
            if (goingOn.Rest() == before) return;
        }
        throw new CodeNotReadException("The old test has ended, and the finalizers of its objects begin something again and again.");
    }

    /// <returns>What it has thrown, or null.</returns>
    [RequiresAssemblyFiles(Changed)]
    [RequiresDynamicCode(Changed)]
    [RequiresUnreferencedCode(Changed)]
    private static string? Call(OldTestQuestion question)
    {
        string folder = Path.GetDirectoryName(question.Tests)!;
        // Its own list of assemblies names those that stand beside the test program. The tests can be in another folder.
        AssemblyLoadContext.Default.Resolving += (context, name) => Path.Combine(folder, name.Name + ".dll") is var path && File.Exists(path) ? context.LoadFromAssemblyPath(path) : null;
        CultureInfo.CurrentCulture = CultureInfo.GetCultureInfo(question.Culture);
        CultureInfo.CurrentUICulture = CultureInfo.GetCultureInfo(question.Language);
        AppContext.SetData("APP_CONTEXT_BASE_DIRECTORY", question.BaseFolder);
        try
        {
            if (question.Program.Length > 0) Assembly.SetEntryAssembly(Assembly.Load(new AssemblyName(question.Program)));
        }
        catch (FileNotFoundException)
        {
            // The program that runs the tests need not stand beside them.
        }

        Assembly tests = AssemblyLoadContext.Default.LoadFromAssemblyPath(question.Tests);
        if (tests.ManifestModule.ModuleVersionId != question.Build) throw new CodeNotReadException($"{question.Tests} is not the build of the old test that is loaded.");
        Type declaring = Type.GetType(question.Declaring, throwOnError: true)!;
        MethodInfo test = declaring.GetMethods(BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly).Single(m => m.MetadataToken == question.Token);
        try
        {
            object? self = null;
            if (question.Object.Length > 0)
            {
                Type type = Type.GetType(question.Object, throwOnError: true)!;
                self = type.GetConstructor(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, [])!.Invoke(BindingFlags.DoNotWrapExceptions, null, null, null);
                if (OldTestObject.Of(self) != question.Fields) throw new CodeNotReadException($"The object of the old test is not as its constructor makes one: a field has another value. {OldTestObject.Advice(type)}");
            }
            test.Invoke(self, BindingFlags.DoNotWrapExceptions, null, [question.Reason], null);
            return null;
        }
        catch (Exception problem) when (problem is not CodeNotReadException)
        {
            return problem.ToString();
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    private static int Whole(int x) => Part(x) + 1;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int Part(int x) => x;

    /// <summary>The types with these numbers.</summary>
    /// <param name="types">The numbers that .NET has told, and the types.</param>
    /// <param name="first">The first number.</param>
    /// <param name="last">The last one.</param>
    /// <exception cref="CodeNotReadException">One of them is missing.</exception>
    internal static nint[] Between(IReadOnlyDictionary<uint, nint> types, uint first, uint last)
    {
        nint[] all = [.. types.Where(t => t.Key >= first && t.Key <= last).Select(static t => t.Value)];
        if (all.Length != last - first + 1) throw new CodeNotReadException("Some of what .NET says about the types that it loads was lost, or one could not be loaded.");
        return all;
    }

    /// <summary>A file that was loaded more often than it is there, or null.</summary>
    /// <param name="loaded">Each file that was loaded, once for each time.</param>
    /// <param name="there">The files of the assemblies that are there.</param>
    internal static string? Unloaded(IEnumerable<string> loaded, IReadOnlyCollection<string> there) => loaded.GroupBy(static f => f).FirstOrDefault(f => f.Count() > there.Count(t => t == f.Key))?.Key;

    private readonly record struct Compiled(ulong Module, int Token, string Type, string Name, bool IsDynamic, bool IsNative);

    /// <summary>What .NET compiles from now on.</summary>
    private sealed class Events : EventListener
    {
        private const EventKeywords Collector = (EventKeywords)0x1, Loader = (EventKeywords)0x8, JustInTime = (EventKeywords)0x10, Interop = (EventKeywords)0x2000, Threads = (EventKeywords)0x80010000, Types = (EventKeywords)0x8000000000;

        private const int Losses = 30, Collections = 100;

        // .NET makes such an object again at each collection, and one for each method without a name. They run nothing of a test.
        private static readonly string[] s_ofDotnet = ["System.Gen2GcCallback", "System.Reflection.Emit.DynamicResolver", "System.Reflection.Emit.DynamicResolver+DestroyScout"];
        private readonly HashSet<nint> _ofDotnet;

        // An event comes within this time if it is not lost. Then another one is sent, and not for ever.
        private static readonly TimeSpan s_patience = TimeSpan.FromSeconds(10);

        private readonly ConcurrentQueue<Compiled> _all = [];
        private readonly ConcurrentDictionary<ulong, OldTestModule> _modules = [];
        private readonly ConcurrentQueue<string> _files = [];
        private readonly ConcurrentDictionary<uint, nint> _types = [];
        private Type _ownType = typeof(Events);
        private uint _firstType;
        private volatile string _mark = "";
        private readonly ManualResetEventSlim _marked = new();
        private int _count;
        private int _missing;
        private int _finalized;
        private int _others;
        private int _lost;

        public override void Dispose()
        {
            _marked.Dispose();
            base.Dispose();
        }

        [RequiresUnreferencedCode(Changed)]
        public Events()
        {
            _ofDotnet = [.. s_ofDotnet.Select(static n => typeof(object).Assembly.GetType(n, throwOnError: true)!.TypeHandle.Value)];
            // All of them at once. At a second time .NET ends what it has begun for the first, beside the one who asks, and when that comes last, no event comes any more.
            foreach (EventSource source in EventSource.GetSources())
                if (source.Name == "Microsoft-Windows-DotNETRuntime") EnableEvents(source, EventLevel.Verbose, Collector | Loader | JustInTime | Interop | Threads | Types);
        }

        /// <summary>Makes sure that .NET tells everything.</summary>
        [RequiresDynamicCode("It compiles a method.")]
        public void Begin()
        {
            _missing = Missing();
            _firstType = LoadType();
            // The first is compiled already in the files of .NET, and the second would become a part of the one that calls it.
            SecurityElement.Escape("");
            Whole(1);
            Missing();
            if (!_all.Any(static m => m is { Type: "System.Security.SecurityElement", Name: nameof(SecurityElement.Escape) }) || !_all.Any(static m => m.Type == typeof(OldTestRun).FullName && m.Name == nameof(Part)))
                throw new CodeNotReadException("This .NET does not say of each method that it runs.");
        }

        /// <summary>Waits until everything that ran has been said, and makes sure that nothing of it was lost.</summary>
        /// <param name="before">The assemblies that were there before the test. Of those from before anybody listened, .NET says nothing.</param>
        [RequiresAssemblyFiles(Changed)]
        [RequiresDynamicCode("It compiles a method.")]
        [RequiresUnreferencedCode(Changed)]
        public OldTestAnswer End(Assembly[] before)
        {
            // .NET compiles some methods a second time, beside the test. One of these can be counted already and not said.
            for (int i = 0; i < Tries; i++)
                if (Missing() == _missing) return Answer(before);
            throw new CodeNotReadException("Some of what .NET says about the methods that ran was lost.");
        }

        /// <summary>Loads a type that nobody else has, and gives its number. .NET counts them.</summary>
        [RequiresDynamicCode("It loads a type and compiles a method.")]
        private uint LoadType()
        {
            _ownType = _ownType.MakeArrayType();
            nint made = _ownType.TypeHandle.Value;
            for (int i = 0; i < Losses; i++)
                if (Mark() && _types.FirstOrDefault(t => t.Value == made) is { Value: not 0 } said) return said.Key;
            throw new CodeNotReadException("This .NET does not say which types it loads.");
        }

        /// <summary>The types of others that were loaded. Each is looked for among those that are there: one that was unloaded has an address that leads nowhere.</summary>
        [RequiresAssemblyFiles(Changed)]
        [RequiresDynamicCode("It loads a type and compiles a method.")]
        [RequiresUnreferencedCode(Changed)]
        private OldTestType[] LoadedTypes()
        {
            uint last = LoadType();
            HashSet<nint> loaded = [.. Between(_types, _firstType, last)];
            Assembly[] there = [.. AppDomain.CurrentDomain.GetAssemblies().Where(static a => !a.IsDynamic)];
            if (Unloaded(_files, [.. there.Select(static a => a.Location)]) is { } gone)
                throw new CodeNotReadException($"The old test loads {(gone.Length == 0 ? "an assembly from bytes" : gone)} and unloads it. Nobody can tell what it has looked at there.");
            // Arrays and the like are not among these, and neither is a generic type with its arguments. What they are made of is loaded by itself.
            return [.. there.Where(static a => a != typeof(OldTestRun).Assembly && !a.Location.StartsWith(RuntimeEnvironment.GetRuntimeDirectory(), StringComparison.Ordinal)).SelectMany(TypesOf).Where(t => loaded.Contains(t.TypeHandle.Value))
                .Select(static t => new OldTestType(t.Assembly.Location, t.MetadataToken, t.FullName ?? t.Name))];
        }

        [RequiresUnreferencedCode(Changed)]
        private static IEnumerable<Type> TypesOf(Assembly assembly)
        {
            try
            {
                return assembly.GetTypes();
            }
            catch (ReflectionTypeLoadException some)
            {
                // One that cannot be loaded now could not be loaded before.
                return some.Types.OfType<Type>();
            }
        }

        /// <summary>Lets go of every object that nobody has any more, until only those come back that .NET always makes again.</summary>
        [RequiresDynamicCode("It compiles a method.")]
        public void Collect()
        {
            Mark();
            for (int i = 0; i < Collections; i++)
            {
                int all = Volatile.Read(ref _finalized), others = Volatile.Read(ref _others);
                GC.Collect();
                GC.WaitForPendingFinalizers();
                long found = GC.GetGCMemoryInfo(GCKind.FullBlocking).FinalizationPendingCount;
                // .NET counts them, too. So none of them is lost here.
                if (Mark() && Volatile.Read(ref _finalized) - all == found && Volatile.Read(ref _others) == others) return;
            }
            throw new CodeNotReadException("The old test has ended, and its objects have finalizers that make new ones again and again. Nobody can see what the last one runs.");
        }

        /// <summary>How many methods .NET has compiled without saying so here: those from before. It is the same twice.</summary>
        [RequiresDynamicCode("It compiles a method.")]
        private int Missing()
        {
            for (int i = 0, last = -1; i < Tries; i++)
            {
                long before = JitInfo.GetCompiledMethodCount();
                if (!Mark()) continue;
                int now = (int)(before + 1 - Volatile.Read(ref _count));
                // Otherwise something else was compiled meanwhile, and nobody can tell on which side of the mark it is.
                if (JitInfo.GetCompiledMethodCount() != before + 1) continue;
                if (now == last) return now;
                last = now;
            }
            throw new CodeNotReadException("The events in which .NET says what it compiles do not end.");
        }

        /// <summary>The events arrive later, but in order. So everything that came before is here when a method that nobody else has is here.</summary>
        [RequiresDynamicCode("It compiles a method.")]
        public bool Mark()
        {
            string name = "Mark" + Guid.NewGuid().ToString("N");
            _marked.Reset();
            _mark = name;
            var mark = new DynamicMethod(name, typeof(void), []);
            mark.GetILGenerator().Emit(OpCodes.Ret);
            mark.CreateDelegate<Action>()();
            bool isHere = _marked.Wait(s_patience);
            _lost = isHere ? 0 : _lost + 1;
            return _lost < Losses ? isHere : throw new CodeNotReadException("The events in which .NET says what it compiles do not arrive.");
        }

        protected override void OnEventWritten(EventWrittenEventArgs eventData)
        {
            base.OnEventWritten(eventData);
            if (eventData.PayloadNames is not { } names || eventData.Payload is not { } values || eventData.EventName is not { } kind) return;
            object? Value(string name) => names.IndexOf(name) is >= 0 and int at ? values[at] : null;
            string Text(string name) => Value(name) as string ?? "";
            uint Number(string name) => Value(name) as uint? ?? 0;
            ulong module = Value("ModuleID") as ulong? ?? 0;
            if (kind.StartsWith("MethodLoadVerbose", StringComparison.Ordinal))
            {
                string name = Text("MethodName");
                _all.Enqueue(new(module, (int)Number("MethodToken"), Text("MethodNamespace"), name, (Number("MethodFlags") & 1) != 0, false));
                Interlocked.Increment(ref _count);
                if (name == _mark) _marked.Set();
            }
            else if (kind.StartsWith("ILStubGenerated", StringComparison.Ordinal))
            {
                // The other direction is a call from outside, and what that calls is compiled.
                if ((Number("StubFlags") & 1) == 0) _all.Enqueue(new(module, (int)Number("ManagedInteropMethodToken"), Text("ManagedInteropMethodNamespace"), Text("ManagedInteropMethodName"), false, true));
            }
            else if (kind.StartsWith("FinalizeObject", StringComparison.Ordinal))
            {
                if (!_ofDotnet.Contains(Value("TypeID") as nint? ?? 0)) Interlocked.Increment(ref _others);
                Interlocked.Increment(ref _finalized);
            }
            else if (kind.StartsWith("TypeLoadStop", StringComparison.Ordinal))
            {
                _types[Number("TypeLoadStartID")] = unchecked((nint)(Value("TypeID") as ulong? ?? 0));
            }
            else if (kind.StartsWith("ModuleLoad", StringComparison.Ordinal))
            {
                var loaded = new OldTestModule(Text("ModuleILPath"), (Number("ModuleFlags") & 4) != 0);
                _modules[module] = loaded;
                // For one that comes from bytes it says its name, and an assembly has none for a place.
                if (!loaded.IsDynamic) _files.Enqueue(Path.IsPathRooted(loaded.Path) ? loaded.Path : "");
            }
        }

        [RequiresAssemblyFiles(Changed)]
        [RequiresDynamicCode("It loads a type and compiles a method.")]
        [RequiresUnreferencedCode(Changed)]
        private OldTestAnswer Answer(Assembly[] before)
        {
            // To look at the types runs methods of this class and not of the test. So this comes first.
            Compiled[] all = [.. _all];
            OldTestType[] types = LoadedTypes();
            var modules = new List<OldTestModule>();
            var ran = new List<OldTestMethod>();
            // What listens here, and what makes the object and calls the test, is not of the test.
            string[] own = [.. new[] { typeof(OldTestRun), typeof(OldTestObject), typeof(OldTestModule), typeof(OldTestQuestion), typeof(StillGoingOn) }.Select(static t => t.FullName!)];
            foreach (IGrouping<ulong, Compiled> part in all.Where(m => !m.IsDynamic && !own.Contains(m.Type.Split('+')[0])).Distinct().GroupBy(static m => m.Module))
            {
                if (!_modules.TryGetValue(part.Key, out OldTestModule? module))
                {
                    // A call by address has no name.
                    module = before.FirstOrDefault(a => part.Any(m => IsOf(a, m)) && part.All(m => IsOf(a, m) || m is { IsNative: true, Token: 0 })) is { } known ? new OldTestModule(known.Location, false)
                        : throw new CodeNotReadException($"{part.First().Type}.{part.First().Name} ran, and .NET does not say from which file.");
                }
                ran.AddRange(part.Select(m => new OldTestMethod(modules.Count, m.Token, $"{m.Type}.{m.Name}", m.IsNative)));
                modules.Add(module);
            }
            return new OldTestAnswer(OldTestOutcome.Passed, "", RuntimeEnvironment.GetRuntimeDirectory(), modules, ran, types);

            // Of a generic type the arguments follow the name.
            static bool IsOf(Assembly assembly, Compiled method) => assembly.GetType(method.Type.Split('[')[0]) is { } type
                && type.GetMembers(BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly).Any(m => m.MetadataToken == method.Token && m.Name == method.Name);
        }
    }
}

/// <summary>Which old test to run, and how the program is set up that asks.</summary>
/// <param name="Tests">The file with the test.</param>
/// <param name="Build">The number that the compiler has given it.</param>
/// <param name="Declaring">The type that has the method.</param>
/// <param name="Token">Its number there.</param>
/// <param name="Object">The class of the object that it is called for, or nothing for a static one.</param>
/// <param name="Fields">What that object has in its fields.</param>
/// <param name="Reason">What the test is given.</param>
/// <param name="Program">The name of the assembly with which the program began.</param>
/// <param name="BaseFolder">Where the program has its files.</param>
/// <param name="Culture">How it writes numbers.</param>
/// <param name="Language">The language of its texts.</param>
internal sealed record OldTestQuestion(string Tests, Guid Build, string Declaring, int Token, string Object, string Fields, string Reason, string Program, string BaseFolder, string Culture, string Language)
{
    public void Write(Stream stream)
    {
        using var to = new BinaryWriter(stream, Encoding.UTF8, leaveOpen: true);
        to.Write(Token);
        to.Write(Build.ToByteArray());
        foreach (string text in new[] { Tests, Declaring, Object, Fields, Reason, Program, BaseFolder, Culture, Language }) to.Write(text);
    }

    public static OldTestQuestion Read(Stream stream)
    {
        using var from = new BinaryReader(stream, Encoding.UTF8, leaveOpen: true);
        int token = from.ReadInt32();
        var build = new Guid(from.ReadBytes(16));
        string tests = from.ReadString(), declaring = from.ReadString(), type = from.ReadString(), fields = from.ReadString(), reason = from.ReadString();
        return new OldTestQuestion(tests, build, declaring, token, type, fields, reason, from.ReadString(), from.ReadString(), from.ReadString(), from.ReadString());
    }
}
