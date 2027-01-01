// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Diagnostics.CodeAnalysis;
using System.Diagnostics.Tracing;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.CompilerServices;
using System.Runtime.Loader;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.Proving;

/// <summary>
/// Runs an old test once and finds which methods of the project run. .NET compiles a method when it is called for the first time, and says so. For that the test
/// runs in a second copy of the project's assemblies, in which nothing has been called yet.
/// </summary>
internal static class WatchedTest
{
    // Long enough for a machine that does ten other things. When it is over there is an exception and no answer.
    private static readonly TimeSpan s_patience = TimeSpan.FromMinutes(1);

    /// <summary>
    /// The copies of all old tests, which stay until the process ends. .NET 10 and 11 can crash when one is unloaded while other tests throw exceptions in copies of their own
    /// (dotnet/runtime#140074). An old test that ends the process is worse than one that keeps memory.
    /// </summary>
    private static readonly ConcurrentBag<AssemblyLoadContext> s_kept = [];

    /// <returns>
    /// The methods, as they are in the assemblies that are loaded already. <c>IsCertain</c> is false for one that another test may have called at the same time, because .NET does not say of
    /// which copy it is.
    /// </returns>
    /// <exception cref="CodeNotReadException">The test cannot be run in this way.</exception>
    [RequiresAssemblyFiles("The assemblies are loaded a second time from their files.")]
    [RequiresDynamicCode("The assemblies are loaded a second time.")]
    [RequiresUnreferencedCode("The assemblies are loaded a second time.")]
    public static IReadOnlyCollection<(MethodBase Method, bool IsCertain)> Run(Action<string> test, string reason, ProjectAssemblies project)
    {
        if (AppContext.TryGetSwitch("System.Diagnostics.Tracing.EventSource.IsSupported", out bool isOn) && !isOn) throw new CodeNotReadException("This program is built without the events in which .NET says what it compiles.");
        Assembly tests = test.Method.Module.Assembly;
        var copy = new Copy();
        s_kept.Add(copy);
        foreach (string path in Directory.GetFiles(Path.GetDirectoryName(tests.Location) ?? "", "*.dll"))
            if (project.Contains(Path.GetFileNameWithoutExtension(path))) copy.LoadFromAssemblyPath(path);
        MethodInfo again = (MethodInfo)copy.LoadFromAssemblyPath(tests.Location).ManifestModule.ResolveMethod(test.Method.MetadataToken)!;
        object? self = again.IsStatic ? null : SameObject(test.Target!, again.DeclaringType!);
        using Events events = Listen();
        again.Invoke(self, BindingFlags.DoNotWrapExceptions, null, [reason], null);
        events.WaitForMark(s_patience);
        Assembly[] ofTheProject = [.. copy.Assemblies.Where(a => project.Contains(a))];
        Compiled[] compiled = events.UntilNow();
        AssemblyLoadContext original = AssemblyLoadContext.GetLoadContext(tests) ?? AssemblyLoadContext.Default;
        return [.. MethodsOf([.. copy.Assemblies], ofTheProject, original, compiled, events).GroupBy(static m => m.Method).Select(static m => (m.Key, m.Any(static o => o.IsCertain)))];
    }

    /// <summary>
    /// Events that do arrive. On a busy machine .NET now and then hands on nothing to a listener that begins just after another one has ended. Nothing has run yet, so a new one loses nothing.
    /// </summary>
    [RequiresDynamicCode("It compiles a method.")]
    private static Events Listen()
    {
        const int Tries = 3;
        for (int i = 1; ; i++)
        {
            var events = new Events();
            try
            {
                events.WaitForMark(s_patience / Tries);
                return events;
            }
            catch (CodeNotReadException) when (i < Tries)
            {
                events.Dispose();
            }
            catch
            {
                events.Dispose();
                throw;
            }
        }
    }

    /// <summary>The object of a lambda without variables, or one of a test class that needs nothing.</summary>
    [RequiresUnreferencedCode("It calls a constructor that nothing else has to name.")]
    private static object SameObject(object self, Type type)
    {
        ConstructorInfo? make = type.GetConstructor(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, []);
        if (make is null || type.Name.Contains("DisplayClass", StringComparison.Ordinal))
            throw new CodeNotReadException($"To run the old test a second time, an object of {self.GetType().Name} is needed, and only the test itself can make one. "
                + "Give Otherwise a lambda that uses no variables and nothing of the test class.");
        return make.Invoke(null);
    }

    /// <summary>
    /// The project's assemblies once more. All others are shared. Each method of such a copy is compiled when it is called, and .NET says so. In one that cannot be collected it would take code that is in the
    /// file already (ReadyToRun) and say nothing.
    /// </summary>
    private sealed class Copy() : AssemblyLoadContext("The old test", isCollectible: true)
    {
        protected override Assembly? Load(AssemblyName assemblyName) => Assemblies.FirstOrDefault(a => a.GetName().Name == assemblyName.Name);
    }

    /// <summary>
    /// The methods of the copies among those that were compiled. Other tests may run at the same time and use the assemblies that were loaded first. What is compiled for them is
    /// of other modules.
    /// </summary>
    [RequiresDynamicCode("It compiles a method.")]
    [RequiresUnreferencedCode("It looks for methods by their names.")]
    private static IEnumerable<(MethodBase Method, bool IsCertain)> MethodsOf(Assembly[] copies, Assembly[] ofTheProject, AssemblyLoadContext original, Compiled[] compiled, Events events)
    {
        // The assembly of the tests is one of them. A method of the project can have become part of a method there.
        Assembly[] used = [.. copies.Where(a => compiled.Any(m => TypeOf(a, m.Type) is not null))], named = [.. used.Intersect(ofTheProject)];
        ulong[] modules = [.. used.Select(a => events.ModuleOf(a, compiled))];
        Assembly[] shared = [.. AppDomain.CurrentDomain.GetAssemblies().Where(a => !a.IsDynamic && !copies.Any(c => c.GetName().Name == a.GetName().Name))];
        // Without the number of a module, the names decide alone. That can only be too much.
        bool isExact = !modules.Contains(0UL);
        foreach (Compiled method in compiled)
        {
            bool isCertain = method.Module != 0 && modules.Contains(method.Module), isOfOthers = isExact && method.Module != 0 && !isCertain;
            // Code of .NET, which all tests share, can have a method of the project in it. Its module does not say for whom.
            if (isOfOthers && (method.Within is null || (used.Any(a => TypeOf(a, method.Within) is not null) && !shared.Any(a => TypeOf(a, method.Within) is not null)))) continue;
            foreach (Assembly copy in named)
            {
                if (TypeOf(copy, method.Type) is not { } declaring || original.LoadFromAssemblyName(copy.GetName()).GetType(declaring.FullName!) is not { } known) continue;
                foreach (MethodBase one in known.GetMembers(Declared).OfType<MethodBase>())
                    if (one.Name == method.Name && (method.Token == 0 || one.MetadataToken == method.Token)) yield return (one, isCertain);
            }
        }
    }

    private const BindingFlags Declared = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;

    /// <param name="assembly">Where it is defined.</param>
    /// <param name="name">As in an event. Of a generic type the arguments follow the name.</param>
    [RequiresUnreferencedCode("It looks for a type by its name.")]
    private static Type? TypeOf(Assembly assembly, string name) => name.IndexOf('[', StringComparison.Ordinal) is >= 0 and int end ? assembly.GetType(name[..end]) : assembly.GetType(name);

    /// <summary>A method that .NET has compiled.</summary>
    /// <param name="Type">The type it is in, as the event writes it.</param>
    /// <param name="Name">Its name there.</param>
    /// <param name="Token">0 for a method that became part of another one: the events give only its name, and then all of that name count.</param>
    /// <param name="Method">The number that .NET has given to the method, 0 for one that became part of another.</param>
    /// <param name="Module">The number of the module that it is in. For a method that became part of another, the module of that one. 0 when it is not certain.</param>
    /// <param name="Within">The type of the method that it became part of.</param>
    private readonly record struct Compiled(string Type, string Name, int Token, ulong Method, ulong Module, string? Within);

    /// <summary>A method that a thread has begun to compile.</summary>
    private readonly record struct Begun(string Type, string Name, ulong Method, ulong Module);

    /// <summary>What .NET compiles from now on, in this whole process.</summary>
    private sealed class Events : EventListener
    {
        private const EventKeywords JustInTime = (EventKeywords)0x10, Inlining = (EventKeywords)0x1000;

        private readonly ConcurrentQueue<Compiled> _compiled = [];

        /// <summary>For each thread, the methods that it has begun to compile and not ended. To compile one, .NET may have to run others first, and compile them on the same thread.</summary>
        private readonly ConcurrentDictionary<long, ImmutableList<Begun>> _begun = [];
        private readonly ConcurrentDictionary<string, TaskCompletionSource> _marks = [];

        public Events()
        {
            foreach (EventSource source in EventSource.GetSources())
                if (source.Name == "Microsoft-Windows-DotNETRuntime") EnableEvents(source, EventLevel.Verbose, JustInTime | Inlining);
        }

        /// <summary>The events arrive later, but in order. So everything that came before is here when a method that nobody else has is here.</summary>
        [RequiresDynamicCode("It compiles a method.")]
        public void WaitForMark(TimeSpan patience)
        {
            string name = "Mark" + Guid.NewGuid().ToString("N");
            // The event may still come when nobody waits for it any more.
            var seen = new TaskCompletionSource(TaskCreationOptions.RunContinuationsAsynchronously);
            _marks[name] = seen;
            var mark = new DynamicMethod(name, typeof(void), []);
            mark.GetILGenerator().Emit(OpCodes.Ret);
            mark.CreateDelegate<Action>()();
            if (!seen.Task.Wait(patience)) throw new CodeNotReadException("The events in which .NET says what it compiles do not arrive.");
            _marks.TryRemove(name, out _);
        }

        protected override void OnEventWritten(EventWrittenEventArgs eventData)
        {
            if (eventData.PayloadNames is not { } names || eventData.Payload is not { } values) return;
            object? Value(string name) => names.IndexOf(name) is >= 0 and int at ? values[at] : null;
            string Text(string name) => Value(name) as string ?? "";
            if (eventData.EventName?.StartsWith("MethodLoadVerbose", StringComparison.Ordinal) == true)
            {
                string type = Text("MethodNamespace"), name = Text("MethodName");
                if (_marks.TryGetValue(name, out TaskCompletionSource? mark)) mark.TrySetResult();
                ulong method = Value("MethodID") as ulong? ?? 0;
                _compiled.Enqueue(new(type, name, (int)(Value("MethodToken") as uint? ?? 0), method, Value("ModuleID") as ulong? ?? 0, null));
                if (_begun.TryGetValue(eventData.OSThreadId, out var begun) && begun.FindLastIndex(b => b.Method == method) is >= 0 and int ended) _begun[eventData.OSThreadId] = begun.RemoveAt(ended);
            }
            else if (eventData.EventName?.StartsWith("MethodJittingStarted", StringComparison.Ordinal) == true)
            {
                var one = new Begun(Text("MethodNamespace"), Text("MethodName"), Value("MethodID") as ulong? ?? 0, Value("ModuleID") as ulong? ?? 0);
                _begun.AddOrUpdate(eventData.OSThreadId, _ => [one], (_, all) => all.Add(one));
            }
            else if (eventData.EventName?.StartsWith("MethodJitInliningSucceeded", StringComparison.Ordinal) == true)
            {
                string within = Text("MethodBeingCompiledNamespace"), its = Text("MethodBeingCompiledName");
                // Begun before anybody listened, and so before the old test ran.
                if (!_begun.TryGetValue(eventData.OSThreadId, out var begun) || begun.IsEmpty) return;
                // The event does not say which module the whole is in. The one at the beginning did. When that is not certain, the names decide.
                ulong[] modules = [.. begun.Where(b => b.Type == within && b.Name == its).Select(static b => b.Module).Distinct()];
                _compiled.Enqueue(new(Text("InlineeNamespace"), Text("InlineeName"), 0, 0, modules.Length == 1 ? modules[0] : 0, within));
            }
        }

        /// <summary>All of now. Nothing here waits for a method that is still being compiled, for its beginning has said already whose it is.</summary>
        public Compiled[] UntilNow() => [.. _compiled];

        /// <summary>The number that .NET has given to the module of an assembly, 0 when that cannot be found out. A method tells it, and if none was compiled, one is.</summary>
        [RequiresUnreferencedCode("It looks at the methods of an assembly.")]
        [RequiresDynamicCode("It compiles a method.")]
        public ulong ModuleOf(Assembly assembly, Compiled[] compiled)
        {
            if (Among(compiled) is not 0 and ulong found) return found;
            MethodBase? one = assembly.GetTypes().Where(static t => !t.ContainsGenericParameters).SelectMany(static t => t.GetMembers(Declared).OfType<MethodBase>())
                .FirstOrDefault(static m => !m.ContainsGenericParameters && m.GetMethodBody() is not null);
            if (one is null) return 0;
            RuntimeHelpers.PrepareMethod(one.MethodHandle);
            WaitForMark(s_patience);
            return Among([.. _compiled]);

            ulong Among(Compiled[] all) => all.FirstOrDefault(m => m.Token != 0 && m.Method != 0 && TypeOf(assembly, m.Type) is { ContainsGenericParameters: false } type
                && type.GetMembers(Declared).OfType<MethodBase>().Any(o => o.MetadataToken == m.Token && !o.ContainsGenericParameters && (ulong)o.MethodHandle.Value == m.Method)).Module;
        }
    }
}
