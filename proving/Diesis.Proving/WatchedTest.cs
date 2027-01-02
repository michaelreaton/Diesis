// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.InteropServices;
using System.Runtime.Loader;

namespace Diesis.Proving;

/// <summary>
/// Runs an old test once, in a process of its own, and finds which methods of the project run. It gives an answer only when nothing else can have run: what nobody can see there is refused, with its name.
/// </summary>
internal static class WatchedTest
{
    private const string Nobody = "Nobody can see what runs there, so no proof can take the place of the test.", Later = "gives .NET something to call at another time";

    /// <summary>The parts of .NET that can start another program or talk to one. No other part of it does, and a test looks for that in the .NET that runs.</summary>
    internal static readonly string[] WaysOut = ["System.Diagnostics.Process", "System.IO.Pipes", "System.Net.HttpListener", "System.Net.Quic", "System.Net.Sockets"];

    // How the functions of the operating system begin that only look at processes. What is not among these is refused, also when a later .NET brings it.
    private static readonly string[] s_onlyLook = ["Access", "CloseHandle", "ConvertError", "Enum", "FormatMessage", "Get", "Is", "K32", "mach_", "MultiByteToWideChar", "NtQuery", "Open", "proc_", "Query", "ReadLink", "SchedGet", "Stat", "StrError", "SysConf", "WideCharToMultiByte"];

    // Questions to the TestContext of a framework that have the same answer everywhere. Each other one is about what is there when a test runs.
    private static readonly string[] s_sameEverywhere = ["get_Current", "get_CurrentContext", "get_CancellationToken", "get_Out", "get_Error", "get_Progress", "get_TestOutputHelper", "Write", "WriteLine", "SendDiagnosticMessage"];

    // With these .NET loads a library of somebody else, or calls a function in one.
    private static readonly string[] s_native = ["System.Runtime.InteropServices.NativeLibrary.", "System.Runtime.InteropServices.Marshal.GetDelegateForFunctionPointer", "System.Runtime.InteropServices.Marshal.Prelink",
        "System.Runtime.InteropServices.Marshal.GetIDispatchForObject", "System.Runtime.InteropServices.Marshal.GetIUnknownForObject", "System.Runtime.InteropServices.Marshal.GetComInterfaceForObject",
        "System.Runtime.Loader.AssemblyLoadContext.LoadUnmanagedDllFromPath", "System.Type.GetTypeFromProgID", "System.Type.GetTypeFromCLSID", "System.Reflection.Emit.DynamicILGenerator.EmitCalli",
        "System.Reflection.Emit.RuntimeILGenerator.EmitCalli"];

    // When an assembly of .NET needs its first function of the system, .NET asks here whether the program wants to find the library itself. That needs `NativeLibrary.SetDllImportResolver`, which is one of the above.
    private const string AsksForLibrary = "System.Runtime.InteropServices.NativeLibrary.LoadLibraryCallbackStub";

    // And with these it calls something back at a time of its own, and nothing tells that it will.
    private static readonly string[] s_later = ["System.AppDomain.add_ProcessExit", "System.AppDomain.add_DomainUnload", "System.Runtime.Loader.AssemblyLoadContext.add_Unloading", "System.Threading.ThreadPool.RegisterWaitForSingleObject",
        "System.Threading.ThreadPoolBoundHandle.BindHandle", "System.Threading.ThreadPool.BindHandle", "System.Threading.ThreadPool.UnsafeQueueNativeOverlapped"];

    // Whatever else .NET calls back is a function that it has given to the operating system. These run only while that is asked for them, or run nothing but .NET. What is not among them is refused, also when a later .NET brings it.
    private static readonly string[] s_atOnce = ["System.Globalization.", "System.ConsolePal.InvalidateTerminalSettings"];

    /// <param name="test">The old test.</param>
    /// <param name="reason">What it is given.</param>
    /// <param name="project">Which assemblies belong to the project.</param>
    /// <param name="code">The code of the project that is loaded here.</param>
    /// <exception cref="CodeNotReadException">The test cannot be run in this way, or it does something that cannot be seen.</exception>
    /// <exception cref="NotModeledException">The code of a method that ran cannot be read.</exception>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public static IReadOnlyCollection<CodeUse> Run(Action<string> test, string reason, ProjectAssemblies project, LoadedCode code)
    {
        if (AppContext.TryGetSwitch("System.Diagnostics.Tracing.EventSource.IsSupported", out bool isOn) && !isOn) throw new CodeNotReadException("This program is built without the events in which .NET says what it compiles.");
        RequireSimple(test);
        OldTestAnswer answer = OldTestProcess.Run(test, reason);

        Assembly tests = test.Method.Module.Assembly;
        AssemblyLoadContext context = AssemblyLoadContext.GetLoadContext(tests) ?? AssemblyLoadContext.Default;
        string dotnet = RuntimeEnvironment.GetRuntimeDirectory();
        var uses = new List<CodeUse>();
        HashSet<(string, int)> all = [.. answer.Ran.Select(m => (answer.Modules[m.Module].Path, m.Token))];
        var around = new AroundATest(test, m => all.Contains((m.Module.FullyQualifiedName, m.MetadataToken)), code);
        // Only to look at what ran. It brings nothing in by name.
        using var library = new CodeLibrary(static _ => null);
        var found = new FoundByName();
        foreach (IGrouping<int, OldTestMethod> part in answer.Ran.GroupBy(static m => m.Module))
        {
            OldTestModule module = answer.Modules[part.Key];
            bool isOfDotnet = module.Path.StartsWith(dotnet, StringComparison.Ordinal);
            RequireNone(part.Where(m => isOfDotnet ? m.Name != AsksForLibrary && s_native.Any(n => m.Name.StartsWith(n, StringComparison.Ordinal)) : m.IsNative).Select(static m => m.Name), "calls something that is not .NET");
            if (isOfDotnet) RequireNone(part.Select(static m => m.Name).Where(static m => s_later.Any(l => m.StartsWith(l, StringComparison.Ordinal))), Later);
            if (module.IsDynamic) continue;
            RequireFile(module.Path, $"runs {part.First().Name}");
            CodeAssembly read = OpenOnce(module.Path);
            MethodDefinitionHandle[] compiled = [.. part.Where(static m => !m.IsNative).Select(static m => (MethodDefinitionHandle)MetadataTokens.EntityHandle(m.Token))];
            CilMethod[] ran = isOfDotnet && !WaysOut.Contains(read.Name) ? [] : [.. compiled.Select(m => new CilMethod(read, m))];
            bool isOfTests = read.ModuleId == tests.ManifestModule.ModuleVersionId, isOfProject = project.Contains(read.Name);
            RequireNone(ran.SelectMany(m => WaysOutOf(m, isOfDotnet)), isOfDotnet ? "starts another program, or talks to one" : "calls something that is not .NET");
            if (isOfDotnet) RequireNone(compiled.SelectMany(m => CalledLater(read, m)), Later);
            if ((isOfTests || isOfProject) && ran.Select(AskedFor).FirstOrDefault(static a => a is not null) is { } asked)
                throw new CodeNotReadException($"The old test {asked}. That can be something else when it runs with other tests, and then the test can run something else.");
            // The core library itself reads the fields of others only to compare two objects, to fill an attribute, and here.
            if (read.Name != "System.Private.CoreLib") foreach (MethodDefinitionHandle method in compiled) found.LookForReader(read, method);
            else if (part.Any(static m => m.Name == "System.RuntimeType.InvokeMember")) found.Reader = "System.Type.InvokeMember";
            if (isOfTests || isOfProject) foreach (MethodDefinitionHandle method in compiled) found.Note(read, method);
            // One that the test has found by its name has not been read yet.
            if (isOfTests) uses.AddRange(ReplacedTest.ReadRan(code.Read(tests), compiled, project.Contains));
            if (isOfProject) uses.AddRange(ran.Where(m => !around.OnlyMakesTheObject(m)).Select(m => code.UseOf(m, context)).OfType<CodeUse>());
        }
        // Everything above is about what ran. This is about what did not.
        around.RequireNothing();
        foreach (OldTestType type in answer.Types) RequireFile(type.Path, $"loads {type.Name}");
        OldTestType[] types = [.. answer.Types.Where(t => t.Path == tests.Location || project.Contains(Path.GetFileNameWithoutExtension(t.Path)))];
        foreach (IGrouping<string, string> copies in types.Select(static t => t.Path).Distinct().GroupBy(static p => Path.GetFileName(p)))
            if (copies.Count() > 1) throw new CodeNotReadException($"The old test loads two files of one library: {string.Join(" and ", copies)}. A claim can be about one of them only.");
        uses.AddRange(found.Among([.. types.Select(t => (OpenOnce(t.Path), (TypeDefinitionHandle)MetadataTokens.EntityHandle(t.Token)))], project.Contains));
        return uses;

        CodeAssembly OpenOnce(string path) => library.All.FirstOrDefault(a => a.Path == path) ?? library.Open(path);
    }

    private static void RequireFile(string path, string does)
    {
        if (!File.Exists(path)) throw new CodeNotReadException($"The old test {does}, which does not come from a file that is there{(path.Length == 0 ? "" : ": " + path)}. {Nobody}");
    }

    private static void RequireNone(IEnumerable<string> ways, string does)
    {
        string all = string.Join(", ", ways.Distinct());
        if (all.Length > 0) throw new CodeNotReadException($"The old test {does}: {all}. {Nobody}");
    }

    /// <summary>One method that another process can find and call, and for an object one that it can make.</summary>
    [RequiresUnreferencedCode("It looks for a constructor.")]
    private static void RequireSimple(Action<string> test)
    {
        if (!test.HasSingleTarget) throw new CodeNotReadException("Otherwise has more than one old test. Give it one lambda that calls them all.");
        if (test.Method is { IsGenericMethod: true } || test.Method.DeclaringType is null || test.Method.IsStatic != test.Target is null)
            throw new CodeNotReadException("Otherwise has a method that only this program can call. Give it a lambda, such as static _ => OldTest().");
        if (test.Target?.GetType() is not { } type) return;
        if (type.Name.Contains("DisplayClass", StringComparison.Ordinal))
            throw new CodeNotReadException("The old test runs in a process of its own, and what its lambda has taken from this one is not there. Give Otherwise a lambda that uses no variables and nothing of the test class.");
        if (type.GetConstructor(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic, []) is null)
            throw new CodeNotReadException($"The old test runs in a process of its own, and that needs an object of {type.Name}. Only the test itself can make one, since its constructor asks for something. {OldTestObject.Advice(type, "...")}");
    }

    internal static bool OnlyLooks(string function) => s_onlyLook.Any(l => function.Replace("SystemNative_", "", StringComparison.Ordinal).StartsWith(l, StringComparison.Ordinal));

    /// <summary>The functions outside of .NET that a method calls. Of .NET's own only those count that do more than look.</summary>
    private static IEnumerable<string> WaysOutOf(CilMethod method, bool isOfDotnet)
    {
        if (method.Address == 0) yield break;
        MetadataReader metadata = method.Assembly.Metadata;
        foreach (CilInstruction instruction in CodeOf(method))
        {
            // On most systems a function of somebody else can be called like one of .NET.
            if (instruction.Operation == ILOpCode.Calli && !isOfDotnet) yield return $"a function by its address in {method.Display}";
            if (instruction.Operation is not (ILOpCode.Call or ILOpCode.Ldftn) || CilStack.TokenOf(instruction) is not { Kind: HandleKind.MethodDefinition } called) continue;
            MethodDefinition named = metadata.GetMethodDefinition((MethodDefinitionHandle)called);
            if ((named.Attributes & MethodAttributes.PinvokeImpl) == 0) continue;
            string function = metadata.GetString(named.GetImport().Name);
            if (!isOfDotnet || method.Assembly.Name != WaysOut[0] || !OnlyLooks(function))
                yield return $"{function} in {method.Display}";
        }
    }

    /// <summary>The functions of .NET that a method of it gives to the operating system.</summary>
    private static IEnumerable<string> CalledLater(CodeAssembly dotnet, MethodDefinitionHandle method)
    {
        MethodDefinition definition = dotnet.Metadata.GetMethodDefinition(method);
        if (definition.RelativeVirtualAddress == 0) return [];
        return CilCode.Read(dotnet.BodyAt(definition.RelativeVirtualAddress).GetILReader(), dotnet.Name).Where(static i => i.Operation == ILOpCode.Ldftn).Select(CilStack.TokenOf).Where(static t => t.Kind == HandleKind.MethodDefinition)
            .Select(t => dotnet.Metadata.GetMethodDefinition((MethodDefinitionHandle)t)).Where(d => dotnet.HasAttribute(d.GetCustomAttributes(), "System.Runtime.InteropServices.UnmanagedCallersOnlyAttribute"))
            .Select(d => $"{dotnet.NameOf(d.GetDeclaringType())}.{dotnet.Metadata.GetString(d.Name)}").Where(static n => !s_atOnce.Any(a => n.StartsWith(a, StringComparison.Ordinal)));
    }

    /// <summary>Whether a question to the framework has another answer when the test runs alone. A framework can have several such types, and all have that name.</summary>
    internal static bool IsAboutTheRun(string type, string name) => type.Contains("TestContext", StringComparison.Ordinal) && !s_sameEverywhere.Contains(name);

    /// <summary>What a method asks for that other tests, or the runner of the tests, can have put there. Or null.</summary>
    private static string? AskedFor(CilMethod method)
    {
        if (method.Address == 0) return null;
        MetadataReader metadata = method.Assembly.Metadata;
        foreach (CilInstruction instruction in CodeOf(method))
        {
            if (instruction.Operation is not (ILOpCode.Call or ILOpCode.Callvirt) || CilStack.TokenOf(instruction) is not { Kind: HandleKind.MemberReference } called) continue;
            MemberReference member = metadata.GetMemberReference((MemberReferenceHandle)called);
            string type = method.Assembly.NameOf(member.Parent), name = metadata.GetString(member.Name);
            if (name == "GetData" && type is "System.AppContext" or "System.AppDomain") return $"calls {type}.{name} in {method.Display}";
            if (IsAboutTheRun(type, name)) return $"asks {type} for {name} in {method.Display}";
        }
        return null;
    }

    private static List<CilInstruction> CodeOf(CilMethod method) => CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display);
}
