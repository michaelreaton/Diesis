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
using System.Runtime.Loader;

namespace Diesis.Proving;

/// <summary>The code of a loaded assembly could not be read from its file.</summary>
internal sealed class CodeNotReadException : Exception
{
    public CodeNotReadException()
    {
    }

    public CodeNotReadException(string message) : base(message)
    {
    }

    public CodeNotReadException(string message, Exception innerException) : base(message, innerException)
    {
    }
}

/// <summary>
/// Reads the code of assemblies that are loaded in this process, each from its file. The file has to be the one that was loaded: the
/// number that the compiler gives each build is compared.
/// </summary>
internal sealed class LoadedCode : IDisposable
{
    private readonly CodeLibrary _library;
    private AssemblyLoadContext? _context;

    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    public LoadedCode() => _library = new CodeLibrary(name =>
    {
        try
        {
            Assembly found = (_context ?? AssemblyLoadContext.Default).LoadFromAssemblyName(new AssemblyName(name));
            return found.Location.Length == 0 ? null : found.Location;
        }
        catch (Exception missing) when (missing is FileNotFoundException or FileLoadException or BadImageFormatException)
        {
            // A program can run without a part that nothing needs.
            return null;
        }
    }, Compare);

    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    public CilMethod MethodOf(MethodBase method)
    {
        if (method.DeclaringType is not { } type) throw new NotModeledException("a method without a type", method.Name);
        CodeAssembly assembly = Read(type.Assembly);
        return new CilMethod(assembly, (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken), new CilContext(TypesOf(type.GetGenericArguments()), method.IsConstructor ? [] : TypesOf(method.GetGenericArguments())));
    }

    /// <summary>The method that a text names, as in <c>Shop.Pricing.Clamp</c>, <c>Shop.Pricing.Clamp(int, int)</c> or <c>Shop.Pricing.Clamp, Shop</c>.</summary>
    /// <param name="text">The name with its namespace and class. <c>new</c> is a constructor.</param>
    /// <param name="claimed">Assemblies to look into before all others that the program can load.</param>
    /// <param name="problem">Why there is not exactly one, or empty.</param>
    /// <exception cref="IOException">An assembly of the program could not be read.</exception>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    public CilMethod? Named(string text, IReadOnlyCollection<Assembly> claimed, out string problem)
    {
        int comma = text.IndexOf(',', text.LastIndexOf(')') + 1);
        string wanted = Plain(comma < 0 ? text : text[..comma]), path = wanted.Split('(')[0];
        string? only = comma < 0 ? null : text[(comma + 1)..].Trim();
        int dot = path.LastIndexOf('.');
        CilMethod[] found = [];
        if (dot > 0 && dot < path.Length - 1 && only != "")
        {
            string type = path[..dot], method = path[(dot + 1)..] is "new" ? ".ctor" : path[(dot + 1)..];
            IEnumerable<Assembly> where = only is null ? claimed.Concat(AssemblyNames.With(type, method).Select(Load))
                : claimed.FirstOrDefault(a => a.GetName().Name == only) is { } known ? [known]
                : TryLoad(only) is { } loaded ? [loaded] : [];
            found = [.. where.DistinctBy(static a => a.ManifestModule.ModuleVersionId).Select(Read).SelectMany(a => a.Metadata.TypeDefinitions
                .Where(t => AssemblyNames.IsNamed(a.Metadata, t, type)).SelectMany(t => CilMethod.OfType(a, t)))
                .Where(m => m.Name == method && (wanted.Length == path.Length || Plain(m.Display) == wanted))];
        }
        problem = found switch
        {
            [] => $"There is no method {text}{(only is null ? " in the assemblies that this program can load" : "")}. The text has to have the namespace, the class and the method. "
                + "After it can come the types of the parameters as in C#, and the assembly behind a comma.",
            [{ IsOpen: true }] => $"{text} has type parameters. Name it in About or AboutTypes, with the types that stand for them.",
            [_] => "",
            _ => $"{text} can be any of these. The test has to say which one:\n  " + string.Join("\n  ", found.Select(static m => $"\"{m.Display}, {m.Assembly.Name}\"")),
        };
        return problem.Length == 0 ? found[0] : null;

        static string Plain(string name) => string.Concat(name.Where(static c => !char.IsWhiteSpace(c))).Replace('+', '.');
        static Assembly Load(string name) => AssemblyLoadContext.Default.LoadFromAssemblyName(new AssemblyName(name));
        static Assembly? TryLoad(string name)
        {
            try
            {
                return Load(name);
            }
            catch (Exception missing) when (missing is FileNotFoundException or FileLoadException)
            {
                return null;
            }
        }
    }

    /// <summary>The name of the structure for a type.</summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    public string NameOf(Type type) => LeanNames.OfType(NameInCode(type), TypesOf(type.GetGenericArguments()));

    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    private CilType[] TypesOf(Type[] types) => [.. types.Select(TypeOf)];

    /// <summary>The name of a type as an assembly has it. For a generic type it is that of the declaration.</summary>
    public static string NameInCode(Type type) => ((type.IsGenericType ? type.GetGenericTypeDefinition() : type).FullName ?? type.Name).Replace('+', '.');

    /// <summary>A type of this process as a signature names it.</summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    private CilType TypeOf(Type type)
    {
        if (type.IsGenericParameter || type.IsPointer || type.IsByRef || type.IsFunctionPointer || type.IsVariableBoundArray) throw new NotModeledException("a generic method or type without its type arguments", type.Name);
        CodeAssembly assembly = Read(type.Assembly);
        if (type.IsSZArray) return assembly.Types.GetSZArrayType(TypeOf(type.GetElementType()!));
        if (type.IsPrimitive || type == typeof(string) || type == typeof(object))
            return assembly.Types.GetPrimitiveType(type == typeof(nint) ? PrimitiveTypeCode.IntPtr : type == typeof(nuint) ? PrimitiveTypeCode.UIntPtr : type == typeof(object) ? PrimitiveTypeCode.Object : Enum.Parse<PrimitiveTypeCode>(type.Name));
        CilType named = assembly.Types.GetTypeFromDefinition(assembly.Metadata, (TypeDefinitionHandle)MetadataTokens.EntityHandle(type.MetadataToken), (byte)(type.IsValueType ? SignatureTypeKind.ValueType : SignatureTypeKind.Class));
        return type.IsGenericType ? assembly.Types.GetGenericInstantiation(named, [.. TypesOf(type.GetGenericArguments())]) : named;
    }

    /// <summary>Of methods and classes of tests: whether a framework calls something of them for all tests, see <see cref="AroundATest"/>.</summary>
    public Dictionary<MemberInfo, bool> CalledForAll { get; } = [];

    /// <summary>What an old test uses of the project it belongs to.</summary>
    /// <param name="test">The test, or what calls it.</param>
    /// <param name="project">Which assemblies belong to the project.</param>
    /// <param name="claimed">The methods the claim is about.</param>
    /// <param name="runsAlone">Whether the test also runs, without the others. Then the answer also has what these can leave behind for it.</param>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks at the classes of the tests.")]
    public IReadOnlyCollection<CodeUse> UsedBy(Delegate test, ProjectAssemblies project, IReadOnlyCollection<CilMethod> claimed, bool runsAlone = false)
    {
        var uses = new List<CodeUse>();
        Delegate[] tests = test.GetInvocationList();
        MethodInfo[] methods = [.. tests.Select(static t => t.Method)];
        if (Array.Exists(methods, static m => m.DeclaringType is null)) throw new CodeNotReadException("Its code is in no file, since it was written at run time.");
        // The class of the object may inherit the method, also from another assembly.
        Type[] objects = [.. tests.Where(static t => !t.Method.IsStatic).Select(static t => t.Target?.GetType()).OfType<Type>()];
        var followed = new HashSet<(Guid, int)>();
        foreach (Assembly part in methods.Select(static m => m.Module.Assembly).Concat(objects.Select(static o => o.Assembly)).Distinct())
        {
            MethodInfo[] here = [.. methods.Where(m => m.Module.Assembly == part)];
            // The method can also be one of the project itself.
            if (project.Contains(part)) uses.AddRange(here.Select(m => ReplacedTest.UseOf(MethodOf(m))));
            else
            {
                var own = new List<MethodDefinitionHandle>();
                uses.AddRange(ReplacedTest.Read(Read(part), here.Select(static m => (MethodDefinitionHandle)MetadataTokens.EntityHandle(m.MetadataToken)),
                    objects.Where(o => o.Assembly == part).Select(static o => (TypeDefinitionHandle)MetadataTokens.EntityHandle(o.MetadataToken)), project.Contains, claimed, own, runsAlone));
                followed.UnionWith(own.Select(m => (part.ManifestModule.ModuleVersionId, MetadataTokens.GetToken(m))));
            }
        }
        followed.UnionWith(uses.Select(static u => u.Method).OfType<CilMethod>().Select(static m => (m.Assembly.ModuleId, MetadataTokens.GetToken(m.Handle))));
        foreach (Delegate one in tests.Where(t => !project.Contains(t.Method.Module.Assembly)))
            uses.AddRange(new AroundATest(one.Method, one.Target?.GetType(), m => followed.Contains((m.Module.ModuleVersionId, m.MetadataToken)), this, project.Contains).Missing()
                .Select(static m => new CodeUse(m + AroundATest.Around, null, "") { IsUnread = true }));
        // Where the code says everything, it says what runs for each object that can be in such a field. The run has to tell nothing.
        if (!uses.Exists(static u => u.IsUnread || u.IsPerhaps)) uses.RemoveAll(static u => u.IsLeft);
        return uses;
    }

    /// <summary>The same for a method that ran in the process of an old test, from the file that it had loaded. Null when it follows from other code, and that is all.</summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    [RequiresUnreferencedCode("It looks for a method by its number.")]
    public CodeUse? UseOf(CilMethod ran, AssemblyLoadContext context)
    {
        Assembly here;
        try
        {
            here = context.LoadFromAssemblyName(new AssemblyName(ran.Assembly.Name));
        }
        catch (Exception missing) when (missing is FileNotFoundException or FileLoadException)
        {
            throw new CodeNotReadException($"The old test runs {ran.Display} of {ran.Assembly.Path}, and this program cannot load that: {missing.Message}", missing);
        }
        if (here.ManifestModule.ModuleVersionId != ran.Assembly.ModuleId) throw new CodeNotReadException($"The old test runs {ran.Display} of {ran.Assembly.Path}, and that is another build of {ran.Assembly.Name} than the one that is loaded.");
        return UseOf(here.ManifestModule.ResolveMethod(MetadataTokens.GetToken(ran.Handle))!);
    }

    /// <summary>The same for a method that ran.</summary>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    public CodeUse? UseOf(MethodBase method)
    {
        var read = new CilMethod(Read(method.Module.Assembly), (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken));
        // A lambda is a part of the method around it, and that ran, too.
        CodeUse? use = !read.FollowsFromOtherCode ? ReplacedTest.UseOf(read) : read.StandsInAnother ? null : ReplacedTest.UseOfFields(read);
        return use is null ? null : use with { IsOpen = read.IsOpen };
    }

    /// <summary>The method that a model is named after, in one of some assemblies or in one that they refer to.</summary>
    public CilMethod? Find(string model, IEnumerable<CodeAssembly> assemblies)
        => OneIn(assemblies, a => LeanNames.MethodsOf(a, model), model, "two methods with one name in Lean");

    /// <summary>
    /// What some assemblies have of a name, or else those that they refer to, and so on. It does not matter which ones were read before: those are there for other claims, and can have the same name for something else.
    /// </summary>
    private T? OneIn<T>(IEnumerable<CodeAssembly> assemblies, Func<CodeAssembly, IEnumerable<T>> find, string name, string problem) where T : class
    {
        var seen = new HashSet<CodeAssembly>();
        for (CodeAssembly[] level = [.. assemblies.Where(seen.Add)]; level.Length > 0; level = [.. level.SelectMany(static a => a.References).Select(LoadIfThere).OfType<CodeAssembly>().Where(seen.Add)])
        {
            T[] found = [.. level.SelectMany(find)];
            if (found.Length > 1) throw new NotModeledException(problem, name);
            if (found.Length == 1) return found[0];
        }
        return null;
    }

    /// <summary>A program can run without a library that it refers to.</summary>
    private CodeAssembly? LoadIfThere(string name)
    {
        try
        {
            return _library.Load(name);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>The fields that a structure is named after, or null when there is no such type.</summary>
    public ModelRecord? FindRecord(string structure, IEnumerable<CodeAssembly> assemblies)
        => OneIn(assemblies, a => LeanNames.RecordOf(a, structure) is { } record ? [record] : Array.Empty<ModelRecord>(), structure, "two types with one name in Lean");

    /// <summary>The code of an assembly that is loaded.</summary>
    /// <exception cref="CodeNotReadException">Its file is not there, or is another one now.</exception>
    [RequiresAssemblyFiles("The code of a method is read from the file of its assembly.")]
    public CodeAssembly Read(Assembly assembly)
    {
        string name = assembly.GetName().Name ?? "";
        _context = AssemblyLoadContext.GetLoadContext(assembly);
        if (_library.All.FirstOrDefault(a => a.Name == name) is { } known)
        {
            return known.ModuleId == assembly.ManifestModule.ModuleVersionId ? known
                : throw new CodeNotReadException($"Two builds of {name} are loaded. A claim can be about one of them only.");
        }
        if (assembly.Location.Length == 0) throw new CodeNotReadException($"{name} was not loaded from a file, so its code cannot be read.");
        try
        {
            return _library.Open(assembly.Location);
        }
        catch (Exception problem) when (problem is IOException or UnauthorizedAccessException or BadImageFormatException)
        {
            throw new CodeNotReadException($"The code of {name} could not be read: {problem.Message}", problem);
        }
    }

    private void Compare(CodeAssembly read)
    {
        Assembly loaded = (_context ?? AssemblyLoadContext.Default).LoadFromAssemblyName(new AssemblyName(read.Name));
        if (loaded.ManifestModule.ModuleVersionId != read.ModuleId)
            throw new CodeNotReadException($"The file {read.Path} is not the build of {read.Name} that is loaded.");
    }

    public void Dispose() => _library.Dispose();
}
