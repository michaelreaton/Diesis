// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.ExceptionServices;
using System.Runtime.InteropServices;
using System.Runtime.Loader;
using System.Threading;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>What the tests of compiled code share: the two builds of the samples and the Lean library for models.</summary>
internal static class CompiledCodeSupport
{
    /// <summary>The tests about the samples, which stand beside them.</summary>
    public static string OldTests(bool optimized) => Path.ChangeExtension(Samples(optimized), ".OldTests.dll");

    /// <summary>The samples as the compiler writes them with optimization, and without.</summary>
    public static string Samples(bool optimized) => Path.Combine(AppContext.BaseDirectory, "samples", optimized ? "optimized" : "plain", "Diesis.Samples.dll");

    public static string Fixture(string name) => Path.Combine(AppContext.BaseDirectory, "fixtures", name);

    /// <summary>The definitions that models are written with, exported by the version of Lean that this build is for.</summary>
    public static string LibraryExport => Fixture($"library-{LeanProfile.Version}.ndjson.gz");

    /// <summary>Loads a library from memory. Windows does not delete a file from which something is loaded, and a test deletes what it has written.</summary>
    public static Assembly LoadCopy(AssemblyLoadContext context, string path)
    {
        using var file = new MemoryStream(File.ReadAllBytes(path));
        return context.LoadFromStream(file);
    }

    /// <summary>Checks an export and hands it over with the checker that holds its declarations.</summary>
    public static void WithExport(string path, Action<AcceptedExport> then)
    {
        AcceptedExport? export = AcceptedExport.Check(path, () => new GZipStream(File.OpenRead(path), CompressionMode.Decompress), out string reason);
        Assert.True(export is not null, $"{path}: {reason}");
        Exception? failure = null;
        // The kernel goes down into terms on the stack, and that of a test is small.
        var thread = new Thread(() =>
        {
            try
            {
                then(export);
            }
            catch (Exception problem)
            {
                failure = problem;
            }
        }, maxStackSize: 256 << 20);
        thread.Start();
        thread.Join();
        if (failure is not null) ExceptionDispatchInfo.Throw(failure);
    }

    /// <summary>
    /// The terms of a file in which a loop can be evaluated: at most so many rounds of it. The library proves that this is the loop itself whenever the
    /// loop ends within them (<c>Dotnet.loop_of_rounds</c>). A loop that needs more ends as <c>unfinished</c>, which no compiled method gives.
    /// </summary>
    public static KernelTerms WithLoopsOfAtMost(int rounds, ExportFile file, TypeChecker checker)
    {
        var plain = new KernelTerms(file.Exprs, file.Names);
        ExprArena e = file.Exprs;
        ExprId type = e.Sort(e.Levels.Literal(1));
        ExprId loop = file.Declarations.OfType<ExportedDefinition>().First(d => d.Name == plain.Name("Dotnet.loop")).Type;
        ExprId limited = e.App(e.App(e.App(plain.Of(LeanTerm.Const("Dotnet.rounds")), e.BVar(1)), e.BVar(0)), plain.Of(LeanSyntax.Nat(rounds)));
        checker.AddDeclaration(ConstantKind.Definition, plain.Name("Dotnet.loop.evaluated"), [], loop, e.Lam(plain.Name("state"), type, e.Lam(plain.Name("result"), type, limited)));
        // A method that calls itself has the calls inside each other in place of the rounds (Dotnet.recursion_of_calls).
        ExprId recursion = file.Declarations.OfType<ExportedDefinition>().First(d => d.Name == plain.Name("Dotnet.recursion")).Type;
        ExprId calls = e.App(e.App(e.App(plain.Of(LeanTerm.Const("Dotnet.calls")), e.BVar(1)), e.BVar(0)), plain.Of(LeanSyntax.Nat(rounds)));
        checker.AddDeclaration(ConstantKind.Definition, plain.Name("Dotnet.recursion.evaluated"), [], recursion, e.Lam(plain.Name("given"), type, e.Lam(plain.Name("result"), type, calls)));
        return new KernelTerms(file.Exprs, file.Names, new Dictionary<string, string> { ["Dotnet.loop"] = "Dotnet.loop.evaluated", ["Dotnet.recursion"] = "Dotnet.recursion.evaluated" });
    }

    /// <summary>Gives the structures of models to the checker, as Lean does: the type, and a function for each field.</summary>
    public static void Declare(IEnumerable<LeanStructure> structures, KernelTerms terms, ExportFile file, TypeChecker checker)
    {
        foreach (LeanStructure structure in structures)
        {
            NameId name = terms.Name(structure.Name);
            LeanTerm self = LeanTerm.Const(structure.Name);
            LeanTerm constructor = LeanTerm.Arrow([.. structure.Fields.Select(static f => new LeanBinder(f.Name, f.Type))], self);
            checker.AddInductive(
                new InductiveDecl(name, [], file.Exprs.Sort(file.Exprs.Levels.Literal(1)), 0, 0, [new ConstructorDecl(terms.Name(structure.Name + ".mk"), terms.Of(constructor))]),
                terms.Name(structure.Name + ".rec"));
            for (int i = 0; i < structure.Fields.Count; i++)
            {
                ExprId type = terms.Of(LeanTerm.Arrow([new LeanBinder("self", self)], structure.Fields[i].Type));
                ExprId reads = file.Exprs.Lam(terms.Name("self"), terms.Of(self), file.Exprs.Proj(name, (uint)i, file.Exprs.BVar(0)));
                checker.AddDeclaration(ConstantKind.Definition, terms.Name($"{structure.Name}.{structure.Fields[i].Name}"), [], type, reads);
            }
        }
    }

    // ---- running a method and its model ------------------------------------------------------

    /// <summary>
    /// Runs a compiled method on values for the leaves of its parameters, and gives the call of its model and the way in which the compiled method ends, both as terms.
    /// </summary>
    /// <param name="changed">Is told of each place that the method has changed and the model says it does not.</param>
    public static (LeanTerm Model, LeanTerm Compiled) Run(MethodModel model, string name, MethodBase compiled, IReadOnlyList<object?> leaves, Action<string> changed)
    {
        (ModelValue[] given, ModelValue? result, string? exception) = RunCompiled(model, compiled, leaves, changed);
        return (LeanTerm.Apply(LeanTerm.Const(name), [.. given.Select(Term)]),
            exception is not null ? LeanSyntax.Throws(model.Result, exception) : LeanSyntax.Value(model.Result, result is null ? null : Term(result)));
    }

    /// <summary>
    /// Runs a compiled method on values for the leaves of its parameters: what its model is given for them, and the result or the name of the exception.
    /// </summary>
    /// <param name="changed">Is told of each place that the method has changed and the model says it does not.</param>
    /// <param name="sharing">Puts one object into two places before the call. Where it finds none, nothing runs.</param>
    /// <param name="instead">Gives another object in place of one of those that the method is given.</param>
    /// <param name="mayRun">Is told what the method is about to be given, and what the model is given for it. The method runs only when it says so.</param>
    public static (ModelValue[] Given, ModelValue? Result, string? Exception) RunCompiled(MethodModel model, MethodBase compiled, IReadOnlyList<object?> leaves, Action<string> changed, SameObjects? sharing = null, Func<object?, object?>? instead = null, Func<object?[], ModelValue[], bool>? mayRun = null)
    {
        IReadOnlyList<CodeParameter> parameters = model.Method.Parameters;
        var given = new object?[parameters.Count];
        var before = new ModelValue?[parameters.Count];
        var values = new ModelValues();
        int next = 0;
        // What a method that is given a delegate changes is in the object of it.
        var delegates = new Dictionary<int, object>();
        for (int i = 0; i < given.Length; i++)
        {
            Type type = TypeOfPlace(model, compiled, i);
            if (HasNothing(parameters[i], model.Inputs[i])) given[i] = type == typeof(object) ? null : Empty(type);
            else if (parameters[i] is { IsThis: true, IsOnlyWritten: true }) given[i] = Empty(type);
            // The place for an out parameter is there before the call, and the method may not read it.
            else if (model.Inputs[i] is not { } input) given[i] = parameters[i].IsPlace ? SameObjects.Before(type) : leaves[next++];
            else given[i] = parameters[i].IsTested ? MakeTested(input.Type, type, leaves, ref next) : Make(input.Type, type, leaves, ref next);
        }
        if (instead is not null) given = [.. given.Select(instead)];
        Type[] declared = [.. (compiled.IsStatic ? [] : (Type[])[compiled.DeclaringType!.IsValueType ? compiled.DeclaringType.MakeByRefType() : compiled.DeclaringType]), .. compiled.GetParameters().Select(static p => p.ParameterType)];
        if (sharing is not null)
        {
            // Nobody can put something into an object before its constructor runs.
            object? made = parameters is [{ IsThis: true, IsOnlyWritten: true }, ..] && !declared[0].IsByRef ? given[0] : null;
            if (made is not null) given[0] = null;
            sharing.Share(given, declared);
            if (made is not null) given[0] = made;
            if (!sharing.HasShared && !sharing.RunsAnyway) return ([], null, null);
        }
        try
        {
            for (int i = 0; i < given.Length; i++)
                if (model.Inputs[i] is { } input && !HasNothing(parameters[i], input)) before[i] = ValueOf(values, input.Type, given[i], parameters[i].IsTested ? TypeOfPlace(model, compiled, i) : null);
        }
        catch (ArgumentNullException) when (mayRun is not null)
        {
            // An object without its constructor has null in some place, where the model has no null. This is no call that it speaks about.
            return ([], null, null);
        }
        ModelValue[] inputs = [.. before.OfType<ModelValue>()];
        // A model of a method of string can be asked about a text that is null. Without an object no method is called.
        if (mayRun is not null && ((!compiled.IsStatic && given[0] is null) || !mayRun(given, inputs))) return (inputs, null, null);
        for (int i = 0; i < given.Length; i++)
        {
            if (parameters[i].Function is not { } function) continue;
            Type wanted = compiled.GetParameters()[i - (compiled.IsStatic ? 0 : 1)].ParameterType;
            delegates.Add(i, Delegate.CreateDelegate(wanted, function.Same is { } same ? given[same] : given[i], (MethodInfo)Loaded(HomeOf(function.Method, compiled), function.Method)));
        }

        bool hasThis = !compiled.IsStatic;
        object?[] arguments = [.. given.Select((g, i) => delegates.GetValueOrDefault(i) ?? g).Skip(hasThis ? 1 : 0)];
        List<ModelValue> results = [];
        ModelType[] parts = model.Result.Kind == ModelTypeKind.Tuple ? [.. model.Result.Parts.Select(static p => p.Type)] : [model.Result];
        object? result;
        try
        {
            if (sharing is null)
            {
                result = compiled.Invoke(hasThis ? given[0] : null, arguments);
            }
            else
            {
                object?[] all = [.. hasThis ? (object?[])[given[0]] : [], .. arguments];
                result = sharing.Invoke(compiled, all, declared);
                if (hasThis) given[0] = all[0];
                all[(hasThis ? 1 : 0)..].CopyTo(arguments, 0);
            }
        }
        catch (TargetInvocationException thrown)
        {
            return (inputs, null, thrown.InnerException!.GetType().FullName!);
        }
        if (compiled is MethodInfo method && method.ReturnType != typeof(void)) results.Add(Left(parts[0], result, null, "its result"));
        // What a call leaves in a place given by reference is in the array of the arguments.
        for (int i = 0; i < arguments.Length; i++)
            if (!delegates.ContainsKey(i + (hasThis ? 1 : 0))) given[i + (hasThis ? 1 : 0)] = arguments[i];
        sharing?.ReadBack(given);
        for (int i = 0; i < given.Length; i++)
        {
            Type? tested = parameters[i].IsTested ? TypeOfPlace(model, compiled, i) : null;
            if (model.Written.Contains(i)) results.Add(Left(parts[results.Count], given[i], tested, parameters[i].Name!));
            else if (before[i] is { } was && Left(was.Type, given[i], tested, parameters[i].Name!) != was) changed(parameters[i].Name!);
        }
        return (inputs, values.Tuple(results), null);

        ModelValue Left(ModelType type, object? value, Type? tested, string where)
        {
            try
            {
                return ValueOf(values, type, value, tested);
            }
            catch (ArgumentNullException)
            {
                throw new NullLeft(where);
            }
        }
    }

    /// <summary>A method has left null where its model has a value that is never null.</summary>
    public sealed class NullLeft(string where) : Exception($"there is null in {where}, and the model has an object there");

    public static MethodBase Loaded(Assembly assembly, CilMethod method)
    {
        MethodBase found = assembly.ManifestModule.ResolveMethod(MetadataTokens.GetToken(method.Handle))!;
        if (method.Context.OfType.Count > 0)
            found = MethodBase.GetMethodFromHandle(found.MethodHandle, found.DeclaringType!.MakeGenericType([.. method.Context.OfType.Select(t => TypeOf(assembly, t))]).TypeHandle)!;
        return method.TypeArguments.Count > 0 ? ((MethodInfo)found).MakeGenericMethod([.. method.TypeArguments.Select(t => TypeOf(assembly, t))]) : found;
    }

    /// <summary>
    /// Whether a method can change a field with a reference while it also has the object. A <c>readonly</c> field changes like that only in calls that a constructor makes.
    /// </summary>
    /// <remarks>
    /// For a <c>readonly</c> field the translator itself is asked, since no other call than these can do it. So the comparison with .NET finds a wrong model of such a call, and not a field that the translator
    /// takes for one that stays. For that there are the tests of <see cref="ReadOnlyFieldsTests"/>, which run the constructors.
    /// </remarks>
    internal static bool MayBeWrittenByReference(CodeAssembly assembly, FieldDefinitionHandle field)
        => CodeTypes.MayBeReferredTo(assembly, field)
            && ((assembly.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.InitOnly) == 0 || assembly.Library.StaticFields.MayBeWritten(assembly, field));

    /// <summary>A type that a method is used for, or for which it tests a parameter.</summary>
    internal static Type TypeOf(Assembly assembly, CilType type) => type.Kind switch
    {
        CilTypeKind.Generic => TypeOf(assembly, type.Element!).MakeGenericType([.. type.Arguments.Select(t => TypeOf(assembly, t))]),
        CilTypeKind.Primitive => Type.GetType("System." + type.Primitive, throwOnError: true)!,
        CilTypeKind.Array => TypeOf(assembly, type.Element!).MakeArrayType(),
        _ => assembly.GetTypes().FirstOrDefault(t => t.FullName?.Replace('+', '.') == type.Text) ?? (type.Text == "System.Numerics.BigInteger" ? typeof(BigInteger) : Type.GetType(type.Text, throwOnError: true)!),
    };

    private static Type TypeOfPlace(MethodModel model, MethodBase compiled, int parameter)
    {
        CodeParameter asked = model.Method.Parameters[parameter];
        if (asked.IsThis && model.Method.On is { } below) return compiled.Module.ResolveType(MetadataTokens.GetToken(below.Handle));
        if (asked.IsThis || (parameter == 0 && !compiled.IsStatic)) return compiled.DeclaringType!;
        if (asked.Function is { } function) return function.Method.IsStatic || function.Same is not null ? typeof(object) : Loaded(HomeOf(function.Method, compiled), function.Method).DeclaringType!;
        if (asked.IsTested) return TypeOf(compiled.Module.Assembly, asked.Type);
        Type type = compiled.GetParameters()[parameter - (compiled.IsStatic ? 0 : 1)].ParameterType;
        return type.IsByRef ? type.GetElementType()! : SameObjects.IsSpan(type) ? type.GetGenericArguments()[0].MakeArrayType() : type;
    }

    /// <summary>Whether a parameter is a delegate without an object of its own, or the object of a lambda that has no fields.</summary>
    private static bool HasNothing(CodeParameter parameter, ModelValue? input) => input is null && (parameter.Function is not null || (parameter.Name == "self" && !parameter.IsThis && !parameter.IsPlace));

    private static Assembly HomeOf(CilMethod method, MethodBase caller) => method.Assembly.Name == caller.Module.Assembly.GetName().Name ? caller.Module.Assembly : Assembly.Load(method.Assembly.Name);

    private static FieldInfo Field(Type type, ModelField field)
        // A field of a base class in another assembly can have the number of one here.
        => KnownFields.GetValue(type, static _ => []).GetOrAdd((MetadataTokens.GetToken(field.Handle), field.Home?.Name), static (asked, of) => FieldsOf(of).Single(f => f.MetadataToken == asked.Token && (asked.Home is null || f.Module.Assembly.GetName().Name == asked.Home)), type);

    /// <summary>The fields that were asked for already.</summary>
    private static readonly ConditionalWeakTable<Type, System.Collections.Concurrent.ConcurrentDictionary<(int Token, string? Home), FieldInfo>> KnownFields = [];

    /// <summary>The method of an interface that gives a property, for the interface itself or for a class behind it.</summary>
    private static MethodInfo GetterOf(Type type, ModelField field)
        => type.GetInterfaces().Prepend(type).Where(static t => t.IsInterface).SelectMany(static t => t.GetMethods(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly))
            .Single(m => m.MetadataToken == MetadataTokens.GetToken(field.Getter!.Value.Method) && m.Module.Assembly.GetName().Name == field.Getter.Value.Home.Name);

    /// <summary>The fields of a type and of its base classes, which .NET does not name when they are private there.</summary>
    private static FieldInfo[] FieldsOf(Type type)
    {
        var fields = new List<FieldInfo>();
        for (Type? of = type; of is not null; of = of.BaseType) fields.AddRange(of.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly));
        return [.. fields];
    }

    /// <summary>Whether a model stands for a struct as <c>int?</c>. As an object it is the number itself or null, and has no fields.</summary>
    private static bool IsNullable(ModelType model) => model.Record?.About.StartsWith("`struct System.Nullable<", StringComparison.Ordinal) == true;

    /// <summary>The type of the elements of an array, a list, or an interface that both have. The model of a method of .NET can have a text as its characters.</summary>
    private static Type ElementOf(Type list) => list == typeof(string) ? typeof(char) : list.IsArray ? list.GetElementType()! : list.GetGenericArguments()[0];

    /// <summary>What a method is given for a list: a copy, since it may write to it. An interface is sometimes an array and sometimes a list.</summary>
    private static object ListFor(Type type, Array elements)
        => type == typeof(string) ? new string((char[])elements) : type.IsArray || (type.IsInterface && elements.Length % 2 == 0) ? elements.Clone()
            : type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Memory<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlyMemory<>)) ? Activator.CreateInstance(type, elements.Clone())!
            : Activator.CreateInstance(typeof(List<>).MakeGenericType(ElementOf(type)), elements)!;

    /// <summary>What a method is given for a dictionary: .NET's own, or for the interface one that notes each write, also a second one for the same key.</summary>
    private static object DictionaryFor(Type type, Array pairs)
    {
        Type[] arguments = type.GetGenericArguments();
        var made = (System.Collections.IEnumerable)Activator.CreateInstance((type.IsInterface ? typeof(WrittenPairs<,>) : typeof(Dictionary<,>)).MakeGenericType(arguments))!;
        PropertyInfo item = typeof(IDictionary<,>).MakeGenericType(arguments).GetProperty("Item")!;
        foreach (object pair in pairs) item.SetValue(made, CopyOf(PartOf(pair, "Value")), [PartOf(pair, "Key")]);
        return made;

        // The values serve again.
        static object CopyOf(object value) => value is Array elements ? elements.Clone() : value;
    }

    private static object PartOf(object pair, string name) => pair.GetType().GetProperty(name)!.GetValue(pair)!;

    /// <summary>Whether it is .NET's dictionary, or the interface by which a method writes to one.</summary>
    private static bool IsDictionary(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Dictionary<,>) || type.GetGenericTypeDefinition() == typeof(IDictionary<,>));

    private static bool IsPair(Type type) => type.IsGenericType && type.GetGenericTypeDefinition() == typeof(KeyValuePair<,>);

    /// <summary>The type of the elements of what a model has as an array.</summary>
    private static Type LeafOf(Type type) => IsDictionary(type) ? typeof(KeyValuePair<,>).MakeGenericType(type.GetGenericArguments()) : ElementOf(type);

    private static object PairOf(Type type, object? key, object? value) => Activator.CreateInstance(type, key ?? "none", value)!;

    /// <summary>What a method is given for an <c>object</c>: null, one of the type that it tests for, or something else. A number in a box is told from the same number of another type.</summary>
    private static object? MakeTested(ModelType model, Type type, IReadOnlyList<object?> leaves, ref int next)
    {
        bool one = (bool)leaves[next++]!, two = (bool)leaves[next++]!;
        object other = OtherThan(type, leaves.ElementAtOrDefault(next)?.ToString()?.Length ?? 0);
        object? content = other;
        if (HasObjects(type)) content = Make(ContentOf(model), type, leaves, ref next);
        else
        {
            var skipped = new List<Type>();
            AddLeaves(skipped, ContentOf(model), type);
            next += skipped.Count;
        }
        return model.Element!.IsOptional ? (!one ? null : two ? content : other) : one ? content : two ? other : null;
    }

    /// <summary>Whether there can be an object of a class. There is none when its static constructor fails.</summary>
    private static bool HasObjects(Type type)
    {
        try
        {
            RuntimeHelpers.RunClassConstructor(type.TypeHandle);
            return true;
        }
        catch (TypeInitializationException)
        {
            return false;
        }
    }

    /// <summary>One of several objects that are not of a type.</summary>
    internal static object OtherThan(Type type, int which)
    {
        object[] others = [.. new object[] { new(), "text", 7, 7u, DayOfWeek.Friday, 7.5, (short)7, 'a', new int[1], new Version(1, 2) }.Where(o => !type.IsInstanceOfType(o))];
        return others[which % others.Length];
    }

    internal static ModelType ContentOf(ModelType model) => model.IsOptional ? ContentOf(model.Element!) : model;

    private static ModelValue ValueOf(ModelValues values, ModelType model, object? value, Type? tested)
    {
        if (tested is null) return ValueOf(values, model, value);
        if (value is not null && tested.IsInstanceOfType(value)) return model.Element!.IsOptional ? values.Some(ValueOf(values, model.Element, value)) : ValueOf(values, model, value);
        return value is not null && model.Element!.IsOptional ? values.Some(values.None(model.Element)) : values.None(model);
    }

    /// <summary>A struct or an object whose fields have the next of some values.</summary>
    private static object? Make(ModelType model, Type type, IReadOnlyList<object?> leaves, ref int next)
    {
        // The method may write to it, and the values serve again.
        if (model.Kind == ModelTypeKind.Array) return IsDictionary(type) ? DictionaryFor(type, (Array)leaves[next++]!) : ListFor(type, (Array)leaves[next++]!);
        if (model.IsOptional)
        {
            bool isThere = (bool)leaves[next++]!;
            object? content = Make(model.Element!, type, leaves, ref next);
            return isThere ? content : null;
        }
        if (model.Kind != ModelTypeKind.Record) return leaves[next++];
        if (IsNullable(model))
        {
            bool isThere = (bool)leaves[next++]!;
            Type underlying = Nullable.GetUnderlyingType(type)!;
            // The model knows only whether there is something, when what is there has no model.
            object value = model.Parts.Count == 1 ? RuntimeHelpers.GetUninitializedObject(underlying) : Make(model.Parts[1].Type, underlying, leaves, ref next)!;
            return isThere ? value : null;
        }
        if (model.Record!.IsInterface)
        {
            var given = new Dictionary<int, object?>();
            foreach (ModelField part in model.Parts)
            {
                MethodInfo getter = GetterOf(type, part);
                given.Add(getter.MetadataToken, Make(part.Type, getter.ReturnType, leaves, ref next));
            }
            return SteadyObject.For(type, given);
        }
        object made = Empty(type);
        foreach (ModelField part in model.Parts)
        {
            FieldInfo field = Field(type, part);
            object? value = Make(part.Type, field.FieldType, leaves, ref next);
            // In .NET's own classes such a number is a handle, as in a WeakReference. The garbage collector would follow it.
            if (type.Assembly == typeof(object).Assembly && !type.IsValueType && value is nint or nuint) value = Activator.CreateInstance(field.FieldType);
            field.SetValue(made, value);
        }
        return made;
    }

    /// <summary>
    /// Objects whose constructor never ran and whose class has something to do at their end, as closing a file by its number. They stay until the process ends, so that this never happens.
    /// </summary>
    private static readonly System.Collections.Concurrent.ConcurrentBag<object> NeverEnded = [];

    /// <summary>An object with nothing in it. Of an abstract class there is none, but one of a class that is derived from it.</summary>
    private static object Empty(Type type)
    {
        // The runtime takes one of these apart itself.
        if (type == typeof(Type)) return typeof(int);
        Type? of = type.IsAbstract ? type.Assembly.GetTypes().FirstOrDefault(t => !t.IsAbstract && !t.ContainsGenericParameters && t.IsSubclassOf(type)) : type;
        object made = RuntimeHelpers.GetUninitializedObject(of ?? throw new NotSupportedException($"no class is derived from the abstract {type}"));
        if (made.GetType().GetMethod("Finalize", BindingFlags.Instance | BindingFlags.NonPublic, [])?.DeclaringType != typeof(object)) NeverEnded.Add(made);
        return made;
    }

    internal static ModelValue ValueOf(ModelValues values, ModelType model, object? value)
    {
        if (IsNullable(model)) return model.Parts.Count == 1 ? values.Whole(model, [values.Bool(value is not null)]) : values.Whole(model, [values.Bool(value is not null), value is null ? values.Zero(model.Parts[1].Type) : ValueOf(values, model.Parts[1].Type, value)]);
        if (model.IsOptional) return value is null ? values.None(model) : values.Some(ValueOf(values, model.Element!, value));
        if (model == ModelType.Characters) return values.Characters((string?)value);
        ArgumentNullException.ThrowIfNull(value);
        if (value is string text && model.Kind != ModelTypeKind.Array) return values.Text(ModelType.Text, text);
        if (model.Kind == ModelTypeKind.Tuple) return values.Whole(model, [ValueOf(values, model.Parts[0].Type, PartOf(value, "Key")), ValueOf(values, model.Parts[1].Type, PartOf(value, "Value"))]);
        if (model.Record is { IsInterface: true }) return values.Whole(model, [.. model.Parts.Select(p => ValueOf(values, p.Type, GetterOf(value.GetType(), p).Invoke(value, null)))]);
        if (model.Kind == ModelTypeKind.Record)
            return values.Whole(model, [.. model.Parts.Select(p => ValueOf(values, p.Type, Field(value.GetType(), p).GetValue(value)!))]);
        if (model.Kind == ModelTypeKind.Array)
        {
            System.Collections.IEnumerable items = value is System.Collections.IEnumerable enumerable
                ? enumerable
                : (System.Collections.IEnumerable)value.GetType().GetMethod("ToArray")!.Invoke(value, null)!;
            object?[] array = [.. items.Cast<object?>()];
            ModelValue all = values.NewArray(model.Element!, values.Literal(32, (ulong)array.Length));
            for (int i = 0; i < array.Length; i++) all = values.SetElement(all, values.Literal(32, (ulong)i), ValueOf(values, model.Element!, array[i]));
            return all;
        }
        if (value is double real) return values.Real(model, BitConverter.DoubleToUInt64Bits(real));
        if (value is float small) return values.Real(model, BitConverter.SingleToUInt32Bits(small));
        if (value is decimal exact) return values.Real(model, BitsOf(exact));
        if (value is BigInteger whole) return values.Big(whole);
        return value is bool truth ? values.Bool(truth) : values.Literal(model.Width, Bits(value));
    }

    /// <summary>The sign with the scale, and then the three parts of the number.</summary>
    private static UInt128 BitsOf(decimal number)
        => decimal.GetBits(number) is [int low, int middle, int high, int flags] ? new UInt128((ulong)(uint)flags << 32 | (uint)high, (ulong)(uint)middle << 32 | (uint)low) : default;

    internal static LeanTerm Term(ModelValue value) => LeanSyntax.Of(value, [.. value.Arguments.Select(Term)]);

    private static Type Plain(Type type) => type.IsEnum ? Enum.GetUnderlyingType(type) : type;

    private static int WidthOf(Type type) => Plain(type) == typeof(char) ? 16 : IsWide(type) ? 128 : Marshal.SizeOf(Plain(type)) * 8;

    private static bool IsWide(Type type) => type == typeof(Int128) || type == typeof(UInt128);

    private static UInt128 Bits(object value) => value switch
    {
        Int128 wide => (UInt128)wide,
        UInt128 wide => wide,
        char letter => letter,
        ulong number => number,
        Enum named => Bits(System.Convert.ChangeType(named, Plain(named.GetType()), CultureInfo.InvariantCulture)),
        _ => (ulong)System.Convert.ToInt64(value, CultureInfo.InvariantCulture),
    };

    // ---- inputs --------------------------------------------------------------------------------

    /// <summary>The types of the numbers, bools and texts that the parameters of a method are made of.</summary>
    public static IReadOnlyList<Type> LeavesOf(MethodModel model, MethodBase compiled, List<(int Leaf, ModelType Element)>? objects = null)
    {
        var leaves = new List<Type>();
        for (int i = 0; i < model.Inputs.Count; i++)
        {
            if (model.Inputs[i] is { } tested && model.Method.Parameters[i].IsTested)
            {
                leaves.AddRange([typeof(bool), typeof(bool)]);
                AddLeaves(leaves, ContentOf(tested.Type), TypeOfPlace(model, compiled, i), objects);
            }
            else if (model.Inputs[i] is { } input) AddLeaves(leaves, input.Type, TypeOfPlace(model, compiled, i), objects);
            else if (!model.Method.Parameters[i].IsPlace && !HasNothing(model.Method.Parameters[i], null)) leaves.Add(TypeOfPlace(model, compiled, i));
        }
        return leaves;
    }

    private static void AddLeaves(List<Type> leaves, ModelType part, Type type, List<(int Leaf, ModelType Element)>? objects = null)
    {
        if (part.IsOptional)
        {
            leaves.Add(typeof(bool));
            AddLeaves(leaves, part.Element!, type, objects);
        }
        else if (part.Kind == ModelTypeKind.Array)
        {
            if (!IsDictionary(type) && ContentOf(part.Element!) is { Kind: ModelTypeKind.Record } element && !IsNullable(element)) objects?.Add((leaves.Count, part.Element!));
            leaves.Add(LeafOf(type).MakeArrayType());
        }
        else if (part.Kind != ModelTypeKind.Record) leaves.Add(type);
        else if (IsNullable(part))
        {
            leaves.Add(typeof(bool));
            if (part.Parts.Count > 1) AddLeaves(leaves, part.Parts[1].Type, Nullable.GetUnderlyingType(type)!, objects);
        }
        else foreach (ModelField field in part.Parts) AddLeaves(leaves, field.Type, part.Record!.IsInterface ? GetterOf(type, field).ReturnType : Field(type, field).FieldType, objects);
    }

    /// <summary>As <see cref="Inputs"/>, and the arrays of objects have objects as the model describes them, also behind an interface or an abstract class.</summary>
    public static IEnumerable<object?[]> InputsFor(MethodModel model, MethodBase compiled, Random random, int most)
    {
        var objects = new List<(int Leaf, ModelType Element)>();
        return WithObjects(LeavesOf(model, compiled, objects), objects, random, most);
    }

    private static IEnumerable<object?[]> WithObjects(IReadOnlyList<Type> leaves, List<(int Leaf, ModelType Element)> objects, Random random, int most)
    {
        if (objects.Count == 0) return Inputs(leaves, random, most);
        // A number stands there until the array is made.
        Type[] plain = [.. leaves];
        var contents = new object?[objects.Count][][];
        for (int i = 0; i < contents.Length; i++)
        {
            plain[objects[i].Leaf] = typeof(int);
            var within = new List<Type>();
            var further = new List<(int Leaf, ModelType Element)>();
            AddLeaves(within, objects[i].Element, leaves[objects[i].Leaf].GetElementType()!, further);
            contents[i] = [.. WithObjects(within, further, random, 40)];
        }
        return Inputs(plain, random, most).Select(input =>
        {
            for (int i = 0; i < contents.Length; i++)
            {
                Type type = leaves[objects[i].Leaf].GetElementType()!;
                Array all = Array.CreateInstance(type, random.Next(5));
                for (int k = 0; k < all.Length; k++)
                {
                    int next = 0;
                    all.SetValue(Make(objects[i].Element, type, contents[i][random.Next(contents[i].Length)], ref next), k);
                }
                input[objects[i].Leaf] = all;
            }
            return input;
        });
    }

    /// <summary>An array of objects behind an interface, each with other properties.</summary>
    public static Array ObjectsBehind(Type type, ModelType model, Random random, int length)
    {
        var leaves = new List<Type>();
        AddLeaves(leaves, model, type);
        object?[][] given = [.. Inputs(leaves, random, 200)];
        Array all = Array.CreateInstance(type, length);
        for (int i = 0; i < length; i++)
        {
            int next = 0;
            all.SetValue(Make(model, type, given[random.Next(given.Length)], ref next), i);
        }
        return all;
    }

    /// <summary>All combinations of edge values if there are at most so many, else that many of them; then a quarter as many of any values.</summary>
    public static IEnumerable<object?[]> Inputs(IReadOnlyList<Type> types, Random random, int most)
    {
        object?[][] edges = [.. types.Select(Edges)];
        long all = edges.Aggregate(1L, static (n, e) => Math.Min(n * e.Length, int.MaxValue));
        for (long i = 0; i < Math.Min(all, most); i++)
        {
            long rest = i;
            yield return [.. edges.Select(e =>
            {
                if (all > most) return e[random.Next(e.Length)];
                object? value = e[rest % e.Length];
                rest /= e.Length;
                return value;
            })];
        }
        if (all <= most && types.All(static t => t.IsEnum || t == typeof(bool))) yield break;
        for (int i = 0; i < most / 4; i++) yield return [.. types.Select(t => Any(t, random))];
    }

    private static object? Any(Type type, Random random)
        => type == typeof(string) ? AnyText(random) : Nullable.GetUnderlyingType(type) is { } maybe ? (random.Next(4) == 0 ? null : Any(maybe, random)) : type.IsArray ? ArrayOf(type, [.. Enumerable.Range(0, random.Next(6)).Select(_ => Any(type.GetElementType()!, random))])
            : IsPair(type) && type.GetGenericArguments() is var arguments ? PairOf(type, arguments[0] == typeof(string) ? "text" + random.Next(9) : Any(arguments[0], random), Any(arguments[1], random))
            : IsMemory(type) ? PartOf(type, (Array)Any(type.GetGenericArguments()[0].MakeArrayType(), random)!, random.Next(3))
            : IsList(type) ? Activator.CreateInstance(type, Any(ElementOf(type).MakeArrayType(), random)) : IsStruct(type) ? Filled(type, _ => t => Any(t, random)) : type == typeof(double) ? AnyDouble(random) : type == typeof(float) ? (float)AnyDouble(random) : type == typeof(decimal) ? AnyDecimal(random) : type == typeof(BigInteger) ? AnyBigInteger(random) : IsWide(type) ? AnyWide(type, random) : Of(type, (ulong)random.NextInt64(long.MinValue, long.MaxValue) >> (random.Next(4) == 0 ? random.Next(64) : 0));

    /// <summary>Null, short ones of few letters so that two of them are often equal or differ in one place, and any characters at all, also halves of letters.</summary>
    private static string? AnyText(Random random) => random.Next(8) switch
    {
        0 => null,
        1 or 2 => (string?)TextEdges[random.Next(TextEdges.Length)],
        3 => new string([.. Enumerable.Range(0, random.Next(5)).Select(_ => (char)random.Next(65536))]),
        4 => random.Next(100_000).ToString(CultureInfo.InvariantCulture),
        _ => new string([.. Enumerable.Range(0, random.Next(4)).Select(_ => "abA0"[random.Next(4)])]),
    };

    /// <summary>Among them the texts of the samples, some that differ from them in one letter, and one whose letters another one has in another form.</summary>
    private static readonly object?[] TextEdges = ["text", null, "", "a", "ab", "b", "USD", "USd", "EUR", "aba", "007", "2147483648", "one", "two", "three", "seven", "eleven", "elevem", "\0", "\ud83d", "\ude00", "\ud83d\ude00", "\u00e4", "a\u0308"];

    /// <summary>Of any length: two long ones have no product that fits, and two short ones no interesting quotient.</summary>
    private static object AnyWide(Type type, Random random)
    {
        UInt128 bits = new UInt128((ulong)random.NextInt64(long.MinValue, long.MaxValue), (ulong)random.NextInt64(long.MinValue, long.MaxValue)) >> random.Next(128);
        return OfWide(type, random.Next(2) == 0 ? bits : 0 - bits);
    }

    private static object OfWide(Type type, UInt128 bits)
    {
        if (type == typeof(UInt128)) return bits;
        Int128 signed = (Int128)bits;
        return signed;
    }

    private static double AnyDouble(Random random) => random.Next(3) switch
    {
        0 => BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)),
        1 => random.Next(-20, 20),
        _ => (random.NextDouble() - 0.5) * 1000,
    };

    private static decimal AnyDecimal(Random random) => random.Next(3) == 0
        ? new decimal(random.Next(), random.Next(), random.Next(), random.Next(2) == 0, (byte)random.Next(29))
        : new decimal(random.Next(-100000, 100000)) / 100m;

    private static readonly object?[] FloatEdges = [0f, -0f, 1f, -1.5f, 2.5f, 3.5f, 0.1f, 1e30f, -1e30f, 16777217f, 2147483648f, 9.3e18f, float.Epsilon, float.PositiveInfinity, float.NegativeInfinity, float.NaN];

    private static readonly object?[] DoubleEdges = [0.0, -0.0, 1.0, -1.5, 2.5, 3.5, 0.1, 1e300, -1e300, 2147483648.0, 9.3e18, double.Epsilon, double.PositiveInfinity, double.NegativeInfinity, double.NaN];
    private static readonly object?[] DecimalEdges = [0m, 0.00m, -0.0m, 1m, 1.0m, -1.00m, 2.5m, 3.5m, -2.5m, 0.005m, 0.0000000000000000000000000001m, 2147483648m, 9223372036854775808m, decimal.MaxValue, decimal.MinValue];
    /// <summary>Of any length up to some hundred bits, often beside a power of two.</summary>
    private static BigInteger AnyBigInteger(Random random)
    {
        BigInteger number = random.Next(3) switch
        {
            0 => random.Next(200),
            1 => (BigInteger.One << random.Next(300)) + random.Next(-2, 3),
            _ => new BigInteger(random.NextInt64()) * random.NextInt64() * random.NextInt64() >> random.Next(190),
        };
        return random.Next(2) == 0 ? number : -number;
    }

    /// <summary>Where the numbers of 8 to 128 bits begin and end, where the pieces of a <c>BigInteger</c> do, and the numbers of 255 and 256 bits, all on both sides of zero.</summary>
    internal static readonly object?[] BigIntegerEdges = [.. new[] { 0, 2, 7, 8, 15, 16, 31, 32, 63, 64, 95, 96, 127, 128, 255, 256 }
        .SelectMany(static bits => new[] { -1, 0, 1 }.Select(near => (BigInteger.One << bits) + near)).Append(10).SelectMany(static n => new[] { n, -n }).Distinct().Cast<object?>()];

    private static readonly int[] ArrayLengths = [0, 1, 2, 5];

    private static object?[] Edges(Type type)
    {
        if (type == typeof(string)) return TextEdges;
        if (Nullable.GetUnderlyingType(type) is { } maybe) return [null, .. Edges(maybe)];
        if (type == typeof(bool)) return [false, true];
        if (type == typeof(double)) return DoubleEdges;
        if (type == typeof(float)) return FloatEdges;
        if (type == typeof(decimal)) return DecimalEdges;
        if (type == typeof(BigInteger)) return BigIntegerEdges;
        if (IsWide(type))
        {
            UInt128 top = UInt128.One << 127, half = UInt128.One << 64;
            UInt128[] wide = [0, 1, 2, 7, 10, 127, 128, 255, 256, 32767, 32768, 65535, 65536, int.MaxValue, 1U << 31, uint.MaxValue, half >> 1, (half >> 1) - 1, half - 1, half, half + 1, top - 1, top, top + 1];
            return [.. wide.Concat(wide.Select(static n => 0 - n)).Distinct().Select(n => OfWide(type, n))];
        }
        if (type.IsArray)
        {
            object?[] of = Edges(type.GetElementType()!);
            return [.. ArrayLengths.Select(n => ArrayOf(type, [.. Enumerable.Range(0, n).Select(i => of[(i * 7 + n) % of.Length])]))];
        }
        if (IsPair(type))
        {
            (object?[] keys, object?[] kept) = (Edges(type.GetGenericArguments()[0]), Edges(type.GetGenericArguments()[1]));
            // The last two have the keys of the first two and other values.
            return [.. Enumerable.Range(0, 6).Select(n => PairOf(type, keys[((n % 4 * 5) + 1) % keys.Length], kept[(n * 3 + 1) % kept.Length]))];
        }
        // An object in an array can have a list of its own.
        if (IsList(type)) return [.. Edges(ElementOf(type).MakeArrayType()).Select(elements => Activator.CreateInstance(type, elements))];
        if (IsMemory(type)) return [.. Edges(type.GetGenericArguments()[0].MakeArrayType()).SelectMany(elements => Enumerable.Range(0, 2).Select(start => PartOf(type, (Array)elements!, start)))];
        if (IsStruct(type)) return [.. Enumerable.Range(0, 6).Select(n => Filled(type, i => t => Edges(t) is var of ? of[(i * 5 + n) % of.Length] : null))];
        if (type.IsEnum) return [.. Enum.GetValues(type).Cast<object?>(), Of(type, 99)];
        ulong high = 1UL << (WidthOf(type) - 1);
        ulong[] values = [0, 1, 2, 3, 10, 31, 32, 33, 63, 64, 97, 100, 122, high - 1, high, high + 1, ulong.MaxValue, ulong.MaxValue - 1, ulong.MaxValue - 9,
            127, 128, 255, 256, 32767, 32768, 46341, 65535, 0x7fffffff, 0x80000000, 0xffffffff];
        return [.. values.Select(v => Of(type, v)).Distinct()];
    }

    private static bool IsList(Type type) => type.IsGenericType && type.GetGenericTypeDefinition() == typeof(List<>);

    private static bool IsMemory(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Memory<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlyMemory<>));

    /// <summary>What an array has from an element on. Its fields must not be filled with any numbers: .NET would read behind the array.</summary>
    private static object PartOf(Type type, Array elements, int start)
    {
        start = Math.Min(start, elements.Length);
        return Activator.CreateInstance(type, elements, start, elements.Length - start)!;
    }

    /// <summary>Whether it is a struct or a class with fields.</summary>
    private static bool IsStruct(Type type) => type is { IsPrimitive: false, IsEnum: false, IsArray: false } && type != typeof(string) && type != typeof(decimal) && type != typeof(BigInteger) && !IsWide(type);

    private static Array ArrayOf(Type type, object?[] elements)
    {
        Array made = Array.CreateInstance(type.GetElementType()!, elements.Length);
        for (int i = 0; i < elements.Length; i++) made.SetValue(elements[i], i);
        return made;
    }

    /// <summary>The types an object of which is being made, from the outside in.</summary>
    [ThreadStatic]
    private static HashSet<Type>? _beingFilled;

    /// <summary>An object with these values in its fields. Inside an object of the same type there is none: a tree would have no end otherwise.</summary>
    private static object? Filled(Type type, Func<int, Func<Type, object?>> value)
    {
        HashSet<Type> outer = _beingFilled ??= [];
        if (!outer.Add(type)) return null;
        try
        {
            object made = RuntimeHelpers.GetUninitializedObject(type);
            FieldInfo[] fields = FieldsOf(type);
            for (int i = 0; i < fields.Length; i++) fields[i].SetValue(made, value(i)(fields[i].FieldType));
            return made;
        }
        finally { outer.Remove(type); }
    }

    private static object Of(Type type, ulong bits)
    {
        object value = Type.GetTypeCode(Plain(type)) switch
        {
            TypeCode.Boolean => (bits & 1) != 0,
            TypeCode.Byte => (byte)bits,
            TypeCode.SByte => (sbyte)bits,
            TypeCode.Int16 => (short)bits,
            TypeCode.UInt16 => (ushort)bits,
            TypeCode.Char => (char)bits,
            TypeCode.Int32 => (int)bits,
            TypeCode.UInt32 => (uint)bits,
            TypeCode.Int64 => (long)bits,
            TypeCode.UInt64 => bits,
            _ => throw new ArgumentException($"No values for {type}.", nameof(type)),
        };
        return type.IsEnum ? Enum.ToObject(type, value) : value;
    }
}

/// <summary>What a method writes into a dictionary that it is given, in its order. Nothing can be read from it but this.</summary>
internal sealed class WrittenPairs<TKey, TValue> : IDictionary<TKey, TValue> where TKey : notnull
{
    private readonly List<KeyValuePair<TKey, TValue>> _pairs = [];

    public TValue this[TKey key]
    {
        get => throw new NotSupportedException();
        set => _pairs.Add(new(key, value));
    }

    public IEnumerator<KeyValuePair<TKey, TValue>> GetEnumerator() => _pairs.GetEnumerator();

    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();

    public ICollection<TKey> Keys => throw new NotSupportedException();

    public ICollection<TValue> Values => throw new NotSupportedException();

    public int Count => throw new NotSupportedException();

    public bool IsReadOnly => false;

    public void Add(TKey key, TValue value) => throw new NotSupportedException();

    public void Add(KeyValuePair<TKey, TValue> item) => throw new NotSupportedException();

    public void Clear() => throw new NotSupportedException();

    public bool Contains(KeyValuePair<TKey, TValue> item) => throw new NotSupportedException();

    public bool ContainsKey(TKey key) => throw new NotSupportedException();

    public void CopyTo(KeyValuePair<TKey, TValue>[] array, int arrayIndex) => throw new NotSupportedException();

    public bool Remove(TKey key) => throw new NotSupportedException();

    public bool Remove(KeyValuePair<TKey, TValue> item) => throw new NotSupportedException();

    public bool TryGetValue(TKey key, [System.Diagnostics.CodeAnalysis.MaybeNullWhen(false)] out TValue value) => throw new NotSupportedException();
}
