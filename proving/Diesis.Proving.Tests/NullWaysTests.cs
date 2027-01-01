// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Threading;
using System.Threading.Tasks;
using Xunit;
using Xunit.Abstractions;

namespace Diesis.Proving.Tests;

/// <summary>
/// C# does not always say whether an object may be missing: in old code, in a field of a type parameter, in an element of an array or in <c>default</c>. A model then has to have both cases, or there is
/// none. Here such an object comes from every place, goes on in every way, and every question is asked about it. The answer of a model has to be that of .NET for a missing object, too.
/// </summary>
public class NullWaysTests(ITestOutputHelper output)
{
    /// <param name="Name">What it is called in a message.</param>
    /// <param name="Given">The types of the parameters that it needs.</param>
    /// <param name="Push">Puts the object on the stack.</param>
    /// <param name="With">What to call the method with, so that the object is this one or missing. Null when it is always missing.</param>
    /// <param name="IsPromised">Whether C# says that the object is there.</param>
    private sealed record Source(string Name, Type[] Given, Action<ILGenerator> Push, Func<bool, object?, object?[]>? With, bool IsPromised = false);

    /// <param name="Change">Makes another object on the stack of the one that is there.</param>
    private sealed record Way(string Name, Action<ILGenerator> Change);

    private sealed record Caller(string Type, string Name, string Text, Source From);

    private static readonly int[] Numbers = [0, 3];

    private const BindingFlags Any = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;

    /// <param name="of">Which kind of object.</param>
    /// <param name="optimized">How the samples are compiled.</param>
    /// <param name="least">So many questions about an object that C# says is there have an answer.</param>
    [Theory]
    [InlineData("OfAFixedObject", true, 3180)]
    [InlineData("OfAFixedObject", false, 3180)]
    [InlineData("OfAnObject", true, 78)]
    [InlineData("OfAnObject", false, 78)]
    [InlineData("OfAnArray", true, 78)]
    [InlineData("OfAnArray", false, 78)]
    public async Task Every_question_about_an_object_that_may_be_missing_is_answered_as_in_NET(string of, bool optimized, int least)
    {
        string samples = CompiledCodeSupport.Samples(optimized);
        string folder = Directory.CreateTempSubdirectory("diesis-").FullName;
        string path = Path.Combine(folder, "Diesis.Samples.Callers.dll");
        File.Copy(samples, Path.Combine(folder, Path.GetFileName(samples)));
        var context = LoadedCopies.New("ways");
        var wrong = new ConcurrentBag<string>();
        var refused = new ConcurrentDictionary<string, int>();
        var answered = new ConcurrentDictionary<string, int>();
        int models = 0, promised = 0;
        try
        {
            Assembly loaded = context.LoadFromAssemblyPath(samples);
            Type home = loaded.GetType("Diesis.Samples.NullWays+" + of)!;
            Type kind = home.GetMethod("Same", Any)!.ReturnType;
            List<Caller> callers = Write(home, kind, path);
            // From memory, since Windows does not delete the file of an assembly that is loaded.
            using var file = new MemoryStream(File.ReadAllBytes(path));
            Assembly compiled = context.LoadFromStream(file);
            object there = kind.IsArray ? new[] { 7 } : kind.GetConstructors()[0].GetParameters().Length == 0 ? Activator.CreateInstance(kind)! : Activator.CreateInstance(kind, 7)!;
            callers.InsertRange(0, OfSamples(home, kind, there));
            int next = -1;
            Task[] all = [.. Enumerable.Range(0, Math.Max(2, Environment.ProcessorCount / 8)).Select(_ => Task.Factory.StartNew(() =>
            {
                using CodeLibrary library = CodeLibrary.Beside(path);
                CodeAssembly assembly = library.Open(path);
                // What a method calls has its model once for all its callers. A refusal may leave a part of it there.
                var known = new CodeModels();
                while (Interlocked.Increment(ref next) is var at && at < callers.Count)
                {
                    Caller caller = callers[at];
                    bool isOfSamples = caller.Type.StartsWith("Diesis.", StringComparison.Ordinal);
                    CilMethod method = CodeModels.Find(isOfSamples ? library.Load("Diesis.Samples") : assembly, $"{caller.Type}.{caller.Name}")[0];
                    if (Compare(known, method, (isOfSamples ? home : compiled.GetType(caller.Type)!).GetMethod(caller.Name, Any)!, caller, there, refused, out bool hasModel) is { } problem) wrong.Add($"{caller.Text}: {problem}");
                    if (!hasModel)
                    {
                        known = new CodeModels();
                        continue;
                    }
                    Interlocked.Increment(ref models);
                    if (caller.From.IsPromised) Interlocked.Increment(ref promised);
                    answered.AddOrUpdate(caller.From.Name, 1, static (_, n) => n + 1);
                }
            }, CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default))];
            await Task.WhenAll(all);
            output.WriteLine($"{of}: {callers.Count} callers, {models} with a model, {promised} of an object that is there; {wrong.Count} wrong");
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
        foreach ((string why, int count) in refused.OrderByDescending(static r => r.Value).Take(40)) output.WriteLine($"  refused {count} {why}");
        foreach ((string from, int count) in answered.OrderByDescending(static r => r.Value)) output.WriteLine($"  answered {count} {from}");
        Assert.True(wrong.IsEmpty, $"{wrong.Count} wrong:\n{string.Join('\n', wrong.Order(StringComparer.Ordinal).Take(20))}");
        Assert.True(promised >= least, $"only {promised} models of an object that is there");
    }

    /// <summary>A static constructor would be refused without this too, since no value can be calculated from an object that is missing. But then the reason would not say what is wrong.</summary>
    [Theory]
    [InlineData("StaticOfAPair")]
    [InlineData("StaticOfAPairByAMethod")]
    [InlineData("StaticOfAWrap")]
    public void A_static_field_for_an_object_that_may_be_missing_is_refused_by_name(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
            CilMethod found = CodeModels.Find(library.Load("Diesis.Samples"), "Diesis.Samples.NullWays.OfAFixedObject." + method)[0];
            Assert.Equal("a static constructor with a static field for an object that may be missing", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct);
        }
    }

    /// <summary>The instructions for the fields of an object may name a static field, too. .NET does not look at the object then, so nothing fails when it is missing.</summary>
    [Theory]
    [InlineData("ldfld", true)]
    [InlineData("ldflda", true)]
    [InlineData("stfld", true)]
    [InlineData("ldfld", false)]
    public void A_static_field_that_is_named_as_one_of_an_object_is_refused(string operation, bool isStatic)
        => KeptDelegateTests.Check(isStatic ? "a static field that is used as one of an object" : null, ".throws .nullReference", module =>
        {
            TypeBuilder user = KeptDelegateTests.Class(module, "User", false);
            FieldBuilder number = user.DefineField("Number", typeof(int), FieldAttributes.Public | (isStatic ? FieldAttributes.Static : 0));
            ILGenerator code = KeptDelegateTests.Method(user, "Use", out _);
            code.Emit(OpCodes.Ldnull);
            if (operation == "stfld")
            {
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Stfld, number);
                code.Emit(OpCodes.Ldarg_0);
            }
            else
            {
                code.Emit(operation == "ldfld" ? OpCodes.Ldfld : OpCodes.Ldflda, number);
                if (operation == "ldflda") code.Emit(OpCodes.Ldind_I4);
            }
            code.Emit(OpCodes.Ret);
            return [user];
        });

    /// <summary>Null when a method has no model, or one that is right for an object that is there and for one that is missing.</summary>
    private static string? Compare(CodeModels models, CilMethod method, MethodInfo compiled, Caller caller, object there, ConcurrentDictionary<string, int> refused, out bool hasModel)
    {
        hasModel = false;
        try
        {
            models.AddWithCondition(method);
        }
        catch (NotModeledException problem)
        {
            refused.AddOrUpdate(problem.Construct, 1, static (_, n) => n + 1);
            return null;
        }
        hasModel = true;
        MethodModel model = models.Methods.First(m => m.Model.Method.Equals(method)).Model;
        var runner = new ModelRunner(models);
        // What the model takes: there may be a place for null in it.
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(3), 40))
        {
            // A number may say how many rounds a loop has.
            if (input.Any(static i => i is int and (> 1000 or < -1000))) continue;
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static _ => { });
            if (!runner.Agrees(model, given, result, exception, out string ends)) return $"for ({string.Join(", ", input)}) the model {ends}, .NET {exception ?? result?.ToString()}";
        }
        if (caller.From.With is not { } with || model.Parameters.Any(static p => !p.Type.IsOptional && HasOption(p.Type))) return null;
        // The model has no place for null. Then no answer may depend on whether the object is missing.
        foreach (bool flag in (bool[])[true, false])
        {
            string has = End(there), hasNot = End(null);
            // An object that is used counts as one that is there.
            if (hasNot != "System.NullReferenceException" && has != hasNot) return $"for {flag} .NET gives {has}, and {hasNot} without the object, and the model says nothing about that";

            string End(object? given)
            {
                try
                {
                    return compiled.Invoke(null, with(flag, given))?.ToString() ?? "null";
                }
                catch (TargetInvocationException thrown)
                {
                    return thrown.InnerException!.GetType().FullName!;
                }
            }
        }
        return null;
    }

    private static bool HasOption(ModelType type) => type.IsOptional || (type.HasParts && type.Parts.Any(static p => HasOption(p.Type))) || (type.Kind == ModelTypeKind.Array && HasOption(type.Element!));

    // ---- the methods ---------------------------------------------------------------------------

    private static List<Caller> Write(Type home, Type kind, string path)
    {
        var file = new PersistedAssemblyBuilder(new AssemblyName("Diesis.Samples.Callers"), typeof(object).Assembly);
        ModuleBuilder module = file.DefineDynamicModule("Callers");
        var callers = new List<Caller>();
        foreach (Source source in Sources(home, kind))
            foreach (Way way in Ways(home, kind))
            {
                // A method is looked for by its name in all methods of its type.
                TypeBuilder type = module.DefineType($"Callers{callers.Count}", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
                foreach (Way question in Questions(home, kind))
                {
                    var caller = new Caller(type.Name, $"Case{callers.Count}", $"{source.Name}, {way.Name}, {question.Name}", source);
                    ILGenerator il = type.DefineMethod(caller.Name, MethodAttributes.Public | MethodAttributes.Static, typeof(int), [typeof(bool), .. source.Given]).GetILGenerator();
                    source.Push(il);
                    way.Change(il);
                    question.Change(il);
                    il.Emit(OpCodes.Ret);
                    callers.Add(caller);
                }
                type.CreateType();
            }
        using FileStream to = File.Create(path);
        file.Save(to);
        return callers;
    }

    /// <summary>The methods of the samples that take the object from somewhere and ask about it themselves.</summary>
    private static IEnumerable<Caller> OfSamples(Type home, Type kind, object there)
    {
        Type old = home.GetNestedType("Old", Any)!, has = Of(home, "IHas`1", kind), keeps = Of(home, "Keeps`1", kind), holds = Of(home, "Holds`1", kind);
        Type olds = old.MakeArrayType();
        Type? loose = home.GetNestedType("Loose", Any);
        foreach (MethodInfo method in home.GetMethods(Any).Where(m => m is { IsStatic: true, IsPublic: true } && m.ReturnType == typeof(int) && m.GetParameters().All(p => p.ParameterType == typeof(bool) || p.ParameterType == typeof(int) || p.ParameterType == old || p.ParameterType == olds || p.ParameterType == kind || p.ParameterType == holds || p.ParameterType == has || p.ParameterType == loose || (p.ParameterType == typeof(int[]) && p.Name == "numbers"))))
        {
            Type[] given = [.. method.GetParameters().Select(static p => p.ParameterType)];
            Func<bool, object?, object?[]>? with = !given.Any(t => t == old || t == olds || t == has || t == holds || t == loose) ? null
                : (flag, x) => [.. given.Select(t => t == typeof(bool) ? flag : t == typeof(int) ? 2 : t == typeof(int[]) ? Numbers.Clone() : t == olds ? ArrayOf(old, SetOld(old, x)) : t == kind ? there : t == holds ? Activator.CreateInstance(holds, x) : t == has ? Activator.CreateInstance(keeps, x)
                    : t == loose ? x is null ? Activator.CreateInstance(loose) : loose.GetMethod("Full", Any)!.Invoke(null, null) : SetOld(old, x))];
            yield return new Caller($"Diesis.Samples.NullWays.{home.Name}", method.Name, method.Name, new Source("a method of the samples", given, static _ => { }, with));
        }
    }

    private static object SetOld(Type old, object? x)
    {
        object made = Activator.CreateInstance(old)!;
        old.GetField("Field", Any)!.SetValue(made, x);
        old.GetProperty("Value", Any)!.SetValue(made, x);
        return made;
    }

    private static Type Of(Type home, string name, Type kind) => home.DeclaringType!.GetNestedType(name, Any)!.MakeGenericType(kind);

    private static MethodInfo Getter(Type type, string name) => type.GetProperty(name, Any)!.GetMethod!;

    private static IEnumerable<Source> Sources(Type home, Type kind)
    {
        Type old = home.GetNestedType("Old", Any)!, own = home.GetNestedType("New", Any)!;
        Type keeps = Of(home, "Keeps`1", kind), kept = Of(home, "Kept`1", kind), wrap = Of(home, "Wrap`1", kind), has = Of(home, "IHas`1", kind);
        Type pair = typeof(KeyValuePair<,>).MakeGenericType(typeof(int), kind), two = typeof(ValueTuple<,>).MakeGenericType(kind, typeof(int)), list = typeof(List<>).MakeGenericType(kind);

        yield return new Source("a parameter", [kind], static il => il.Emit(OpCodes.Ldarg_1), null, IsPromised: true);
        foreach ((string name, MemberInfo member) in Members(own, "Sure", "SureValue", "GetSure")) yield return new Source($"New.{name}", [own], il => Get(il, member), null, IsPromised: true);
        foreach ((string name, MemberInfo member) in Members(own, "Perhaps", "PerhapsValue", "GetPerhaps")) yield return new Source($"New.{name}", [own], il => Get(il, member), null);
        foreach ((string name, MemberInfo member) in Members(old, "Field", "Value", "Get")) yield return new Source($"Old.{name}", [old], il => Get(il, member), (flag, x) => [flag, SetOld(old, x)]);
        foreach ((string name, MemberInfo member) in Members(keeps, "Field", "Value", "Get")) yield return new Source($"Keeps.{name}", [keeps], il => Get(il, member), (flag, x) => [flag, Activator.CreateInstance(keeps, x)]);
        yield return new Source("Kept.Value", [kept], il => Get(il, Getter(kept, "Value")), (flag, x) => [flag, Activator.CreateInstance(kept, x)]);
        yield return new Source("IHas.Value", [has], il => Get(il, Getter(has, "Value")), (flag, x) => [flag, Activator.CreateInstance(keeps, x)]);
        foreach ((string name, MemberInfo member) in Members(wrap, "Field", "Value", "Get"))
        {
            yield return new Source($"Wrap.{name}", [wrap], il => Get(il, member), (flag, x) => [flag, Activator.CreateInstance(wrap, x)]);
            yield return new Source($"default(Wrap).{name}", [], il => GetOfDefault(il, wrap, member), null);
        }
        // C# says that the object is there, and it is not.
        yield return new Source("default(Sheet).Item", [], il => GetOfDefault(il, home.GetNestedType("Sheet", Any)!, home.GetNestedType("Sheet", Any)!.GetField("Item", Any)!), null);
        yield return new Source("KeyValuePair.Value", [pair], il => Get(il, Getter(pair, "Value")), (flag, x) => [flag, Activator.CreateInstance(pair, 1, x)]);
        yield return new Source("default(KeyValuePair).Value", [], il => GetOfDefault(il, pair, Getter(pair, "Value")), null);
        yield return new Source("a tuple", [two], il => Get(il, two.GetField("Item1")!), (flag, x) => [flag, Activator.CreateInstance(two, x, 1)]);
        yield return new Source("a default tuple", [], il => GetOfDefault(il, two, two.GetField("Item1")!), null);
        yield return new Source("a tuple in a method", [two], il => { il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Call, home.GetMethod("OfTwo", Any)!); }, (flag, x) => [flag, Activator.CreateInstance(two, x, 1)]);
        yield return new Source("an element of an array", [kind.MakeArrayType()], il => { il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelem_Ref); }, (flag, x) => [flag, ArrayOf(kind, x)]);
        yield return new Source("the first of an array", [kind.MakeArrayType()], il => { il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Call, home.GetMethod("First", Any)!); }, (flag, x) => [flag, ArrayOf(kind, x)]);
        yield return new Source("an element of a new array", [], il => { il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Newarr, kind); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelem_Ref); }, null);
        yield return new Source("an element of a list", [list], il => { il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Callvirt, list.GetProperty("Item")!.GetMethod!); }, (flag, x) => [flag, Activator.CreateInstance(list, ArrayOf(kind, x))]);
        FieldInfo field = old.GetField("Field", Any)!;
        yield return new Source("what Old.Field had", [old], il => Before(il, () => Get(il, field), () => { il.Emit(OpCodes.Ldarg_1); New(il, kind); il.Emit(OpCodes.Stfld, field); }), (flag, x) => [flag, SetOld(old, x)]);
        yield return new Source("what Old.Value had", [old], il => Before(il, () => Get(il, Getter(old, "Value")), () => { il.Emit(OpCodes.Ldarg_1); New(il, kind); il.Emit(OpCodes.Callvirt, old.GetProperty("Value", Any)!.SetMethod!); }), (flag, x) => [flag, SetOld(old, x)]);
        yield return new Source("what an array had", [kind.MakeArrayType()], il => Before(il, () => { il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelem_Ref); },
            () => { il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Ldc_I4_0); New(il, kind); il.Emit(OpCodes.Stelem_Ref); }), (flag, x) => [flag, ArrayOf(kind, x)]);
        foreach ((string name, MemberInfo member) in Members(old, "Field", "Value", "Get")) yield return new Source($"new Old().{name}", [], il => { il.Emit(OpCodes.Newobj, old.GetConstructor([])!); Load(il, member); }, null);

        // The object is read first, and then another one goes to its place.
        void Before(ILGenerator il, Action read, Action write)
        {
            LocalBuilder before = il.DeclareLocal(kind);
            read();
            il.Emit(OpCodes.Stloc, before);
            write();
            il.Emit(OpCodes.Ldloc, before);
        }

        static IEnumerable<(string, MemberInfo)> Members(Type type, params string[] names) => names.Select(n => (n, type.GetProperty(n, Any) is { } p ? p.GetMethod! : type.GetMember(n, Any)[0]));
    }

    private static Array ArrayOf(Type kind, object? x)
    {
        Array made = Array.CreateInstance(kind, 1);
        made.SetValue(x, 0);
        return made;
    }

    private static void Get(ILGenerator il, MemberInfo member)
    {
        if (member is MethodInfo && member.DeclaringType!.IsValueType) il.Emit(OpCodes.Ldarga_S, (byte)1);
        else il.Emit(OpCodes.Ldarg_1);
        Load(il, member);
    }

    private static void GetOfDefault(ILGenerator il, Type type, MemberInfo member)
    {
        LocalBuilder local = il.DeclareLocal(type);
        il.Emit(OpCodes.Ldloca, local);
        il.Emit(OpCodes.Initobj, type);
        if (member is MethodInfo) il.Emit(OpCodes.Ldloca, local);
        else il.Emit(OpCodes.Ldloc, local);
        Load(il, member);
    }

    private static void Load(ILGenerator il, MemberInfo member)
    {
        if (member is FieldInfo field) il.Emit(OpCodes.Ldfld, field);
        else il.Emit(member.DeclaringType!.IsValueType ? OpCodes.Call : OpCodes.Callvirt, (MethodInfo)member);
    }

    private static IEnumerable<Way> Ways(Type home, Type kind)
    {
        Type own = home.GetNestedType("New", Any)!;
        Type keeps = Of(home, "Keeps`1", kind), kept = Of(home, "Kept`1", kind), wrap = Of(home, "Wrap`1", kind), two = typeof(ValueTuple<,>).MakeGenericType(kind, typeof(int)), list = typeof(List<>).MakeGenericType(kind);

        yield return new Way("as it is", static _ => { });
        yield return new Way("through a variable", il => { LocalBuilder local = il.DeclareLocal(kind); il.Emit(OpCodes.Stloc, local); il.Emit(OpCodes.Ldloc, local); });
        foreach (string name in (string[])["Same", "OrNull", "Checked", "Instead", "Found", "FoundAs", "Cast"]) yield return new Way($"through {name}", il => Call(il, name));
        yield return new Way("through When", il => { Behind(il); Call(il, "When"); });
        yield return new Way("through Often", il => { LocalBuilder local = Keep(il); il.Emit(OpCodes.Ldc_I4_3); il.Emit(OpCodes.Ldloc, local); Call(il, "Often"); });
        yield return new Way("through Either", il => { LocalBuilder local = Keep(il); il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldloc, local); il.Emit(OpCodes.Ldloc, local); Call(il, "Either"); });
        yield return new Way("or a new one", il => Choose(il, l => Call(l, "Made")));
        yield return new Way("a new one, or it", il => { LocalBuilder local = Keep(il); Call(il, "Made"); Choose(il, l => l.Emit(OpCodes.Ldloc, local)); });
        foreach (string name in (string[])["MadeUnless", "MadeWhen"]) yield return new Way($"through {name}", il => { Behind(il); Call(il, name); });
        yield return new Way("through Either with a new one", il => { Behind(il); Call(il, "Made"); Call(il, "Either"); });
        yield return new Way("through Either behind a new one", il => { LocalBuilder local = Keep(il); il.Emit(OpCodes.Ldarg_0); Call(il, "Made"); il.Emit(OpCodes.Ldloc, local); Call(il, "Either"); });
        yield return new Way("or null", il => Choose(il, static l => l.Emit(OpCodes.Ldnull)));
        yield return new Way("in New.Sure", il => { il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]); Load(il, own.GetField("Sure", Any)!); });
        yield return new Way("in New.SureValue", il => { il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]); Load(il, Getter(own, "SureValue")); });
        yield return new Way("in New.Sure by Make", il => { Call(il, "Make"); Load(il, own.GetField("Sure", Any)!); });
        yield return new Way("in New.Sure by Make, given back", il => { Call(il, "Make"); Load(il, own.GetMethod("GetSure", Any)!); });
        yield return new Way("in New.Sure by Fill", il => Fill(il, "Fill", own.GetField("Sure", Any)!));
        yield return new Way("in New.Perhaps", il => Fill(il, "FillPerhaps", own.GetField("Perhaps", Any)!));
        yield return new Way("in New.Perhaps by MakePerhaps", il => { Call(il, "MakePerhaps"); Load(il, own.GetMethod("GetPerhaps", Any)!); });
        yield return new Way("what New.Sure had", il =>
        {
            LocalBuilder made = il.DeclareLocal(own), before = il.DeclareLocal(kind);
            il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]);
            il.Emit(OpCodes.Stloc, made);
            il.Emit(OpCodes.Ldloc, made);
            Load(il, own.GetField("Sure", Any)!);
            il.Emit(OpCodes.Stloc, before);
            il.Emit(OpCodes.Ldloc, made);
            New(il, kind);
            il.Emit(OpCodes.Stfld, own.GetField("Sure", Any)!);
            il.Emit(OpCodes.Ldloc, before);
        });
        yield return new Way("after it is in New.Sure", il => After(il, x =>
        {
            New(il, kind);
            il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]);
            il.Emit(OpCodes.Ldloc, x);
            il.Emit(OpCodes.Stfld, own.GetField("Sure", Any)!);
        }));
        yield return new Way("after it is in New.Perhaps", il => After(il, x =>
        {
            New(il, kind);
            il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]);
            il.Emit(OpCodes.Ldloc, x);
            il.Emit(OpCodes.Stfld, own.GetField("Perhaps", Any)!);
        }));
        yield return new Way("after it is in an object", il => After(il, x => { il.Emit(OpCodes.Ldloc, x); il.Emit(OpCodes.Newobj, keeps.GetConstructors()[0]); il.Emit(OpCodes.Pop); }));
        yield return new Way("after it is in a list", il => After(il, x =>
        {
            il.Emit(OpCodes.Newobj, list.GetConstructor([])!);
            il.Emit(OpCodes.Ldloc, x);
            il.Emit(OpCodes.Callvirt, list.GetMethod("Add")!);
        }));
        yield return new Way("in Keeps", il => { il.Emit(OpCodes.Newobj, keeps.GetConstructors()[0]); Load(il, keeps.GetField("Field")!); });
        yield return new Way("in Kept", il => { il.Emit(OpCodes.Newobj, kept.GetConstructors()[0]); Load(il, Getter(kept, "Value")); });
        yield return new Way("in Wrap", il => { il.Emit(OpCodes.Newobj, wrap.GetConstructors()[0]); LocalBuilder local = il.DeclareLocal(wrap); il.Emit(OpCodes.Stloc, local); il.Emit(OpCodes.Ldloca, local); Load(il, wrap.GetMethod("Get")!); });
        // One call that is reached on two ways: one delegate gives a new object or null, and the other one what it takes out of another object.
        foreach (bool isMadeFirst in (bool[])[true, false])
            yield return new Way($"by one of two delegates, {(isMadeFirst ? "a new one" : "this one")} first", il =>
            {
                Type holds = Of(home, "Holds`1", kind), gives = typeof(Func<,,>).MakeGenericType(typeof(bool), holds, kind);
                LocalBuilder local = il.DeclareLocal(holds), of = il.DeclareLocal(gives), beside = il.DeclareLocal(typeof(int[])), got = il.DeclareLocal(kind);
                Label other = il.DefineLabel(), end = il.DefineLabel();
                il.Emit(OpCodes.Newobj, holds.GetConstructors()[0]);
                il.Emit(OpCodes.Stloc, local);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Brfalse, other);
                Take(isMadeFirst);
                il.Emit(OpCodes.Br, end);
                il.MarkLabel(other);
                Take(!isMadeFirst);
                il.MarkLabel(end);
                il.Emit(OpCodes.Ldloc, of);
                il.Emit(OpCodes.Ldc_I4_1);
                il.Emit(OpCodes.Ldloc, local);
                il.Emit(OpCodes.Callvirt, gives.GetMethod("Invoke")!);
                il.Emit(OpCodes.Stloc, got);
                // The array keeps the two ways apart until here.
                Label none = il.DefineLabel();
                il.Emit(OpCodes.Ldloc, beside);
                il.Emit(OpCodes.Brfalse, none);
                il.Emit(OpCodes.Ldloc, beside);
                il.Emit(OpCodes.Ldlen);
                il.Emit(OpCodes.Pop);
                il.MarkLabel(none);
                il.Emit(OpCodes.Ldloc, got);

                void Take(bool isMade)
                {
                    if (isMade) il.Emit(OpCodes.Ldnull);
                    else
                    {
                        il.Emit(OpCodes.Ldc_I4_7);
                        il.Emit(OpCodes.Newarr, typeof(int));
                    }
                    il.Emit(OpCodes.Stloc, beside);
                    il.Emit(OpCodes.Ldnull);
                    il.Emit(OpCodes.Ldftn, home.GetMethod(isMade ? "MadeBeside" : "TakenOut", Any)!);
                    il.Emit(OpCodes.Newobj, gives.GetConstructors()[0]);
                    il.Emit(OpCodes.Stloc, of);
                }
            });

        // A place for the object: of a variable, of a parameter, or one that gets it.
        foreach (string name in (string[])["ReadRef", "ReadIn"])
            yield return new Way($"{name} of a variable", il => { LocalBuilder local = Keep(il); il.Emit(OpCodes.Ldloca, local); il.Emit(OpCodes.Call, Generic(name)); });
        yield return new Way("ReadOut to a variable", il => { LocalBuilder got = il.DeclareLocal(kind); il.Emit(OpCodes.Ldloca, got); il.Emit(OpCodes.Call, Generic("ReadOut")); il.Emit(OpCodes.Ldloc, got); });
        yield return new Way("PutRef into a variable", il =>
        {
            LocalBuilder local = Keep(il), got = il.DeclareLocal(kind);
            New(il, kind);
            il.Emit(OpCodes.Stloc, got);
            il.Emit(OpCodes.Ldloca, got);
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Call, Generic("PutRef"));
            il.Emit(OpCodes.Ldloc, got);
        });
        foreach (string name in (string[])["EchoRef", "EchoIn", "EchoOut", "EchoPut"]) yield return new Way($"through {name}", il => Call(il, name));

        // A struct or class that says the object is there, handed on as it is, in a second one, or by a choice or a loop.
        Type sheet = home.GetNestedType("Sheet", Any)!, folder = home.GetNestedType("Folder", Any)!, card = home.GetNestedType("Card", Any)!, drawer = home.GetNestedType("Drawer", Any)!, inCase = home.GetNestedType("Case", Any)!;
        foreach ((string name, Type type) in ((string, Type)[])[("Sheet", sheet), ("Card", card)])
        {
            yield return new Way($"in a {name}", il => { Construct(il, type); Load(il, type.GetField("Item", Any)!); });
            yield return new Way($"in a {name}, by Get", il => { Construct(il, type); OnIt(il, type, type.GetMethod("Get", Any)!); });
            yield return new Way($"in a {name}, through Same", il => { Construct(il, type); Call(il, "Same" + name); Load(il, type.GetField("Item", Any)!); });
            yield return new Way($"in a {name}, through Same twice", il => { Construct(il, type); Call(il, "Same" + name); Call(il, "Same" + name); OnIt(il, type, type.GetMethod("Get", Any)!); });
            yield return new Way($"in a {name}, through Either", il =>
            {
                Construct(il, type);
                LocalBuilder local = il.DeclareLocal(type);
                il.Emit(OpCodes.Stloc, local);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldloc, local);
                New(il, kind);
                Construct(il, type);
                Call(il, "Either" + name);
                Load(il, type.GetField("Item", Any)!);
            });
            yield return new Way($"in a {name}, through Often", il =>
            {
                Construct(il, type);
                LocalBuilder local = il.DeclareLocal(type);
                il.Emit(OpCodes.Stloc, local);
                il.Emit(OpCodes.Ldc_I4_2);
                il.Emit(OpCodes.Ldloc, local);
                Call(il, "Often" + name);
                Load(il, type.GetField("Item", Any)!);
            });
            yield return new Way($"in a {name}, ReadIn", il =>
            {
                Construct(il, type);
                LocalBuilder local = il.DeclareLocal(type);
                il.Emit(OpCodes.Stloc, local);
                il.Emit(OpCodes.Ldloca, local);
                il.Emit(OpCodes.Call, home.DeclaringType!.GetMethod("ReadIn", Any)!.MakeGenericMethod(type));
                Load(il, type.GetField("Item", Any)!);
            });
        }
        yield return new Way("in a Folder", il => { Construct(il, sheet); Construct(il, folder); Load(il, folder.GetField("Inner", Any)!); Load(il, sheet.GetField("Item", Any)!); });
        yield return new Way("in a Folder, by Get", il => { Construct(il, sheet); Construct(il, folder); OnIt(il, folder, folder.GetMethod("Get", Any)!); });
        yield return new Way("in a Folder, through Same", il => { Construct(il, sheet); Construct(il, folder); Call(il, "SameFolder"); Call(il, "OfFolder"); Load(il, sheet.GetField("Item", Any)!); });
        yield return new Way("in a Drawer", il => { Construct(il, card); Construct(il, drawer); Load(il, drawer.GetField("Inner", Any)!); Load(il, card.GetField("Item", Any)!); });
        yield return new Way("in a Drawer, by Same", il => { Construct(il, card); Construct(il, drawer); Load(il, drawer.GetMethod("Same", Any)!); Load(il, card.GetField("Item", Any)!); });
        yield return new Way("in a Drawer, through Same", il => { Construct(il, card); Construct(il, drawer); Call(il, "SameDrawer"); Call(il, "OfDrawer"); Load(il, card.GetMethod("Get", Any)!); });
        yield return new Way("in a Case", il => { Construct(il, sheet); Call(il, "InCase"); Load(il, inCase.GetField("Inner", Any)!); Load(il, sheet.GetField("Item", Any)!); });
        yield return new Way("in a Case, after a change", il =>
        {
            Construct(il, sheet);
            Call(il, "InCase");
            LocalBuilder local = il.DeclareLocal(inCase);
            il.Emit(OpCodes.Stloc, local);
            il.Emit(OpCodes.Ldloc, local);
            Call(il, "Number");
            il.Emit(OpCodes.Ldloc, local);
            Load(il, inCase.GetField("Inner", Any)!);
            Load(il, sheet.GetField("Item", Any)!);
        });
        yield return new Way("in a Sheet of an array", il => { InArray(il, sheet); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelem, sheet); Load(il, sheet.GetField("Item", Any)!); });
        yield return new Way("in the first Sheet of an array", il => { InArray(il, sheet); Call(il, "FirstSheet"); Load(il, sheet.GetField("Item", Any)!); });
        yield return new Way("in a Card of an array", il => { InArray(il, card); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelem_Ref); Load(il, card.GetField("Item", Any)!); });
        yield return new Way("in a tuple with a Sheet", il => { Construct(il, sheet); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Newobj, typeof(ValueTuple<,>).MakeGenericType(sheet, typeof(int)).GetConstructors()[0]); Call(il, "OfTwoSheets"); Load(il, sheet.GetField("Item", Any)!); });
        yield return new Way("in a Sheet?", il =>
        {
            Type perhaps = typeof(Nullable<>).MakeGenericType(sheet);
            Construct(il, sheet);
            il.Emit(OpCodes.Newobj, perhaps.GetConstructors()[0]);
            OnIt(il, perhaps, Getter(perhaps, "Value"));
            Load(il, sheet.GetField("Item", Any)!);
        });
        Type note = home.GetNestedType("Note", Any)!, derived = home.GetNestedType("Derived", Any)!;
        yield return new Way("in a Note", il => { il.Emit(OpCodes.Ldc_I4_1); Construct(il, note); Load(il, Getter(note, "Item")); });
        yield return new Way("in a Note, after with", il => { il.Emit(OpCodes.Ldc_I4_1); Construct(il, note); Call(il, "Renumbered"); Call(il, "OfNote"); });
        yield return new Way("in a base class", il => { il.Emit(OpCodes.Ldc_I4_1); Construct(il, derived); Call(il, "OfBase"); });
        yield return new Way("in a base class, by AsBase", il => { il.Emit(OpCodes.Ldc_I4_1); Construct(il, derived); Call(il, "AsBase"); Load(il, derived.BaseType!.GetField("Item", Any)!); });
        foreach (string name in (string[])["LastOf", "Swapped", "LastInSheet", "LastInCase", "LastNote"])
            yield return new Way($"through {name}", il => { LocalBuilder local = Keep(il); il.Emit(OpCodes.Ldc_I4_3); il.Emit(OpCodes.Ldloc, local); Call(il, name); });
        yield return new Way("in a tuple", il => { il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Newobj, two.GetConstructors()[0]); Call(il, "OfTwo"); });
        yield return new Way("in a new array", il => { Array(il); il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ldelem_Ref); });
        yield return new Way("in a new array, the first", il => { Array(il); Call(il, "First"); });

        void Call(ILGenerator il, string name) => il.Emit(OpCodes.Call, home.GetMethod(name, Any)!);

        MethodInfo Generic(string name) => home.DeclaringType!.GetMethod(name, Any)!.MakeGenericMethod(kind);

        static void Construct(ILGenerator il, Type type) => il.Emit(OpCodes.Newobj, type.GetConstructors(Any)[0]);

        // A method of a struct is called on its place.
        static void OnIt(ILGenerator il, Type type, MethodInfo method)
        {
            if (type.IsValueType)
            {
                LocalBuilder local = il.DeclareLocal(type);
                il.Emit(OpCodes.Stloc, local);
                il.Emit(OpCodes.Ldloca, local);
            }
            Load(il, method);
        }

        void After(ILGenerator il, Action<LocalBuilder> put)
        {
            LocalBuilder local = Keep(il);
            put(local);
            il.Emit(OpCodes.Ldloc, local);
        }

        LocalBuilder Keep(ILGenerator il)
        {
            LocalBuilder local = il.DeclareLocal(kind);
            il.Emit(OpCodes.Stloc, local);
            return local;
        }

        // The flag goes below what is on the stack.
        void Behind(ILGenerator il)
        {
            LocalBuilder local = Keep(il);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldloc, local);
        }

        void Choose(ILGenerator il, Action<ILGenerator> other)
        {
            LocalBuilder local = Keep(il);
            Label no = il.DefineLabel(), end = il.DefineLabel();
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Brfalse, no);
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Br, end);
            il.MarkLabel(no);
            other(il);
            il.MarkLabel(end);
        }

        void Fill(ILGenerator il, string name, FieldInfo field)
        {
            LocalBuilder local = Keep(il), made = il.DeclareLocal(own);
            New(il, kind);
            il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]);
            il.Emit(OpCodes.Stloc, made);
            il.Emit(OpCodes.Ldloc, made);
            il.Emit(OpCodes.Ldloc, local);
            Call(il, name);
            il.Emit(OpCodes.Ldloc, made);
            Load(il, field);
        }

        static void InArray(ILGenerator il, Type type)
        {
            Construct(il, type);
            LocalBuilder local = il.DeclareLocal(type);
            il.Emit(OpCodes.Stloc, local);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Newarr, type);
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Stelem, type);
        }

        void Array(ILGenerator il)
        {
            LocalBuilder local = Keep(il);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Newarr, kind);
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Stelem_Ref);
        }
    }

    private static void New(ILGenerator il, Type kind)
    {
        ConstructorInfo? constructor = kind.IsArray ? null : kind.GetConstructors()[0];
        if (constructor?.GetParameters().Length != 0) il.Emit(OpCodes.Ldc_I4_5);
        if (constructor is null) il.Emit(OpCodes.Newarr, typeof(int));
        else il.Emit(OpCodes.Newobj, constructor);
    }

    private static IEnumerable<Way> Questions(Type home, Type kind)
    {
        yield return new Way("== null", static il => { il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Ceq); });
        yield return new Way("null ==", il => { LocalBuilder local = il.DeclareLocal(kind); il.Emit(OpCodes.Stloc, local); il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Ldloc, local); il.Emit(OpCodes.Ceq); });
        yield return new Way("is there", static il => { il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Cgt_Un); });
        yield return new Way("if", static il =>
        {
            Label yes = il.DefineLabel(), end = il.DefineLabel();
            il.Emit(OpCodes.Brtrue, yes);
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Br, end);
            il.MarkLabel(yes);
            il.Emit(OpCodes.Ldc_I4_0);
            il.MarkLabel(end);
        });
        yield return new Way("?? new", il =>
        {
            Label there = il.DefineLabel();
            il.Emit(OpCodes.Dup);
            il.Emit(OpCodes.Brtrue, there);
            il.Emit(OpCodes.Pop);
            New(il, kind);
            il.MarkLabel(there);
            il.Emit(OpCodes.Call, home.GetMethod("NumberOf", Any)!);
        });
        foreach (string name in (string[])["IsNull", "IsNullOr", "NumberOf", "NumberOr", "Ask", "Need", "IsKind", "NullOrKind", "NumberOfKind", "NumberByCast"]) yield return new Way($"by {name}", il => il.Emit(OpCodes.Call, home.GetMethod(name, Any)!));
        foreach (string name in (string[])["AnyNull", "CountNull", "AllThere"])
            yield return new Way($"by {name}", il =>
            {
                LocalBuilder local = il.DeclareLocal(kind);
                il.Emit(OpCodes.Stloc, local);
                il.Emit(OpCodes.Ldc_I4_1);
                il.Emit(OpCodes.Newarr, kind);
                il.Emit(OpCodes.Dup);
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ldloc, local);
                il.Emit(OpCodes.Stelem_Ref);
                il.Emit(OpCodes.Call, home.GetMethod(name, Any)!);
            });
        Type own = home.GetNestedType("New", Any)!;
        yield return new Way("by SureIsNull", il => { il.Emit(OpCodes.Newobj, own.GetConstructors(Any)[0]); il.Emit(OpCodes.Call, home.GetMethod("SureIsNull", Any)!); });
        yield return new Way("by PerhapsIsNull", il => { il.Emit(OpCodes.Call, home.GetMethod("MakePerhaps", Any)!); il.Emit(OpCodes.Call, home.GetMethod("PerhapsIsNull", Any)!); });
        if (kind.GetMethod("op_Equality", Any) is { } equality) yield return new Way("== null of a record", il => { il.Emit(OpCodes.Ldnull); il.Emit(OpCodes.Call, equality); });
    }
}
