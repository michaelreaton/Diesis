// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.Loader;
using System.Security.Cryptography;
using System.Text;
using Diesis.Proving.Tests;

namespace Diesis.Proving.Agreement;

/// <summary>Runs the methods of one assembly beside their models.</summary>
/// <param name="path">The assembly.</param>
/// <param name="report">The file for what is found.</param>
/// <param name="inputs">How many inputs a method gets. A quarter as many more have any values at all.</param>
/// <param name="only">A part of the name of the only methods to run, or null for all.</param>
/// <param name="instead">Gives another method to run in place of one, so that a test can see which differences are found.</param>
internal sealed class LibraryCheck(string path, string report, int inputs, string? only = null, Func<MethodBase, MethodBase>? instead = null)
{
    /// <summary>Whether each call is told before it is made. That shows with what a method has ended the process.</summary>
    public bool TellsCalls { get; init; }

    /// <summary>A model that needs more steps than this has no end here, and the method does not run on that input: nothing is decided by the clock.</summary>
    private const long MaxSteps = 200_000;

    /// <summary>The same for a model that writes more elements of arrays in all, or has a longer array. One can be as long as a number that the method is given.</summary>
    private const long MaxElements = 4_000_000, LongestArray = 3000;

    /// <summary>An object with more numbers and texts in it, counted through all its fields, is not made.</summary>
    private const int MostLeaves = 2000;

    /// <summary>There is a model, and the method cannot be run. The message says why.</summary>
    private sealed class NotRunnable(string why) : Exception(why);

    /// <summary>The libraries of an assembly are beside it. What .NET has itself comes from the .NET that runs here, whose code the models are made of.</summary>
    private sealed class Libraries(string folder) : AssemblyLoadContext("checked")
    {
        protected override Assembly? Load(AssemblyName name) => Find(folder, name.Name!) is { } found && Path.GetDirectoryName(found) != Dotnet ? LoadFromAssemblyPath(found) : null;
    }

    private static readonly string Dotnet = Path.GetDirectoryName(typeof(object).Assembly.Location)!;

    /// <summary>Where an assembly is, for the models and for the runs alike. A library may have a copy of one that .NET has itself, of another version.</summary>
    private static string? Find(string folder, string name)
        => ((string[])[Dotnet, folder]).Select(f => Path.Combine(f, name + ".dll")).FirstOrDefault(File.Exists);

    /// <summary>After so much work the process ends between two methods, and the next one goes on. A single method that never ends is ended from outside then, and no other one with it.</summary>
    private static readonly TimeSpan MostWork = TimeSpan.FromMinutes(10);

    /// <returns>Whether all methods of the part are done.</returns>
    public bool Run(int part, int parts)
    {
        TimeSpan begun = Environment.CpuUsage.TotalTime;
        using var library = new CodeLibrary(name => Find(Path.GetDirectoryName(path)!, name));
        CodeAssembly assembly = library.Open(path);
        // The core library is there already, and there is only one.
        Assembly loaded = assembly.Name == typeof(object).Assembly.GetName().Name ? typeof(object).Assembly : new Libraries(Path.GetDirectoryName(path)!).LoadFromAssemblyPath(path);
        Dictionary<string, CilMethod> methods = Report.Named(assembly.Metadata.TypeDefinitions.Where((_, i) => i % parts == part)
            .SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.FollowsFromOtherCode));
        using var found = new Report(report, Subject(path, inputs, null, part, parts), methods.Keys);
        foreach ((string name, CilMethod method) in methods)
        {
            if (found.IsDone(name) || (only is not null && !name.Contains(only, StringComparison.Ordinal))) continue;
            found.Begin(name);
            (Outcome outcome, int runs, int shared, string about) = Check(assembly, loaded, method);
            found.End(name, outcome, runs, shared, about);
            if (Environment.CpuUsage.TotalTime - begun > MostWork) return false;
        }
        return true;
    }

    /// <summary>What the answers depend on, behind the word of the program that gives them, <c>check</c> or <c>count</c>: a hash of the assembly and the libraries beside it, of this program, its .NET, and how many inputs there are. And which part of the types it is, because the answers of two parts in one report would be counted twice.</summary>
    /// <param name="path">The assembly.</param>
    /// <param name="inputs">How many inputs each method gets.</param>
    /// <param name="framework">The folder with the libraries of .NET, when they are not those of the .NET that runs this. Only a count has one.</param>
    /// <param name="part">Which part of the types.</param>
    /// <param name="parts">Of how many.</param>
    internal static string Subject(string path, int inputs, string? framework = null, int part = 0, int parts = 1)
    {
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        foreach (Type of in (Type[])[typeof(LibraryCheck), typeof(CompiledCodeSupport), typeof(object)]) hash.AppendData(of.Module.ModuleVersionId.ToByteArray());
        foreach (Guid build in SecondOpinions.Builds().Values) hash.AppendData(build.ToByteArray());
        hash.AppendData(BitConverter.GetBytes(inputs));
        static IEnumerable<string> In(string folder) => Directory.EnumerateFiles(folder).Where(static f => Path.GetExtension(f) is ".dll" or ".so" or ".dylib").Order(StringComparer.Ordinal);
        foreach (string file in In(Path.GetDirectoryName(path)!).Prepend(path).Concat(framework is null ? [] : In(framework)))
        {
            hash.AppendData(SHA256.HashData(Encoding.UTF8.GetBytes(Path.GetFileName(file))));
            using FileStream open = File.OpenRead(file);
            hash.AppendData(SHA256.HashData(open));
        }
        return string.Create(CultureInfo.InvariantCulture, $"{(framework is null ? "check" : "count")}\t{Convert.ToHexStringLower(hash.GetHashAndReset())} {part} {parts}");
    }

    private (Outcome Outcome, int Runs, int Shared, string About) Check(CodeAssembly assembly, Assembly loaded, CilMethod method)
    {
        var models = new CodeModels();
        MethodModel model;
        try
        {
            models.AddWithCondition(method);
            model = CodeModels.ModelOf(method);
        }
        catch (NotModeledException refused)
        {
            return (Outcome.Refused, 0, 0, refused.Construct);
        }
        catch (Exception problem)
        {
            return (Outcome.Broken, 0, 0, $"{problem.GetType().Name}: {problem.Message}");
        }
        int runs = 0, shared = 0;
        try
        {
            string? different = Compare(assembly, loaded, models, model, ref runs, ref shared);
            if (different is not null) return (Outcome.Different, runs, shared, different);
            return runs > 0 ? (Outcome.Same, runs, shared, "") : (Outcome.NotRun, 0, 0, "no input was possible");
        }
        catch (CompiledCodeSupport.NullLeft what)
        {
            return (Outcome.Different, runs, shared, what.Message);
        }
        catch (NotRunnable why)
        {
            return (runs > 0 ? Outcome.Same : Outcome.NotRun, runs, shared, why.Message);
        }
        catch (Exception problem)
        {
            // Something in the check itself, and no answer about the method.
            StackFrame? at = new StackTrace(problem).GetFrames().FirstOrDefault(static f => f.GetMethod()?.DeclaringType?.Assembly == typeof(LibraryCheck).Assembly);
            string said = $"{problem.GetType().Name} in {at?.GetMethod()?.Name}: {problem.Message}";
            // A model that cannot be followed is a fault of ours, also when an earlier input went well.
            if (new StackTrace(problem).GetFrames().Any(static f => f.GetMethod()?.DeclaringType is { } type && (type == typeof(ModelRunner) || type.DeclaringType == typeof(ModelRunner)))) return (Outcome.Broken, runs, shared, said);
            return (runs > 0 ? Outcome.Same : Outcome.NotRun, runs, shared, said);
        }
    }

    /// <summary>Whether a library is one of .NET's own. No program gets a reference to a private field of these.</summary>
    private static bool IsOfNet(Assembly library) => Path.GetDirectoryName(library.Location) == Path.GetDirectoryName(typeof(object).Assembly.Location);

    private static MethodBase CompiledOf(Assembly loaded, MethodModel model)
    {
        MethodBase compiled;
        try
        {
            compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (ParameterInfo parameter in compiled.GetParameters()) _ = parameter.ParameterType;
        }
        catch (Exception problem) when (problem is FileNotFoundException or FileLoadException or TypeLoadException)
        {
            throw new NotRunnable("a library that it needs is not there: " + problem.Message);
        }
        if (compiled.ContainsGenericParameters || compiled.DeclaringType!.ContainsGenericParameters) throw new NotRunnable("a type parameter stands for no type");
        if (compiled.GetParameters().Select(static p => p.ParameterType).Any(static p => p.IsByRefLike && !SameObjects.IsSpan(p)) || (!compiled.IsStatic && compiled.DeclaringType.IsByRefLike)) throw new NotRunnable("a struct that is only on the stack");
        if (compiled is MethodInfo { ReturnType: { IsByRefLike: true } or { IsByRef: true } or { IsPointer: true } }) throw new NotRunnable("the result is a reference to a place");
        if (compiled.GetParameters().Any(static p => p.ParameterType.IsPointer)) throw new NotRunnable("a parameter is a pointer");
        return compiled;
    }

    private string? Compare(CodeAssembly assembly, Assembly loaded, CodeModels models, MethodModel model, ref int runs, ref int shared)
    {
        MethodBase compiled = CompiledOf(loaded, model);
        if (instead is not null) compiled = instead(compiled);
        int leaves = CompiledCodeSupport.LeavesOf(model, compiled).Count;
        if (leaves > MostLeaves) throw new NotRunnable("too many numbers and texts in what it is given");
        var runner = new ModelRunner(models);
        var random = new Random(1);
        // A model with the condition of two different places is silent about a call where they are one.
        bool mayShare = model.Apart.Count == 0;
        var sharing = new SameObjects(random, f => HomeOf(f) is { } home ? CompiledCodeSupport.MayBeWrittenByReference(home, (FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken)) : !f.IsInitOnly && (f.IsPublic || !IsOfNet(f.Module.Assembly)),
            f => HandleOf(f) is { } field && assembly.OwnFields.IsOwn(field))
        {
            RunsAnyway = true,
            OnlyOfTheVeryType = model.ExactClasses.Count > 0,
        };
        int skipped = 0;
        foreach (object?[] input in CompiledCodeSupport.InputsFor(model, compiled, random, inputs))
        {
            foreach (bool shares in mayShare ? (bool[])[false, true] : [false])
            {
                sharing.Shares = shares;
                ModelEnd? end = null;
                UnseenWrites? before = null;
                string? changed = null;
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => changed ??= place, sharing, mayRun: (objects, values) =>
                {
                    if (shares && !sharing.HasShared) return false;
                    try
                    {
                        if (TellsCalls) Console.Error.WriteLine($"next ({string.Join(", ", values.Select(static v => ModelRunner.Text(ModelRunner.OfConstant(v))))})");
                        end = runner.Follow(model, [.. values.Select(ModelRunner.OfConstant)], MaxSteps, MaxElements, LongestArray);
                    }
                    catch (OutOfMemoryException)
                    {
                        return false;
                    }
                    before = new UnseenWrites(objects, model.Written, [.. model.WrittenPlaces.Select(static w => w.Parameter)]);
                    if (TellsCalls) Console.Error.WriteLine($"{leaves} values");
                    if (TellsCalls) Console.Error.WriteLine($"({string.Join(", ", values.Select(static v => ModelRunner.Text(ModelRunner.OfConstant(v))))}){(shares ? " with one object in two places" : "")}: the model ends with {end.Exception ?? ModelRunner.Text(end.Result)}");
                    return end.Ended;
                });
                if (end is null or { Ended: false })
                {
                    if (!shares && ++skipped == 200 && runs == 0) throw new NotRunnable("the model does not end within the steps");
                    continue;
                }
                if (exception is "System.OutOfMemoryException" or "System.InsufficientExecutionStackException") continue;
                string call = $"on ({string.Join(", ", given.Select(static g => ModelRunner.Text(ModelRunner.OfConstant(g))))}){(shares ? " with one object in two places" : "")}";
                if (call.Length > 600) call = call[..600] + "...";
                if (exception is "System.IO.FileNotFoundException" or "System.IO.FileLoadException" && end.Exception != exception) throw new NotRunnable("a library that it needs is not there");
                if (end.Exception != exception) return $"{call}: the model {(end.Exception is null ? "gives " + ModelRunner.Text(end.Result) : "throws " + end.Exception)}, the method {(exception is null ? "ends" : "throws " + exception)}";
                if (exception is not null)
                {
                    // What was changed before is not looked at: a model says nothing about it, and no model catches the exception of a call.
                    runs++;
                    if (shares) shared++;
                    continue;
                }
                if (changed is not null) return $"{call}: the method changes {changed}, and the model does not say so";
                if (before!.Find() is { } place) return $"{call}: the method writes to {place}, and the model does not say so";
                if (shares && sharing.FieldIsAlso(model) is { } two) return $"{call}: one object is left in {two}, and the model does not say so";
                if (sharing.ResultIsAlso is { } also && !model.GivesOwn && !model.GivesPart) return $"{call}: the result is also in {also}, and the model does not say so";
                object? there = result is null ? null : ModelRunner.OfConstant(result);
                string wanted = ModelRunner.Text(end.Result), got = ModelRunner.Text(there);
                if (wanted != got && !ModelRunner.AreSameByKeys(end.Result, there, model.Result)) return $"{call}: the model gives {wanted}, the method {got}";
                runs++;
                if (shares) shared++;
            }
        }
        return null;

        // The file of another library that the model needed has been read, too.
        CodeAssembly? HomeOf(FieldInfo field) => field.Module.Assembly == loaded ? assembly : assembly.Library.All.FirstOrDefault(a => a.ModuleId == field.Module.ModuleVersionId);

        FieldDefinitionHandle? HandleOf(FieldInfo field) => field.Module.Assembly == loaded ? (FieldDefinitionHandle)MetadataTokens.EntityHandle(field.MetadataToken) : null;
    }
}
