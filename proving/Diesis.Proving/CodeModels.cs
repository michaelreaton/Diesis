// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Proving;

/// <summary>The models of some methods and of every method they call, each after those it needs.</summary>
internal sealed class CodeModels
{
    /// <summary>The Lean file that every model rests on.</summary>
    public const string LibraryModule = "Dotnet";

    private readonly HashSet<CilMethod> _added = [];
    private readonly Dictionary<ModelRecord, LeanStructure> _structures = [];
    private readonly HashSet<string> _structureNames = [];
    private readonly Dictionary<string, CilMethod> _names = [];
    private readonly Dictionary<string, (CodeAssembly, TypeDefinitionHandle)> _exceptions = [];
    private readonly List<LeanDefinition> _definitions = [];
    private readonly List<(MethodModel Model, string Name)> _methods = [];

    public IReadOnlyList<LeanDefinition> Definitions => _definitions;

    /// <summary>The structures that the definitions need, each after those it needs.</summary>
    public IReadOnlyCollection<LeanStructure> Structures => _structures.Values;

    /// <summary>What these structures were made of.</summary>
    public IEnumerable<ModelRecord> Types => _structures.Keys;

    /// <summary>The assembly with the code that a name of a model stands for, or null when there is none.</summary>
    public CodeAssembly? SourceOf(string name)
        => _names.TryGetValue(name, out CilMethod? method) ? method.Assembly
            : _structures.Keys.FirstOrDefault(r => r.Name == name)?.Definition?.Assembly ?? _methods.FirstOrDefault(m => LeanNames.IsPartOf(name, m.Name)).Model?.Method.Assembly;

    /// <summary>The methods in the order of their definitions, each with the name of its model.</summary>
    public IReadOnlyList<(MethodModel Model, string Name)> Methods => _methods;

    /// <summary>Adds the model of a method, and of what it calls.</summary>
    /// <exception cref="NotModeledException">There is something in the method, or in one that it calls, that has no exact model.</exception>
    public string Add(CilMethod method)
    {
        // A person may think of any call. In a method that is only called by others here, the calls are known.
        MethodModel model = ModelOf(method);
        if (model.HasConditions) throw new NotModeledException(MethodTranslator.WhyNotForAll(model), method.Display);
        return AddWithCallees(method);
    }

    /// <summary>
    /// The same, and also for a method that has a model only when what it is given are different places, or objects whose properties give the same each time. What a person may speak about is then a second definition, which asks for that.
    /// </summary>
    /// <returns>The name for a statement.</returns>
    /// <exception cref="NotModeledException">There is something in the method, or in one that it calls, that has no exact model.</exception>
    public string AddWithCondition(CilMethod method)
    {
        string name = AddWithCallees(method);
        MethodModel model = ModelOf(method);
        if (!model.HasConditions) return name;
        string asking = name + LeanNames.When;
        if (_names.TryAdd(asking, method)) _definitions.Add(ModelWriter.WithCondition(model, _definitions.First(d => d.Name == name)));
        else if (!_names[asking].Equals(method)) throw new NotModeledException("two methods with one name in Lean", method.Display);
        return asking;
    }

    /// <summary>Adds the model of a method that the added ones may call, with what it calls. It may be right for these calls only, so nothing may be said about it alone.</summary>
    internal string AddWithCallees(CilMethod method)
    {
        string name = LeanNames.Of(method);
        MethodModel model = ModelOf(method);
        if (!_added.Add(method)) return name;
        bool isWritten = false;
        try
        {
            Write(method, name, model);
            isWritten = true;
        }
        finally
        {
            // Whoever asks once more is refused once more.
            if (!isWritten) _added.Remove(method);
        }
        return name;
    }

    private void Write(CilMethod method, string name, MethodModel model)
    {
        if (Gives(model, ModelTypeKind.Opaque)) throw new NotModeledException("a text that is not known", method.Display);
        if (Gives(model, ModelTypeKind.Exception)) throw new NotModeledException("an exception that is given back", method.Display);
        // A model has nothing but the name of an exception, and two libraries can each have a type with that name.
        foreach ((string exception, (CodeAssembly, TypeDefinitionHandle) type) in model.ExceptionTypes ?? new Dictionary<string, (CodeAssembly, TypeDefinitionHandle)>())
            if (!_exceptions.TryAdd(exception, type) && _exceptions[exception] != type) throw new NotModeledException("an exception with the name of another", method.Display);
        foreach (CilMethod callee in Callees(model.Root)) AddWithCallees(callee);
        if (!_names.TryAdd(name, method)) throw new NotModeledException("two methods with one name in Lean", method.Display);
        foreach (ModelValue parameter in model.Parameters) Add(parameter.Type);
        Add(model.Result);
        foreach (ModelValue constant in ConstantsIn(model.Root)) Add(constant);
        IReadOnlyList<LeanDefinition> written = ModelWriter.Write(model);
        AddOwnRecords(model.Root, written);
        _definitions.AddRange(written);
        _methods.Add((model, name));
    }

    // ---- one memory -----------------------------------------------------------------------

    /// <summary>Adds the model of a method that works in one memory with everything else, and of what it calls.</summary>
    /// <returns>The name for a statement.</returns>
    /// <exception cref="NotModeledException">There is something in the method, or in one that it calls, that has no exact model.</exception>
    public string AddInMemory(CilMethod method)
    {
        method = Closest(method);
        // Those that others call come first.
        foreach (IReadOnlyList<CilMethod> together in InMemoryWithCallees(method))
        {
            MethodModel[] models = [.. together.Select(InMemoryOf)];
            // Of a group, all or none is there.
            if (_addedInMemory.Contains(together[0])) continue;
            if (models.FirstOrDefault(m => _names.ContainsKey(m.Name)) is { } second)
                throw new NotModeledException("two methods with one name in Lean", second.Method.Display + (_names[second.Name] is { } first ? $" and {first.Display} of {first.Assembly.Name}" : ""));
            foreach (MethodModel model in models)
            {
                _addedInMemory.Add(model.Method);
                _names.Add(model.Name, model.Method);
            }
            if (models.Length == 1)
            {
                _definitions.AddRange(ModelWriter.Write(models[0]));
                _methods.Add((models[0], models[0].Name));
                continue;
            }
            var group = new MethodGroup(models);
            _structures.Add(group.Record, new LeanStructure(group.Record));
            foreach ((MethodModel? model, LeanDefinition definition) in group.Write())
            {
                _definitions.Add(definition);
                if (model is not null) _methods.Add((model, model.Name));
            }
        }
        MethodModel asked = WithConditionsOf(InMemoryOf(method));
        if (!asked.HasConditions) return asked.Name;
        string asking = asked.Name + LeanNames.When;
        if (_names.TryAdd(asking, method)) _definitions.Add(ModelWriter.WithCondition(asked, _definitions.First(d => d.Name == asked.Name)));
        return asking;
    }

    /// <summary>A model with all that a statement about it has to ask for. With one memory, that is also what the methods that it calls ask for.</summary>
    public static MethodModel WithConditionsOf(MethodModel model)
    {
        if (!model.IsInMemory) return model;
        MethodModel[] all = [.. InMemoryWithCallees(model.Method).SelectMany(static g => g).Select(InMemoryOf)];
        return model with
        {
            // A method for objects of one class that has no model can start a thread, as any other of which nobody knows what it does.
            IsForOneThread = all.Any(static m => m.IsForOneThread || InMemoryCallsOf(m).Any(static c => c is { IsForOneClass: true, Unknown: not null })),
            RentsArrays = all.Any(static m => m.RentsArrays),
            PassesStructs = all.Any(static m => m.PassesStructs),
            KeepsOperands = all.Any(static m => m.KeepsOperands),
            HasLongVectors = all.Any(static m => m.HasLongVectors),
            AsksCulture = all.Any(static m => m.AsksCulture),
            AsksForInterfaces = all.Any(static m => m.AsksForInterfaces),
            ShowsAddresses = all.Any(static m => m.ShowsAddresses || InMemoryCallsOf(m).Any(static c => c.EndsAddresses)),
            StartedTypes = StartedTypesOf(model.Method),
        };
    }

    /// <summary>The types of which a method and all that it calls ask that their static constructors have ended.</summary>
    public static IReadOnlyCollection<string> StartedTypesOf(CilMethod method)
    {
        var started = new SortedSet<string>(InMemoryWithCallees(method).SelectMany(static g => g).SelectMany(static m => InMemoryOf(m).StartedTypes), StringComparer.Ordinal);
        // Who is called by a static constructor finds it running, and .NET does not run it again. That of `Box<T>` can also need `Box<List<T>>`, which is another type with the same text here. So nothing is taken away then.
        if (method.IsStaticConstructor) started.Remove(MemoryCode.TypeOf(method).Text);
        return started;
    }

    private readonly HashSet<CilMethod> _addedInMemory = [];

    /// <summary>The model of a method with one memory, without a place for it in a file. The methods that it calls may have none.</summary>
    /// <exception cref="NotModeledException">There is something in the method that has no exact model.</exception>
    public static MethodModel InMemoryOf(CilMethod method)
    {
        Dictionary<CilMethod, (MethodModel? Model, NotModeledException? Refusal)> known = method.Assembly.Library.ModelsInMemory;
        if (!known.TryGetValue(method, out (MethodModel? Model, NotModeledException? Refusal) found))
        {
            try
            {
                // Without a name in Lean, there is no model either.
                _ = LeanNames.Of(method);
                found = (MemoryTranslator.Translate(method), null);
            }
            catch (NotModeledException problem)
            {
                found = (null, problem.Method is null ? new NotModeledException(problem.Construct, method.Display) : problem);
            }
            catch (BadImageFormatException)
            {
                found = (null, new NotModeledException("code that cannot be read", method.Display));
            }
            known.Add(method, found);
        }
        return found.Model ?? throw found.Refusal!;
    }

    /// <summary>How often it is looked whether there is more to ask for. The first time all is found but for what stands in other models only then, as a short method that is put into one.</summary>
    private const int MostRounds = 3;

    /// <summary>
    /// The method with a model that says as much as can be known. What it makes itself can come to the calls of a method that it calls, as a comparer that it hands to a list. Then that one asks for its class, in a model for this use.
    /// </summary>
    public static CilMethod Closest(CilMethod method)
    {
        if (method.Arrivals is not null) return method;
        Dictionary<CilMethod, CilMethod> known = method.Assembly.Library.Closest;
        if (known.TryGetValue(method, out CilMethod? closest)) return closest;
        closest = method;
        // Some have no model when they ask for more, as they become too long.
        var tooLong = new HashSet<CilMethod>();
        var all = new Dictionary<Arrivals.Call, Arrivals.Comers>();
        for (int round = 0; round < MostRounds && WhyNotInMemory(method) is null; round++)
        {
            foreach ((Arrivals.Call at, Arrivals.Comers its) in WhoDecides.ArrivingIn(closest))
                if (!tooLong.Contains(at.Method)) all[at] = all.TryGetValue(at, out Arrivals.Comers? before) ? before.Or(its) : its;
            CilMethod next = Arrivals.For(method, all);
            while (WithoutModel(next) is { Count: > 0 } refused)
            {
                tooLong.UnionWith(refused.Select(static m => m.With(null)));
                foreach (Arrivals.Call at in all.Keys.Where(a => tooLong.Contains(a.Method)).ToArray()) all.Remove(at);
                next = Arrivals.For(method, all);
            }
            if (next.Equals(closest)) break;
            closest = next;
        }
        known.Add(method, closest);
        return closest;
    }

    /// <summary>Of a method and all that it calls, those that have no model for this use, but one without it.</summary>
    private static List<CilMethod> WithoutModel(CilMethod method)
    {
        var found = new List<CilMethod>();
        var seen = new HashSet<CilMethod> { method };
        var open = new Stack<CilMethod>([method]);
        while (open.TryPop(out CilMethod? next))
        {
            try
            {
                foreach (MemoryCallStep call in InMemoryCallsOf(InMemoryOf(next))) if (!call.Method.Equals(next) && call is { IsRest: false, IsByAddress: false } && call.Method.Arrivals is not null && seen.Add(call.Method)) open.Push(call.Method);
            }
            catch (NotModeledException) when (next.Arrivals is not null && ModelsWithout(next))
            {
                found.Add(next);
            }
            catch (NotModeledException)
            {
                // It has none without this either.
            }
        }
        return found;

        static bool ModelsWithout(CilMethod one)
        {
            try
            {
                return InMemoryOf(one.With(null)) is not null;
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
    }

    /// <summary>The methods that a model calls, and whether each runs only for objects of one class.</summary>
    public static IReadOnlyList<MemoryCallStep> InMemoryCallsOf(MethodModel model)
        => s_callsInMemory.GetValue(model.Root, static root => [.. MethodTranslator.EveryPlace(root).Select(static p => p.Step).OfType<MemoryCallStep>()]);

    /// <summary>These by the first place of the model. No step of a finished model moves.</summary>
    private static readonly ConditionalWeakTable<StepPlace, MemoryCallStep[]> s_callsInMemory = [];

    /// <summary>
    /// Why a method has no model with one memory: the refusal in it, or in one that it calls. What it calls only for objects of one class does not count: nobody knows then what the call does for these.
    /// </summary>
    /// <returns>Null when it has one.</returns>
    public static NotModeledException? WhyNotInMemory(CilMethod method)
    {
        Dictionary<CilMethod, NotModeledException?> known = method.Assembly.Library.RefusedInMemory;
        if (known.TryGetValue(method, out NotModeledException? before)) return before;
        var refused = new Queue<CilMethod>();
        var why = new Dictionary<CilMethod, NotModeledException?>();
        var callers = new Dictionary<CilMethod, List<CilMethod>>();
        var open = new Stack<CilMethod>([method]);
        why.Add(method, null);
        while (open.TryPop(out CilMethod? next))
        {
            try
            {
                foreach (MemoryCallStep call in InMemoryCallsOf(InMemoryOf(next)))
                {
                    if (call.Unknown is not null) continue;
                    if (ProgramBorder.IsFollowed(next, call))
                    {
                        if (!callers.TryGetValue(call.Method, out List<CilMethod>? of)) callers.Add(call.Method, of = []);
                        of.Add(next);
                    }
                    if (why.ContainsKey(call.Method)) continue;
                    if (!known.TryGetValue(call.Method, out NotModeledException? its)) open.Push(call.Method);
                    else if (its is not null) refused.Enqueue(call.Method);
                    why.Add(call.Method, its);
                }
            }
            catch (NotModeledException problem)
            {
                why[next] = problem;
                refused.Enqueue(next);
            }
        }
        while (refused.TryDequeue(out CilMethod? next))
        {
            foreach (CilMethod caller in callers.GetValueOrDefault(next) ?? [])
            {
                if (why[caller] is not null) continue;
                why[caller] = why[next];
                refused.Enqueue(caller);
            }
        }
        foreach ((CilMethod one, NotModeledException? its) in why) known[one] = its;
        return why[method];
    }

    /// <summary>The methods that a model calls. Of a call that it can do without, and that has no model, nobody knows from here on what it does.</summary>
    public static CilMethod[] KnownCallsOf(MethodModel model)
    {
        foreach (MemoryCallStep call in InMemoryCallsOf(model))
            if (call.Unknown is null && !ProgramBorder.IsFollowed(model.Method, call) && WhyNotInMemory(call.Method) is not null) call.Unknown = ProgramBorder.NameOf(call.Method, isNew: false, isOfAnyClass: false);
        return [.. InMemoryCallsOf(model).Where(static c => c.Unknown is null).Select(static c => c.Method)];
    }

    /// <summary>
    /// A method and all that it calls, each after those that it calls. Methods that call each other come together. That one method calls itself does not make it more than one.
    /// </summary>
    /// <exception cref="NotModeledException">One of them has no model.</exception>
    public static IReadOnlyList<IReadOnlyList<CilMethod>> InMemoryWithCallees(CilMethod method)
    {
        if (WhyNotInMemory(method) is { } refusal) throw refusal;
        var order = new List<List<CilMethod>>();
        // The way of Tarjan: a method from which no older one on the stack can be reached closes a group, and that is all above it.
        var numbers = new Dictionary<CilMethod, int>();
        var oldest = new Dictionary<CilMethod, int>();
        var waiting = new Stack<CilMethod>();
        var done = new HashSet<CilMethod>();
        var open = new Stack<(CilMethod Method, IEnumerator<CilMethod> Callees)>();
        Begin(method);
        while (open.TryPeek(out (CilMethod Method, IEnumerator<CilMethod> Callees) top))
        {
            if (top.Callees.MoveNext())
            {
                CilMethod callee = top.Callees.Current;
                if (!numbers.TryGetValue(callee, out int its)) Begin(callee);
                else if (!done.Contains(callee)) oldest[top.Method] = Math.Min(oldest[top.Method], its);
                continue;
            }
            open.Pop();
            int own = oldest[top.Method];
            if (open.TryPeek(out (CilMethod Method, IEnumerator<CilMethod> Callees) caller)) oldest[caller.Method] = Math.Min(oldest[caller.Method], own);
            if (own != numbers[top.Method]) continue;
            var group = new List<CilMethod>();
            do
            {
                group.Add(waiting.Pop());
                done.Add(group[^1]);
            }
            while (!group[^1].Equals(top.Method));
            order.Add(group);
        }
        Dictionary<CilMethod, UntouchedObjects.Manners> manners = method.Assembly.Library.MannersInMemory;
        foreach (List<CilMethod> group in order.Where(g => !manners.ContainsKey(g[0])))
            foreach ((CilMethod one, UntouchedObjects.Manners its) in group.ConvertAll(m => (m, UntouchedObjects.Find(InMemoryOf(m), manners)))) manners.Add(one, group.Count == 1 ? its : UntouchedObjects.Unknown(InMemoryOf(one)));
        return order;

        void Begin(CilMethod one)
        {
            numbers.Add(one, numbers.Count);
            oldest.Add(one, numbers[one]);
            waiting.Push(one);
            open.Push((one, KnownCallsOf(InMemoryOf(one)).AsEnumerable().GetEnumerator()));
        }
    }

    /// <summary>Adds the structures that a method has only for itself, as in an array that it makes and does not give away.</summary>
    private void AddOwnRecords(StepPlace root, IReadOnlyList<LeanDefinition> written)
    {
        ModelRecord[] own = [.. TypesIn(root).Where(r => !_structures.ContainsKey(r))];
        if (own.Length == 0) return;
        var named = new HashSet<string>();
        foreach (LeanDefinition definition in written) definition.CollectNames(named);
        // Of others, the text has only the parts.
        foreach (ModelRecord record in own)
            if (named.Contains(record.Name) || named.Contains(record.Name + ".mk") || record.Fields.Any(f => named.Contains($"{record.Name}.{f.Name}"))) Add(record);
    }

    /// <summary>The structures of all values in some steps, each once.</summary>
    private static HashSet<ModelRecord> TypesIn(StepPlace root)
    {
        var found = new HashSet<ModelRecord>();
        var seen = new HashSet<ModelValue>();
        var places = new Stack<StepPlace>([root]);
        while (places.TryPop(out StepPlace? place))
        {
            var open = new Stack<ModelValue>(place.Step.Values);
            while (open.TryPop(out ModelValue? value))
            {
                if (!seen.Add(value)) continue;
                Collect(value.Type);
                foreach (ModelValue argument in value.Arguments) open.Push(argument);
            }
            if (place.Step is LoopStep loop) places.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places) places.Push(next);
        }
        return found;

        void Collect(ModelType type)
        {
            if (type.Kind == ModelTypeKind.Record) found.Add(type.Record!);
            if (type.Element is { } element) Collect(element);
        }
    }

    /// <summary>
    /// Whether a method gives back something of a kind that nothing can be said about alone: a text that .NET makes for a message, or an exception object. In a caller such a text may become a part of an exception, and such an object
    /// may be thrown. With it a method may give what it has written.
    /// </summary>
    private static bool Gives(MethodModel model, ModelTypeKind kind)
    {
        if (Has(model.Result)) return true;
        var places = new Stack<StepPlace>([model.Root]);
        while (places.TryPop(out StepPlace? place))
        {
            if (place.Step is ReturnStep { Result: { } result } && Has(result.Type)) return true;
            if (place.Step is LoopStep loop) places.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places) places.Push(next);
        }
        return false;

        bool Has(ModelType type) => type.Kind == kind || (type.Kind == ModelTypeKind.Tuple && type.Parts.Any(p => Has(p.Type)));
    }

    /// <summary>Adds the array of a static field.</summary>
    private void Add(ModelValue constant)
    {
        CilMethod initializer = constant.Function!;
        if (!_added.Add(initializer)) return;
        string name = LeanNames.Of(initializer);
        if (!_names.TryAdd(name, initializer)) throw new NotModeledException("two methods with one name in Lean", initializer.Display);
        Add(constant.Type);
        _definitions.Add(new LeanDefinition(name, $"`static readonly {initializer.Signature.ReturnType.Text} {initializer.Display}`", [], LeanSyntax.TypeOf(constant.Type), LeanSyntax.OfKnown(constant.Content!)));
    }

    /// <summary>The arrays of static fields that some steps use.</summary>
    private static List<ModelValue> ConstantsIn(StepPlace root)
    {
        var found = new List<ModelValue>();
        var seen = new HashSet<ModelValue>();
        var places = new Stack<StepPlace>([root]);
        while (places.TryPop(out StepPlace? place))
        {
            var open = new Stack<ModelValue>(place.Step.Values.Reverse());
            while (open.TryPop(out ModelValue? value))
            {
                if (!seen.Add(value)) continue;
                if (value.Operation == ModelOperation.Constant) found.Add(value);
                foreach (ModelValue argument in value.Arguments) open.Push(argument);
            }
            if (place.Step is LoopStep loop) places.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places.Reverse()) places.Push(next);
        }
        return found;
    }

    /// <summary>Adds the structure for the fields of a type, and for the types of these fields.</summary>
    public void Add(ModelRecord record)
    {
        if (_structures.ContainsKey(record)) return;
        if (!_structureNames.Add(record.Name)) throw new NotModeledException("two types with one name in Lean", record.About);
        foreach (ModelField field in record.Fields) Add(field.Type);
        _structures.Add(record, new LeanStructure(record));
    }

    private void Add(ModelType type)
    {
        if (type.Kind == ModelTypeKind.Record) Add(type.Record!);
        else if (type.Element is { } element) Add(element);
        else foreach (ModelField part in type.Parts) Add(part.Type);
    }

    private const string TooDeep = "calls that are nested too deep";

    /// <summary>The model of a method, without a place for it in a file.</summary>
    public static MethodModel ModelOf(CilMethod method)
    {
        Dictionary<CilMethod, MethodModel?> models = method.Assembly.Library.Models;
        if (models.TryGetValue(method, out MethodModel? known)) return known ?? throw new NotModeledException(
            // The code of these is a call of itself, for which the runtime puts in the answer.
            method is { Name: "get_IsSupported", Assembly.Name: "System.Private.CoreLib" } ? "a question about the processor" : "a method that calls itself", method.Display);
        Dictionary<CilMethod, NotModeledException>? refusals = method.Assembly.Library.Refusals;
        if (refusals is not null && refusals.TryGetValue(method, out NotModeledException? refusal)) throw refusal;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) throw new NotModeledException(TooDeep, method.Display);
        using CodeLibrary.StrictUse strict = method.Assembly.Library.Strict();
        models.Add(method, null);
        try
        {
            MethodModel model = MethodTranslator.Translate(method, ModelOf, method.Assembly.Library.RoundsMeet);
            models[method] = model;
            return model;
        }
        catch (BadImageFormatException)
        {
            throw new NotModeledException("code that cannot be read", method.Display);
        }
        // One that is only too deep here may be asked for in another place.
        catch (NotModeledException problem) when (refusals is not null && problem.Construct != TooDeep)
        {
            refusals[method] = problem;
            throw;
        }
        finally
        {
            // Another method may ask again, and is told the same.
            if (models[method] is null) models.Remove(method);
        }
    }

    /// <summary>The names of the models that a model rests on, each after those that it calls itself.</summary>
    public IReadOnlyList<string> CalledBy(MethodModel model)
    {
        var called = new HashSet<CilMethod>();
        var open = new Stack<MethodModel>([model]);
        while (open.TryPop(out MethodModel? caller))
            foreach (CilMethod callee in Callees(caller.Root))
                if (called.Add(callee)) open.Push(ModelOf(callee));
        return [.. _methods.Where(m => m.Model != model && called.Contains(m.Model.Method)).Select(static m => m.Name)];
    }

    /// <summary>The methods that some steps call, each once.</summary>
    public static IReadOnlyList<CilMethod> CalledBy(StepPlace root) => [.. Callees(root).Distinct()];

    private static IEnumerable<CilMethod> Callees(StepPlace root)
    {
        var open = new Stack<StepPlace>([root]);
        while (open.TryPop(out StepPlace? place))
        {
            if (place.Step is CallStep { Method: { } method }) yield return method;
            if (place.Step is MemoryCallStep { Unknown: null } inMemory) yield return inMemory.Method;
            if (place.Step is LoopStep loop) open.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places.Reverse()) open.Push(next);
        }
    }

    /// <summary>The Lean file with these models.</summary>
    public string Write()
    {
        var text = new StringBuilder();
        text.Append("-- Written by diesis from compiled code. Changes by hand do not last: a test compares this file with the code.\n");
        text.Append("import ").Append(LibraryModule).Append('\n');
        foreach (LeanStructure structure in Structures) text.Append('\n').Append(structure.Write());
        foreach (LeanDefinition definition in _definitions) text.Append('\n').Append(definition.Write());
        return text.ToString();
    }

    /// <summary>What a proof about compiled code needs beside the models: the words they are written with, tactics, and proofs that come back again and again.</summary>
    public static IReadOnlyList<string> LibraryFiles { get; } = [LibraryModule + ".lean", LibraryModule + "Proofs.lean", LibraryModule + "Patterns.lean", LibraryModule + "Decimal.lean", LibraryModule + "Bits.lean",
        LibraryModule + "Numbers.lean", WalkModule + ".lean"];

    /// <summary>The module with the tactic <c>by_its_walk</c>. Lean needs a minute for it and the one before it, so only a proof that uses it imports it.</summary>
    public const string WalkModule = LibraryModule + "Walk";

    /// <summary>The text of a file of the library, for a project that has no copy yet.</summary>
    public static string LibraryFile(string name)
    {
        using Stream stream = Assembly.GetExecutingAssembly().GetManifestResourceStream(name)
            ?? throw new InvalidOperationException("The Lean library is missing from this build.");
        using var reader = new StreamReader(stream, Encoding.UTF8);
        return reader.ReadToEnd();
    }

    /// <summary>
    /// The methods of a type or the one method that a name as in <c>Shop.Pricing.Clamp</c> stands for. A constructor is called <c>new</c>, and
    /// a property goes by its own name. What the compiler has added is not among the methods of a type. <c>Shop.Tests.Roundtrip.&lt;lambda&gt;</c> stands for the conditions
    /// in a method: its lambdas that return a <c>bool</c>.
    /// </summary>
    /// <remarks>
    /// What the assembly itself does not have is looked for in those beside it that it refers to. So the assembly of the tests is enough for conditions in a test and for methods of the product.
    /// For one of .NET, its assembly stands behind a comma: <c>System.Math.Abs(int), System.Private.CoreLib</c>. What stands for type parameters is in the name, see <see cref="MethodName"/>.
    /// </remarks>
    /// <param name="assembly">The assembly.</param>
    /// <param name="name">The name.</param>
    /// <param name="refused">Is told of each method of a type that the types in the name do not fit. Without it, the first one is an exception.</param>
    public static IReadOnlyList<CilMethod> Find(CodeAssembly assembly, string name, Action<NotModeledException>? refused = null)
    {
        if (name.IndexOf(", ", Math.Max(name.LastIndexOf(')'), name.LastIndexOf('>')) + 1, StringComparison.Ordinal) is > 0 and int comma) return FindIn(assembly.Library.Load(name[(comma + 2)..].Trim()), name[..comma], refused);
        var seen = new HashSet<CodeAssembly> { assembly };
        for (List<CodeAssembly> level = [assembly]; level.Count > 0; level = [.. level.SelectMany(static a => a.ReferencesBeside()).Where(seen.Add)])
            if (level.SelectMany(a => FindIn(a, name, refused)).ToList() is { Count: > 0 } found) return found;
        return [];
    }

    private static List<CilMethod> FindIn(CodeAssembly assembly, string name, Action<NotModeledException>? refused)
    {
        if (name.EndsWith(Lambda, StringComparison.Ordinal)) return [.. FindIn(assembly, name[..^Lambda.Length], refused).SelectMany(ConditionsIn)];
        if (!name.EndsWith(Lambda, StringComparison.Ordinal) && MethodName.Read(name) is { HasTypes: true } types)
        {
            MethodName whole = types.ForWholeType();
            if (types.Parameters.Length == 0 && assembly.TryFindType(whole.Plain, out _)) types = whole;
            return types.ChooseAmong(FindIn(assembly, types.Plain, refused), refused ?? (static problem => throw problem));
        }
        if (assembly.TryFindType(name, out TypeDefinitionHandle all))
            return [.. CilMethod.OfType(assembly, all).Where(static m => m.Name != ".cctor" && !(m.IsMadeByCompiler && m.FollowsFromOtherCode))];
        int list = name.IndexOf('(', StringComparison.Ordinal);
        string path = list < 0 ? name : name[..list];
        int dot = path.LastIndexOf('.');
        if (dot <= 0 || !assembly.TryFindType(path[..dot], out TypeDefinitionHandle type)) return [];
        string wanted = name.Replace(" ", "", StringComparison.Ordinal);
        string own = path[(dot + 1)..];
        // Only these are read: another one beside them can have a type in it that no model knows.
        // A constructor is asked for by `new`, which can be the name of a method, too: `@new`.
        CilMethod[] named = own == ".ctor" ? [] : own == "new" ? Named(".ctor", own) : Named(own);
        if (named.Length == 0) named = Named("get_" + own, "set_" + own);
        return [.. named.Where(m => list < 0 || m.Display.Replace(" ", "", StringComparison.Ordinal) == wanted)];

        CilMethod[] Named(params ReadOnlySpan<string> names)
        {
            var found = new List<CilMethod>();
            foreach (string one in names) found.AddRange(CilMethod.OfType(assembly, type, one));
            return [.. found.OrderBy(static m => MetadataTokens.GetToken(m.Handle))];
        }
    }

    /// <summary>What stands behind the name of a method for the conditions in it.</summary>
    public const string Lambda = ".<lambda>";

    /// <summary>The lambdas of a method that capture nothing and return a <c>bool</c>, as a test hands them to a library that tries many values.</summary>
    public static IEnumerable<CilMethod> ConditionsIn(CilMethod method)
    {
        string begins = $"<{method.Name}>b__";
        return method.Assembly.Metadata.GetTypeDefinition(method.DeclaringType).GetNestedTypes().Where(t => method.Assembly.NameOf(t).EndsWith(".<>c", StringComparison.Ordinal))
            .SelectMany(t => CilMethod.OfType(method.Assembly, t)).Where(m => m.Name.StartsWith(begins, StringComparison.Ordinal) && m.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean));
    }
}
