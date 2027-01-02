// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>What a finished model with one memory has in it, looked up once for all that ask where an object goes.</summary>
internal sealed class ModelSummary
{
    /// <summary>The changes of a memory that put no object and no place anywhere.</summary>
    private static readonly HashSet<string> s_harmless =
    [
        "write8", "write16", "write32", "write64", "write128", "writeDouble", "writeSingle", "forget", "overlaid", "copy", "clear", "clearCells", "fill", "ask", "askUnless", "tellNumber", "tellWide", "tellDouble", "tellSingle", "tellName", "tellMemory",
        "push", "pushBytes", "pushArray", "pop", "drop", "addObject", "addNumbers", "addArray", "addArrayOf", "addThrown", "addCopy", "addBlankText", "finishText", "giveText", "withData", "enter", "exit", "setHandle", "freeHandle", "setDimension",
        "addObjectFrom", "addText", "addBytes", "addUnits", "makeText", "makeNumberText", "makeWrittenNumber", "makeEnumText", "withText", "writeUnits", "writeBytes", "learnNumber",
        "addBlock", "freeBlock", "addCombined", "removeCalls",
    ];

    private static readonly HashSet<string> s_making = ["addObject", "addNumbers", "addArray", "addArrayOf", "addThrown", "addCopy", "addDelegate", "addBlankText", "giveText", "addObjectFrom", "addText", "addBytes", "addUnits", "addBlock", "addCombined", "addCallList"];

    private readonly Dictionary<(string Kind, ModelValue Memory), List<ModelValue>> _made = [];

    public ModelSummary(MethodModel model)
    {
        Model = model;
        for (int i = 0; i < model.Parameters.Count; i++) Parameters.Add(model.Parameters[i], i);
        List<StepPlace> places = [.. MethodTranslator.EveryPlace(model.Root)];
        foreach (StepPlace place in places)
        {
            switch (place.Step)
            {
                case GoStep go:
                    Source(go.Join.Parameters, go.Arguments);
                    break;
                case NextStep next:
                    Source([.. next.Loop.State.Select(static v => v.Variable)], next.Arguments);
                    break;
                case LoopStep loop:
                    LoopVariable[] all = [.. loop.Kept, .. loop.State];
                    Source([.. all.Select(static v => v.Variable)], [.. all.Select(static v => v.Value)]);
                    break;
            }
        }
        Calls = [.. places.Select(static p => p.Step).OfType<MemoryCallStep>()];
        foreach (MemoryCallStep call in Calls)
        {
            Results.TryAdd(call.Result, call);
            Failures.TryAdd(call.Exception, call);
            _before.TryAdd(call.Memory, call.Arguments[0]);
            _before.TryAdd(call.MemoryOfFailed, call.Arguments[0]);
            if (call.Asked is not { Codes.Count: > 0 }) continue;
            if (!_open.TryGetValue(call.Origin, out List<MemoryCallStep>? open)) _open.Add(call.Origin, open = []);
            open.Add(call);
        }
        foreach (ReturnStep end in places.Select(static p => p.Step).OfType<ReturnStep>()) if (end.Result is { } result) End(result);
        var changes = new List<ModelValue>();
        var seen = new HashSet<ModelValue>();
        var left = new Stack<ModelValue>(places.SelectMany(static p => p.Step.Values));
        while (left.TryPop(out ModelValue? value))
        {
            if (!seen.Add(value)) continue;
            foreach (ModelValue part in value.Arguments) left.Push(part);
            if (value.Operation != ModelOperation.Calculate || value.Type != ModelType.Memory) continue;
            string name = NameOf(value);
            if (!s_harmless.Contains(name)) changes.Add(value);
            string? kind = s_making.Contains(name) ? "next" : name is "push" or "pushBytes" or "pushArray" ? "top" : null;
            if (kind is null) continue;
            if (!_made.TryGetValue((kind, value.Arguments[0]), out List<ModelValue>? made)) _made.Add((kind, value.Arguments[0]), made = []);
            made.Add(value);
        }
        Changes = [.. changes];
    }

    public MethodModel Model { get; }

    private readonly Dictionary<CodeOrigin, List<MemoryCallStep>> _open = [];

    /// <summary>The unknown calls of a delegate that stand at one place in the code.</summary>
    public IReadOnlyList<MemoryCallStep> OpenAt(CodeOrigin origin) => _open.GetValueOrDefault(origin) ?? [];

    /// <summary>Which parameter each of these variables is. The memory is the first.</summary>
    public Dictionary<ModelValue, int> Parameters { get; } = [];

    /// <summary>What goes into the variables of joined ways and of rounds.</summary>
    public Dictionary<ModelValue, List<Used>> Sources { get; } = [];

    /// <summary>A value with the memory in which it is used, when there is one.</summary>
    /// <param name="Value">The value.</param>
    /// <param name="Memory">The memory.</param>
    /// <param name="Place">For what a method returns, the end with it.</param>
    public readonly record struct Used(ModelValue Value, ModelValue? Memory, ModelValue? Place = null);

    /// <summary>The memory before a call by the variables for the one behind it.</summary>
    private readonly Dictionary<ModelValue, ModelValue> _before = [];

    private void Source(List<ModelValue> variables, List<ModelValue> values)
    {
        ModelValue? memory = values.FirstOrDefault(static v => v.Type == ModelType.Memory);
        for (int i = 0; i < values.Count; i++)
        {
            if (!Sources.TryGetValue(variables[i], out List<Used>? from)) Sources.Add(variables[i], from = []);
            from.Add(new Used(values[i], memory));
        }
    }

    public IReadOnlyList<MemoryCallStep> Calls { get; }

    /// <summary>The calls by the variables for what they return.</summary>
    public Dictionary<ModelValue, MemoryCallStep> Results { get; } = [];

    /// <summary>The calls by the variables for what they throw.</summary>
    public Dictionary<ModelValue, MemoryCallStep> Failures { get; } = [];

    /// <summary>What the method returns on each way.</summary>
    public List<Used> Returned { get; } = [];

    /// <summary>The exceptions with which it ends.</summary>
    public List<Used> Thrown { get; } = [];

    /// <summary>The changes of a memory that can put an object or a place somewhere.</summary>
    public IReadOnlyList<ModelValue> Changes { get; }

    /// <summary>
    /// The changes that make the object with the number that is next in a memory, or the variables with the number on top. Where two ways part there, each can make one of its own with this number. Then the memory in which the number is used says which
    /// of them it is, as it comes from the change that has made it.
    /// </summary>
    /// <param name="kind">What the number is, <c>next</c> or <c>top</c>.</param>
    /// <param name="memory">The memory in which it is the next one.</param>
    /// <param name="usedIn">The memory in which the number is used, when it is known.</param>
    public IReadOnlyList<ModelValue> MadeAt(string kind, ModelValue memory, ModelValue? usedIn)
    {
        if (!_made.TryGetValue((kind, memory), out List<ModelValue>? made)) return [];
        if (made.Count == 1 || usedIn is null) return made;
        if (_madeBefore.TryGetValue((kind, memory, usedIn), out IReadOnlyList<ModelValue>? known)) return known;
        var found = new List<ModelValue>();
        var seen = new HashSet<ModelValue> { memory };
        var open = new Stack<ModelValue>([usedIn]);
        while (open.TryPop(out ModelValue? one))
        {
            if (!seen.Add(one)) continue;
            if (made.Contains(one)) found.Add(one);
            else if (_before.TryGetValue(one, out ModelValue? before)) open.Push(before);
            else if (Sources.TryGetValue(one, out List<Used>? sources)) foreach (Used source in sources) open.Push(source.Value);
            else if (!Parameters.ContainsKey(one))
            {
                ModelValue[] parts = [.. one.Arguments.Where(static a => a.Type == ModelType.Memory)];
                // Nobody says from where this memory is, so it can be each of them.
                if (parts.Length == 0) return made;
                foreach (ModelValue part in parts) open.Push(part);
            }
        }
        known = found.Count == 0 ? made : found;
        _madeBefore.Add((kind, memory, usedIn), known);
        return known;
    }

    private readonly Dictionary<(string Kind, ModelValue Memory, ModelValue UsedIn), IReadOnlyList<ModelValue>> _madeBefore = [];

    /// <summary>The name of a calculation in the library of Lean, without what stands before it.</summary>
    public static string NameOf(ModelValue calculation)
    {
        string name = RealFunction.All[(int)calculation.Literal].Name;
        return name[(name.LastIndexOf('.') + 1)..];
    }

    private void End(ModelValue end)
    {
        if (end.Operation == ModelOperation.Select)
        {
            End(end.Arguments[1]);
            End(end.Arguments[2]);
        }
        else if (end.Operation == ModelOperation.EndThrows) Thrown.Add(new Used(end.Arguments[0], end.Arguments[1]));
        else if (end.Operation == ModelOperation.EndValue && end.Arguments.Count > 1) Returned.Add(new Used(end.Arguments[0], end.Arguments[1], end));
    }
}
