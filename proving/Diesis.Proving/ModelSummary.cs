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
        Sources = MethodTranslator.SourcesOf(places);
        Calls = [.. places.Select(static p => p.Step).OfType<MemoryCallStep>()];
        foreach (MemoryCallStep call in Calls)
        {
            Results.TryAdd(call.Result, call);
            Failures.TryAdd(call.Exception, call);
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
    public Dictionary<ModelValue, List<ModelValue>> Sources { get; }

    public IReadOnlyList<MemoryCallStep> Calls { get; }

    /// <summary>The calls by the variables for what they return.</summary>
    public Dictionary<ModelValue, MemoryCallStep> Results { get; } = [];

    /// <summary>The calls by the variables for what they throw.</summary>
    public Dictionary<ModelValue, MemoryCallStep> Failures { get; } = [];

    /// <summary>What the method returns on each way.</summary>
    public List<ModelValue> Returned { get; } = [];

    /// <summary>The exceptions with which it ends.</summary>
    public List<ModelValue> Thrown { get; } = [];

    /// <summary>The changes of a memory that can put an object or a place somewhere.</summary>
    public IReadOnlyList<ModelValue> Changes { get; }

    /// <summary>The changes that make the object with the number that is next in a memory, or the variables with the number on top.</summary>
    public IReadOnlyList<ModelValue> MadeAt((string Kind, ModelValue Memory) number) => _made.TryGetValue(number, out List<ModelValue>? made) ? made : [];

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
        else if (end.Operation == ModelOperation.EndThrows) Thrown.Add(end.Arguments[0]);
        else if (end.Operation == ModelOperation.EndValue && end.Arguments.Count > 1) Returned.Add(end.Arguments[0]);
    }
}
