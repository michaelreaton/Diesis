// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// An object behind an interface is a value with what its properties give. That is right as long as each property gives the same whenever it is asked, throws nothing and changes nothing.
/// The code of the method cannot tell, so <see cref="MethodModel.SteadyInterfaces"/> names the interface, and a theorem about the method has to say it.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>A property that is read through an interface.</summary>
    private bool? CallOfInterface(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (instruction.Operation != ILOpCode.Callvirt || callee.IsStatic || !CodeTypes.IsInterface(callee.Assembly, callee.DeclaringType) || callee.Signature.ParameterTypes.Length > 0
            || state.Stack.Count == 0) return null;
        // In a method that the interface has itself, the object is "this".
        ModelValue asked = state.Stack[^1].Place is null ? state.Stack[^1] : Read(state, state.Stack[^1], instruction);
        if (asked.Type.Record is not { IsInterface: true } record) return null;
        (CodeAssembly, MethodDefinitionHandle, string) getter = (callee.Assembly, callee.Handle, CilContext.KeyOf(callee.Context.OfType));
        for (int i = 0; i < record.Fields.Count; i++)
        {
            if (record.Fields[i].Getter != getter) continue;
            Pop(state, instruction);
            FollowValue(asked, instruction);
            _restsOnInterfaces = true;
            Push(state, Widen(_values.Part(asked, i), record.Fields[i].Code!, instruction));
            return true;
        }
        if (callee.Name.StartsWith("get_", StringComparison.Ordinal) && record.LeftOut.FirstOrDefault(l => l.StartsWith(callee.Name[4..] + " (", StringComparison.Ordinal)) is { } why)
            throw Refuse($"the property {why}", instruction);
        return null;
    }

    /// <summary>An object as one behind an interface that its own interface asks for. Null when that is another one.</summary>
    private ModelValue? AsAskedFor(ModelValue value, ModelType type, CilInstruction? instruction)
    {
        if (type.Record is not { IsInterface: true } wanted || value.Type.Record is not { IsInterface: true } own) return null;
        int[] parts = [.. wanted.Fields.Select(w => own.Fields.TakeWhile(f => f.Getter != w.Getter).Count())];
        if (parts.Contains(own.Fields.Count)) return null;
        NotNull(value, instruction);
        return OneOf(type, [.. parts.Select(i => _values.Part(value, i))], value);
    }

    /// <summary>Whether a property was read through an interface, here or in a method that is called.</summary>
    private bool _restsOnInterfaces;

    /// <summary>Whether a call reads properties through an interface. Behind null there is no object that could have any.</summary>
    private bool RestsOnInterfaces(MethodModel model, ModelValue?[] given)
        => model.SteadyInterfaces.Count > 0 && given.Where((g, i) => g != _null && model.Inputs[i] is { } input && InterfacesIn([input]).Length > 0).Any();

    /// <summary>The interfaces behind which the method is given objects, as the code calls them. An object of which it only makes a result counts as well: what the result gives is said, too.</summary>
    private string[] SteadyInterfaces(IEnumerable<ModelValue?> inputs)
    {
        string[] found = InterfacesIn(inputs);
        // No such object comes from anywhere else.
        return _restsOnInterfaces && found.Length == 0 ? throw Refuse("an object behind an interface that is not given") : found;
    }

    /// <summary>The interfaces of some objects, as the code calls them.</summary>
    public static string[] InterfacesIn(IEnumerable<ModelValue?> inputs)
    {
        var found = new SortedSet<string>(StringComparer.Ordinal);
        foreach (ModelValue? input in inputs)
            if (input is not null) Add(input.Type);
        return [.. found];

        void Add(ModelType type)
        {
            // What a property of it gives may again be an object behind an interface. The condition is about that one, too.
            if (type.Record is { IsInterface: true, Definition: { } from } known) found.Add(CodeTypes.TextOf(from.Assembly.NameOf(from.Type), known.Arguments));
            else if (type.Element is { } element) Add(element);
            else foreach (ModelField part in type.Parts) Add(part.Type);
        }
    }
}
