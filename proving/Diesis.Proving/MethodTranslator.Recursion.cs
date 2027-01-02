// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A method that calls itself. Its model is one call, which is given what to call in place of the method, and <c>Dotnet.recursion</c> makes the method of it.
/// </summary>
internal sealed partial class MethodTranslator
{
    /// <summary>Whether a step is a call that a method makes of itself.</summary>
    internal static bool IsOfItself(ModelStep step, CilMethod method) => step is CallStep { Method: { } called } && called.Equals(method);

    /// <summary>
    /// Whether this is the method that is followed, in a call that can have a model. With places that a call can write, and with arrays and objects, what a call leaves there
    /// would have to be known before the method is.
    /// </summary>
    private bool IsItself(CilMethod callee, CilInstruction instruction)
    {
        // In .NET itself a method that calls itself can be one that the processor has an instruction for.
        if (!callee.Equals(_method) || callee.IsConstructor || _assembly.Name == "System.Private.CoreLib" || _parameters.Count == 0) return false;
        if (_parameters.Any(p => p.IsPlace || p.IsTested || p.Function is not null || !IsPlain(p.Type, instruction))) throw Refuse("a method that calls itself with a place, an array or an object", instruction);
        if (_method.Signature.ReturnType.Is(PrimitiveTypeCode.Void) || !IsPlain(_method.Signature.ReturnType, instruction))
            throw Refuse("a method that calls itself and does not return a plain value", instruction);
        return true;
    }

    private bool IsPlain(CilType type, CilInstruction instruction) => !type.IsReference && !type.IsPlace && !IsText(type) && !TypeOf(type, instruction).HasReferences;

    /// <summary>Writes the call of the method that is followed. What it does is what the whole model says.</summary>
    private void CallItself(ModelValue?[] given, CilInstruction instruction, CodeState state, ref StepPlace place)
    {
        // With what it can fail is not known yet.
        if (HandledAt(instruction.Offset).Any()) throw Refuse("a method that calls itself in a try block", instruction);
        CilType returns = _method.Signature.ReturnType;
        ModelValue result = _values.Variable(TypeOf(returns, instruction), null);
        NoteOwnCall(given, state, instruction);
        StepPlace rest = place.Below();
        place.Step = new CallStep(_method, [.. given.Select(static g => g!)], result, rest);
        place = rest;
        Push(state, Widen(result, returns, instruction));
    }

    /// <summary>What follows a loop is a part of its last round. A round is a definition of its own, and does not have the method.</summary>
    private void RequireNoLoopAroundItself()
    {
        foreach (StepPlace root in Roots())
            if ((root.Loop is not null || PlacesUnder(root).Any(static p => p.Step is JoinStep { IsForRounds: true })) && PlacesUnder(root).Any(p => IsOfItself(p.Step, _method))) throw Refuse("a method that calls itself in a loop or after one");
    }
}
