// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Where a program ends and .NET begins, for models with one memory.</summary>
/// <remarks>
/// <para>
/// A method of .NET is followed as any other when all of it can be: with what it calls, down to the last method. When something in there has no model, as a question to the system, the whole method that the program calls is an answer that
/// nobody knows. The border could also be drawn as deep as it goes, at the first method that has no model. A model would say more then, but about the inside of one release of .NET: names that no document has, and that the next release may not
/// have either.
/// </para>
/// <para>
/// Whether a method is known does not depend on who asks. So the program does not count here: where .NET calls back into it, as into the <c>Equals</c> of a class, nobody knows the answer if that has no model.
/// </para>
/// </remarks>
internal static class ProgramBorder
{
    /// <summary>Whether a method of .NET has a model with all of .NET that it calls.</summary>
    public static bool IsKnown(CilMethod method)
    {
        CodeLibrary library = method.Assembly.Library;
        Dictionary<CilMethod, bool> known = library.KnownOfDotnet;
        if (known.TryGetValue(method, out bool before)) return before;
        var callers = new Dictionary<CilMethod, CilMethod?> { [method] = null };
        var open = new Stack<CilMethod>([method]);
        while (open.TryPop(out CilMethod? next))
        {
            if (known.TryGetValue(next, out bool its) ? its : HasModel(next, callers, open)) continue;
            // All that lead here are not known either.
            for (CilMethod? caller = next; caller is not null; caller = callers[caller]) known[caller] = false;
            return false;
        }
        foreach (CilMethod one in callers.Keys) known[one] = true;
        return true;
    }

    private static bool HasModel(CilMethod method, Dictionary<CilMethod, CilMethod?> callers, Stack<CilMethod> open)
    {
        try
        {
            foreach (MemoryCallStep call in CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(method)))
                if (IsFollowed(method, call) && callers.TryAdd(call.Method, method)) open.Push(call.Method);
            return true;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Whether a method has no model when one that it calls has none. For the others nobody knows what that call does then.</summary>
    public static bool IsFollowed(CilMethod caller, MemoryCallStep call)
        => call.Unknown is null && !call.IsForOneClass && (caller.Assembly.Library.IsOfProgram(caller.Assembly) || !caller.Assembly.Library.IsOfProgram(call.Method.Assembly));

    /// <summary>Whether such a name is for a call of which the object, or a type parameter, decides which method runs.</summary>
    public static bool IsOfAnyClass(string name) => name.StartsWith("virtual ", StringComparison.Ordinal) || name.StartsWith("static virtual ", StringComparison.Ordinal);

    /// <summary>What a call is named of which nobody knows what it does.</summary>
    /// <param name="called">The method that the code names.</param>
    /// <param name="isNew">Whether it makes the object.</param>
    /// <param name="isOfAnyClass">Whether the object decides which method runs.</param>
    /// <remarks>Where any class can stand for a type parameter, its name is not in here: the call is given it with all else.</remarks>
    /// <exception cref="NotModeledException">Another method can have the same name, and the two would have one answer.</exception>
    public static string NameOf(CilMethod called, bool isNew, bool isOfAnyClass)
    {
        CilMethod method = AnyClass.Shared(called).Method;
        string name = method.Assembly.Library.NameOf(method) ?? throw new NotModeledException("a method that nobody can tell from others", called.Display);
        return isNew ? "new " + name.Replace("..ctor(", "(", StringComparison.Ordinal) : $"{(isOfAnyClass ? method.IsStatic ? "static virtual " : "virtual " : "")}{method.Signature.ReturnType.Text} {name}";
    }
}
