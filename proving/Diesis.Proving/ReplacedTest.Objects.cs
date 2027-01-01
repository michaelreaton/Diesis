// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using Births = System.Collections.Immutable.ImmutableHashSet<Diesis.Proving.Birth>;

namespace Diesis.Proving;

/// <summary>Which methods run where a test calls one of an object.</summary>
/// <remarks>
/// A call that names a method of an interface or of a base class runs the one of the object. Where the code that is read shows that the object was made, its class is known, and so is the method. Of every other object only a
/// type is known that it has, see <see cref="ObjectsInCode"/>. Then all counts that the types below that one have in its place. A method without a body stays in the list, as it stands for one that nobody knows.
/// </remarks>
internal sealed partial class ReplacedTest
{
    /// <summary>The methods without a body that are called of an object that nobody knows.</summary>
    private readonly HashSet<CilMethod> _unknown = [];

    /// <summary>The objects that the code of the test makes.</summary>
    private readonly HashSet<Birth> _madeObjects = [];

    private readonly HashSet<(CilMethod, Birth)> _asked = [];

    private MethodsOfObjects Runs => field ??= _own.MethodsWith(FindProject());

    /// <summary>Begins with a test. Its object is of one of the classes, when there is one for each test.</summary>
    private void ReachTest(MethodDefinitionHandle test, TypeDefinitionHandle[] classes, int tests)
    {
        var method = new CilMethod(_own, test);
        (CilContext Context, Birth This)?[] objects = [.. classes.Select(ThisOf)];
        bool isKnown = !method.IsStatic && objects.Length == tests && objects.All(static o => o is not null) && objects.Select(o => CilContext.TextOf(o!.Value.Context.OfType)).Distinct().Count() == 1;
        if (!isKnown) Reach(test);
        else Reach(new CilMethod(_own, test, objects[0]!.Value.Context), [[.. objects.Select(static o => o!.Value.This)], .. method.Signature.ParameterTypes.Select(static _ => Birth.Unknown)]);

        // The class can inherit the test from a generic one, and says then for which types.
        (CilContext, Birth)? ThisOf(TypeDefinitionHandle type)
        {
            if (Metadata.GetTypeDefinition(type).GetGenericParameters().Count > 0) return null;
            Birth made = Birth.Made(_own.Types.GetTypeFromDefinition(Metadata, type, 0));
            if (type == method.DeclaringType) return (CilContext.None, made);
            return TypesAbove.Of(_own, type, []).Where(a => a.Assembly == _own && a.Type == method.DeclaringType).ToArray() is [{ Arguments: { } arguments }] ? (arguments.Count == 0 ? CilContext.None : new CilContext(arguments, []), made) : null;
        }
    }

    /// <summary>The assemblies of the project that the test refers to, and those that they refer to.</summary>
    private List<CodeAssembly> FindProject()
    {
        var found = new List<CodeAssembly>();
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase) { _own.Name };
        for (int i = -1; i < found.Count; i++)
        {
            foreach (string name in (i < 0 ? _own : found[i]).References)
            {
                if (!_isProject(name) || !seen.Add(name)) continue;
                try
                {
                    found.Add(_own.Library.Load(name));
                }
                catch (NotModeledException)
                {
                    // There are no objects of a library that is not there.
                }
            }
        }
        return found;
    }

    /// <summary>Notes a method that runs: one of the test is followed, and one of the project is listed.</summary>
    /// <param name="method">The method.</param>
    /// <param name="given">What it is called with. Null when nobody knows.</param>
    /// <param name="from">Where the call stands.</param>
    /// <param name="caller">The method with the call, when there is one.</param>
    private void Run(CilMethod method, IReadOnlyList<Births>? given, CodeAssembly from, CilMethod? caller)
    {
        if (method.Assembly == _own)
        {
            // In a circle each call could be for one more type, without an end.
            if (from != _own) Reach(new CilMethod(_own, method.Handle, method.Context), null);
            else if (caller is not null && _own.ObjectsInCode.IsInACircle(caller.Handle, method.Handle)) Reach(method.Handle);
            else Reach(method, given);
        }
        else if (_isProject(method.Assembly.Name))
        {
            // What is in a field is only known where the field is.
            Use(method, given is null ? null : [.. given.Select(from.ObjectsInCode.WithoutFields)]);
        }
    }

    /// <summary>Notes what runs when a method is called of some objects.</summary>
    /// <param name="called">The method that the call names.</param>
    /// <param name="named">The same as it is to stand in the list.</param>
    /// <param name="objects">The objects.</param>
    /// <param name="given">What the method is called with. Null when nobody knows.</param>
    /// <param name="from">Where the call stands.</param>
    /// <param name="caller">The method with the call, when there is one.</param>
    private void CallOn(CilMethod called, CilMethod named, Births objects, IReadOnlyList<Births>? given, CodeAssembly from, CilMethod? caller)
    {
        // Null alone says that no method runs, or that the code was not understood.
        foreach (Birth one in from.ObjectsInCode.WithoutFields(objects) is { IsEmpty: false } known ? known : Birth.Unknown)
        {
            if (one.Kind == BirthKind.Made)
            {
                foreach (CilMethod method in Runs.On(one.Type!, called)) Run(method, given, from, caller);
                continue;
            }
            MethodsOfObjects.Answer answer = Runs.Below(one.Type, called);
            bool isOpen = false;
            foreach (CilMethod method in answer.Named)
            {
                isOpen |= method.Address == 0 && method.Assembly != _own;
                Run(method.Equals(called) ? named : method, given, from, caller);
            }
            if (isOpen) _unknown.Add(called);
            foreach (TypeDefinitionHandle type in answer.OwnTypes) Mention(type);
            // The one without a body stands for all that the project has.
            foreach (CilMethod method in answer.Below)
                if (!isOpen || method.Assembly == _own) Run(method, given, from, caller);
        }
    }

    private void NoteMade(Births made) => _madeObjects.UnionWith(made);

    /// <summary>Lists beside a method of an unknown object what the objects have that the test makes itself. It is no more than a hint for the one who reads the list.</summary>
    /// <returns>Whether anything was found that can lead to more.</returns>
    private bool FindMade()
    {
        bool hasFound = false;
        foreach (CilMethod called in _unknown.ToArray())
        {
            foreach (Birth made in _madeObjects.ToArray())
            {
                if (!_asked.Add((called, made)) || !MethodsOfObjects.MayBeOf(made.Type!, called)) continue;
                hasFound = true;
                foreach (CilMethod method in Runs.On(made.Type!, called)) Run(method, null, _own, null);
            }
        }
        return hasFound;
    }
}
