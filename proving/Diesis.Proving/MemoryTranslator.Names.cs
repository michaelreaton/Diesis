// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// What types are called in a memory, and whether two are one. A model for every class has the names of the types that it does not know as parameters. What it says of a type is said with them, so with a name put in, the model is the
/// one for that class.
/// </summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>For each type parameter that any class can stand for, the parameter of the model with its name.</summary>
    private readonly Dictionary<string, ModelValue> _names = [];

    /// <summary>The parameters of the model that come before the memory.</summary>
    private ModelValue[] ParametersForTypes()
    {
        foreach (CilType parameter in AnyClass.ParametersOf(_method)) _names.Add(parameter.Text, _values.Variable(ModelType.Text, AnyClass.NameOf(parameter)));
        return [.. _names.Values];
    }

    private ModelValue Constant(string text) => _values.Text(ModelType.Text, text);

    /// <summary>What a type is called in a memory.</summary>
    private ModelValue NameIn(CilType type, CilInstruction instruction)
    {
        return Name(_method.Assembly.Library.NameOf(MemoryLayouts.Unmarked(type)) ?? throw Refuse("a type that nobody can tell from others", instruction));
    }

    private ModelValue NameOf(CilType type) => Name(_method.Assembly.Library.NameOf(MemoryLayouts.Unmarked(type)) ?? throw new NotModeledException("a type that nobody can tell from others", _method.Display));

    /// <summary>The name of a type, with the names that the model is given in the place of its type parameters.</summary>
    private ModelValue Name(string name)
        => name.Contains(AnyClass.Mark, StringComparison.Ordinal) ? _values.Joined(AnyClass.PartsOf(name).Select(p => p.IsParameter ? _names[p.Text] : Constant(p.Text))) : Constant(name);

    /// <summary>What a method is called in a delegate.</summary>
    private ModelValue NameIn(CilMethod method, CilInstruction instruction)
    {
        var parts = new List<(string? Text, CilType? Type)> { (null, MemoryCode.TypeOf(method)), ("." + method.Name, null) };
        if (method.TypeArguments.Count > 0) Add("<", method.TypeArguments, ">");
        Add("(", method.Signature.ParameterTypes, ")");
        // With the names of other types put in, this is the name that the method has for those.
        if (string.Concat(parts.Select(static p => p.Text ?? p.Type!.Text)) != method.NameInCode) throw Refuse("the name of a method", instruction);
        return _values.Joined(parts.Select(p => p.Type is { } one ? NameIn(one, instruction) : Constant(p.Text!)));

        void Add(string begin, IReadOnlyList<CilType> types, string end)
        {
            parts.Add((begin, null));
            for (int i = 0; i < types.Count; i++)
            {
                if (i > 0) parts.Add((", ", null));
                parts.Add((null, types[i]));
            }
            parts.Add((end, null));
        }
    }

    /// <summary>Whether two types are one. Of two that name no type parameter it is known. Else the model asks for the names.</summary>
    private ModelValue AreOne(CilType a, CilType b)
        => AnyClass.WhenOne(a, b) is not { } needed ? _values.False : needed.Aggregate(_values.True, (all, one) => _values.And(all, _values.Equal(NameOf(one.Parameter), NameOf(one.Is))));

    private ModelValue AreOne(CilType a, CilType b, CilInstruction instruction)
    {
        NameIn(a, instruction);
        NameIn(b, instruction);
        return AreOne(a, b);
    }

    private ModelValue AreOne(CilMethod a, CilMethod b)
    {
        if (a.Equals(b)) return _values.True;
        if (a.Assembly != b.Assembly || a.Handle != b.Handle || (!AnyClass.IsIn(a) && !AnyClass.IsIn(b))) return _values.False;
        return a.Context.OfType.Concat(a.TypeArguments).Zip(b.Context.OfType.Concat(b.TypeArguments)).Aggregate(_values.True, (all, one) => _values.And(all, AreOne(one.First, one.Second)));
    }

    // ---- comparers that .NET chooses ------------------------------------------------------

    /// <summary>For the object that <c>EqualityComparer&lt;T&gt;.Default</c> or <c>Comparer&lt;T&gt;.Default</c> gives: for what type it is, and whether it is for an order.</summary>
    private readonly Dictionary<ModelValue, (CilType Type, bool IsForOrder)> _usualComparers = [];

    /// <summary>Whether a comparer that .NET has chosen is of a class. Null for any other object.</summary>
    /// <remarks>.NET asks the type itself, the first time that anybody wants its comparer. So this depends on nothing but the type.</remarks>
    private ModelValue? IsUsualComparer(ModelValue number, CilType type)
    {
        if (!_usualComparers.TryGetValue(number, out (CilType Type, bool IsForOrder) of)) return null;
        CodeAssembly core = _method.Assembly.Library.Load("System.Private.CoreLib");
        ModelValue noneBefore = _values.True, isIt = _values.False;
        foreach ((CilType one, CilType? above) in MemoryCode.UsualComparersOf(of.Type, core, of.IsForOrder))
        {
            // The comparer for `string` is one of `string`, and all others are of the type itself.
            ModelValue isThis = above is null ? _values.True : above.Is(System.Reflection.Metadata.PrimitiveTypeCode.String) ? AreOne(of.Type, above) : IsBelowByName(of.Type, above);
            isIt = _values.Or(isIt, _values.And(_values.And(noneBefore, isThis), AreOne(one, type)));
            noneBefore = _values.And(noneBefore, _values.Not(isThis));
        }
        return isIt;
    }

    private ModelValue IsBelowByName(CilType type, CilType above) => _values.Calculate(RealFunction.Named("Dotnet.Memory.isBelow"), NameOf(type), NameOf(above));

    // ---- parts of the method --------------------------------------------------------------

    /// <summary>A round of a loop and what comes after loops are definitions of their own. Those that name a type get the names as parameters.</summary>
    private void HandNamesOn()
    {
        if (_names.Count == 0) return;
        StepPlace[] all = [.. MethodTranslator.EveryPlace(_root)];
        (LoopStep Loop, StepPlace[] Inside)[] loops = [.. all.Select(static p => p.Step).OfType<LoopStep>().Select(static l => (l, (StepPlace[])[.. MethodTranslator.EveryPlace(l.Round)]))];
        (JoinStep Join, StepPlace[] Inside, GoStep[] Ways)[] rests = [.. all.Select(static p => p.Step).OfType<JoinStep>().Where(static j => j.IsForRounds)
            .Select(j => (j, (StepPlace[])[.. MethodTranslator.EveryPlace(j.Joined)], (GoStep[])[.. all.Select(static p => p.Step).OfType<GoStep>().Where(g => g.Join == j)]))];
        foreach (ModelValue name in _names.Values.Reverse())
        {
            var known = new Dictionary<ModelValue, bool>();
            // A part that goes on to another one needs what that one needs.
            for (bool isDone = false; !isDone;)
            {
                isDone = true;
                foreach ((LoopStep loop, StepPlace[] inside) in loops)
                {
                    if (loop.Kept.Exists(k => k.Variable == name) || !inside.Any(Uses)) continue;
                    loop.Kept.Insert(0, new LoopVariable(name, name, 0, []));
                    isDone = false;
                }
                foreach ((JoinStep join, StepPlace[] inside, GoStep[] ways) in rests)
                {
                    if (join.Parameters.Contains(name) || !inside.Any(Uses)) continue;
                    join.Parameters.Insert(0, name);
                    foreach (GoStep way in ways) way.Arguments.Insert(0, name);
                    isDone = false;
                }
            }

            bool Uses(StepPlace place) => place.Step.Values.Any(Has);

            bool Has(ModelValue value)
            {
                if (known.TryGetValue(value, out bool has)) return has;
                return known[value] = value == name || value.Arguments.Any(Has);
            }
        }
    }
}
