// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;

namespace Diesis.Proving;

/// <summary>
/// A Lean file with an open theorem for each method that a person has named: what the call is given is there, what holds of its result is for the person to say.
/// Lean accepts the file with a warning for each <c>sorry</c>. No test accepts a proof in which one is left.
/// </summary>
internal static class ProofStart
{
    public static string Write(CodeModels models, IReadOnlyCollection<CilMethod> named)
    {
        var text = new StringBuilder("import Compiled\nimport DotnetPatterns\nopen Dotnet\n");
        foreach ((MethodModel model, string name) in models.Methods.Where(m => named.Contains(m.Model.Method)))
        {
            LeanDefinition definition = models.Definitions.FirstOrDefault(d => d.Name == name + LeanNames.When) ?? models.Definitions.First(d => d.Name == name);
            string call = definition.Parameters.Count == 0 ? name : $"({definition.Name} {string.Join(' ', definition.Parameters.Select(static p => p.Name))})";
            string result = definition.Result.Write();
            string claims = model.IsInMemory ? "gives fun r m'" : "returns fun r";
            text.Append($"""

                /-- Say here in words what {definition.About.Replace("-/", "- /", StringComparison.Ordinal)} gives, for all arguments. -/
                theorem {name[(LeanNames.Models.Length + 1)..]}_is_right{definition.WriteParameters()} :
                    {call}.{claims} => sorry := by
                  -- The model gives: {result}{(model.Written.Count > 0 ? ", which is what the call returns and then what is in each place that it may change: r.1, r.2" : "")}{(model.IsInMemory ? InMemory(model) : "")}{(model.HasConditions ? $"\n  -- It says nothing about a call without what `{definition.Name}` asks for: that may do something else. `simp only [{definition.Name}]` takes the condition away." : "")}
                  -- Write what holds of `r` in place of the first `sorry`. What has to be true before the call goes before the colon: (h : ...){OfNull(model, definition)}
                  -- {Hint(models, model, name)}
                  sorry

                """.ReplaceLineEndings("\n"));
        }
        return text.ToString();
    }

    private static string InMemory(MethodModel model)
    {
        string types = string.Join(" and ", AnyClass.ParametersOf(model.Method).Select(static p => $"`{AnyClass.NameOf(p)}`"));
        return "\n  -- `m` is the memory before the call, and `m'` the one after it. `gives` says that the call returns. `ifGives` asks nothing of a call that throws."
            + (types.Length == 0 ? "" : $"\n  -- {types}: the name of a class, as \"string\" or \"Shop.Order[]\". What is proved holds for each class that .NET lets stand there. The name of a struct means nothing here.");
    }

    private static string OfNull(MethodModel model, LeanDefinition definition)
    {
        string tested = string.Concat(ModelWriter.Tested(model).Select(static t => $"\n  -- {t}."));
        // The definition may ask for a condition behind the parameters of the model.
        CodeParameter[] given = [.. model.Method.Parameters.Where((_, i) => model.Inputs[i] is not null)];
        string[] names = [.. definition.Parameters.Where((p, i) => PerhapsNullNow.ContentOf(p.Type.Write()) is not null && !(i < given.Length && given[i].IsTested)).Select(static p => p.Name)];
        if (names.Length == 0) return tested;
        string all = string.Join(" and ", names.Select(static n => $"`{n}`"));
        return $"{tested}\n  -- {all} may be null, which is `none` here. `cases {names[0]}` gives a goal for null and one for the rest. Without null: write `(some {names[0]})` in the call, and the type without `Option`.";
    }

    private static string Hint(CodeModels models, MethodModel model, string name)
    {
        string[] rounds = [.. models.Definitions.Select(static d => d.Name).Where(d => d.StartsWith(name + ".loop", StringComparison.Ordinal))];
        if (rounds.Length > 0)
            return $"It has a loop: `loop_over_array` for one over an array or a list (docs/first-proof.md has one), else `loop_returns` with what holds before each round. One round is {rounds[^1]}";
        if (models.Definitions.Any(d => d.Name == name + LeanNames.OneCall))
            return $"It calls itself: `recursion_returns` with some number that gets smaller, or `recursion_as_loop` when the call is the last thing that it does. One call is {name + LeanNames.OneCall}";
        IReadOnlyList<string> called = models.CalledBy(model);
        return called.Count == 0
            ? $"Try: unfold {name}; numbers       (or `bits` for masks and shifts)"
            : $"Try: simp only [{string.Join(", ", called.Append(name))}, Outcome.value_bind]; numbers";
    }
}
