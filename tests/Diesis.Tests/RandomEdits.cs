// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Tests;

/// <summary>What people, programs and attackers do to a development, one thing at a time.</summary>
internal static class RandomEdits
{
    /// <summary>Makes one edit and says which.</summary>
    public static string Edit(ExportModel model, Random random)
    {
        List<ExportModel.Node> all = model.Declarations;
        // Mostly not one of those that only make the export long.
        List<ExportModel.Node> used = random.Next(8) == 0 ? all
            : [.. all.Where(d => !model.NameOf(d).StartsWith(ExportModel.Padding, StringComparison.Ordinal))];
        ExportModel.Node[] proved = [.. used.Where(d => ExportModel.KindOf(d) is "thm" or "def")];
        ExportModel.Node[] theorems = [.. used.Where(d => ExportModel.KindOf(d) == "thm")];
        T One<T>(IReadOnlyList<T> from) => from[random.Next(from.Count)];
        ExportModel.Node any = One(used);
        int at = all.IndexOf(any);
        string name = model.NameOf(any);
        switch (random.Next(17))
        {
            case 0 or 1 or 2 when proved.Length > 0:
                name = model.NameOf(One(proved));
                model.Rewrite(name);
                return "rewrite " + name;
            case 3 when proved.Length > 0:
                name = model.NameOf(One(proved));
                model.Break(name);
                return "break " + name;
            case 4 when proved.Length > 1:
            {
                ExportModel.Node one = One(proved), other = One(proved);
                one["value"] = other["value"];
                return $"give {model.NameOf(one)} the value of {model.NameOf(other)}";
            }
            case 5:
            {
                // Everywhere, as an editor renames.
                ExportModel.Node component = any["name"];
                if (component.At("str") < 0 && !component.Text[^1].Contains("\"str\":\"", StringComparison.Ordinal)) return "nothing";
                component.Text[^1] = component.Text[^1].Replace("\"}}", random.Next(10) + "\"}}", StringComparison.Ordinal);
                return "rename " + name;
            }
            case 6:
                all.RemoveAt(at);
                return "remove " + name;
            case 7:
                all.RemoveAt(at);
                all.Insert(random.Next(all.Count + 1), any);
                return "move " + name;
            case 8 or 9 when theorems.Length > 0:
            {
                ExportModel.Node from = One(theorems);
                all.Insert(random.Next(all.Count + 1), ExportModel.Axiom(model.Name("ax" + random.Next(1000)), from, from["type"]));
                return "an axiom like " + model.NameOf(from);
            }
            case 10 when theorems.Length > 0:
                name = model.NameOf(One(theorems));
                model.Assume(name);
                return "assume " + name;
            case 11 when proved.Length > 1:
            {
                ExportModel.Node one = One(proved), other = One(proved);
                one["type"] = other["type"];
                return $"give {model.NameOf(one)} the type of {model.NameOf(other)}";
            }
            case 12:
            {
                // One use of a constant becomes a use of another one, wherever the term is shared.
                ExportModel.Node[] uses = [.. TermsOf(all).Where(t => t.Text[0].StartsWith("{\"const\"", StringComparison.Ordinal))];
                One(uses)["name"] = any["name"];
                return "name " + name;
            }
            case 13:
            {
                ExportModel.Node[] variables = [.. TermsOf(all).Where(t => t.Text[0].StartsWith("{\"bvar\"", StringComparison.Ordinal))];
                if (variables.Length == 0) return "nothing";
                One(variables).Text[0] = $"{{\"bvar\":{random.Next(3)},\"ie\":";
                return "another variable";
            }
            case 14:
                model.PartsBackwards = !model.PartsBackwards;
                return "other numbers";
            case 15:
            {
                (string from, string to) = One<(string, string)>([("\"isUnsafe\":false", "\"isUnsafe\":true"), ("\"numParams\":0", "\"numParams\":1"),
                    ("\"k\":false", "\"k\":true"), ("\"regular\":1", "\"regular\":2"), ("\"cidx\":0", "\"cidx\":1"), ("{\"def\"", "{\"thm\""),
                    ("\"implicit\"", "\"default\""), ("\"safe\"", "\"unsafe\"")]);
                int piece = any.Text.FindIndex(t => t.Contains(from, StringComparison.Ordinal));
                if (piece < 0) return "nothing";
                any.Text[piece] = any.Text[piece].Replace(from, to, StringComparison.Ordinal);
                return $"{from} to {to} in {name}";
            }
            case 16:
            {
                // The same term once more, under a number of its own.
                ExportModel.Node again = any.Copy();
                for (int i = 0; i < again.Parts.Count; i++)
                    if (again.Parts[i] is { Table: 'e' } term) again.Parts[i] = term.Copy();
                all[at] = again;
                return "write twice the terms of " + name;
            }
            default:
                return "nothing";
        }
    }

    private static List<ExportModel.Node> TermsOf(List<ExportModel.Node> declarations)
    {
        var seen = new HashSet<ExportModel.Node>(ReferenceEqualityComparer.Instance);
        var found = new List<ExportModel.Node>();
        var open = new Stack<ExportModel.Node>(declarations);
        while (open.TryPop(out ExportModel.Node? node))
            foreach (ExportModel.Node? part in node.Parts)
                if (part is { Table: 'e' } && seen.Add(part))
                {
                    found.Add(part);
                    open.Push(part);
                }
        return found;
    }
}
